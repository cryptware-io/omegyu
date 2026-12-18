import Omegyu.Compile.Law.Codec.SerialLeaf
import Omegyu.Compile.Law.Codec.Loop

/-!
# A cursor through a dynamic array

At each turn the prefix of the array is serialized contiguously and
the cursor is its end. The input is still readable below the heap.
The cursor advances by the size of the element actually written.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

variable {a : Ty} {counted : Bool} {c : Ir.Context} {Q : Ir.Outcome → Prop}

def serialWords (counted : Bool) (a : Ty) (x : a.denote) : List U256 :=
  if counted then a.encode x else a.inPlace x

theorem ArrayAt.wrote {xs : List a.denote} {lo P : Nat} {m m' : Ir.Machine} {r : Nat → Prop}
    (h : ArrayAt a xs m.memory lo m.heap P)
    (w : Wrote m m' r) (above : ∀ i, r i → m.heap ≤ i) :
    ArrayAt a xs m'.memory lo m'.heap P := by
  have top := h.2.1
  have high := h.2.2.1
  let ptr := BitVec.ofNat 256 P
  have eq : ptr.toNat = P := toNat_ofNat_lt (by omega)
  have arr : Leaves m.memory lo m.heap (.array a) xs [ptr] :=
    ⟨ptr, rfl, by rw [eq]; exact h⟩
  obtain ⟨p, same, kept⟩ := Leaves.wrote w above high arr
  cases same
  rw [eq] at kept
  exact kept

def NextElement (c : Ir.Context) (Q : Ir.Outcome → Prop) (counted : Bool)
    (a : Ty) (ws : List Ir.Expr) (to : Ir.Expr) (lo : Nat)
    (x : a.denote) (ls : List U256) (B : Nat) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    to.eval c s.vars = BitVec.ofNat 256 B ∧ ws.map (·.eval c s.vars) = ls ∧
    Leaves m.memory lo m.heap a x ls ∧ (∀ cell, c.cells = some cell → cell.hi ≤ lo) ∧
    lo ≤ m.heap ∧ m.heap < 2 ^ 64 ∧ m.heap ≤ B ∧
    B + 32 * (serialWords counted a x).length < 2 ^ 256 ∧
    ∀ m', Wrote m m' (Within B (32 * (serialWords counted a x).length)) →
      wordsAt m'.memory B (serialWords counted a x).length = serialWords counted a x →
      Q (s.next [BitVec.ofNat 256 (B + 32 * (serialWords counted a x).length)] m')

/-- The inner writer may start at a different cursor on every turn. -/
theorem serial_continue (ih : SerialLaw counted a) (ws : List Ir.Expr) (to : Ir.Expr)
    (lo : Nat) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (reads : Sim.Reads g.nextVar ws) (dest : Sim.Reads g.nextVar [to])
    (facts : ∀ s m, pre s m → ∃ x ls B,
      NextElement c Q counted a ws to lo x ls B s m) :
    Sat (serial counted a ws to fun next => pure (.continue_ [next])) g
      fun code _ => Does c code pre Q := by
  let ready := NextElement c Q counted a ws to lo
  have stable (x ls B) : Stable g.nextVar (ready x ls B) := by
    rintro s m v w le ⟨pos, words, rest⟩
    exact ⟨Stable.eval dest _ s m v w le pos, Stable.evals reads _ s m v w le words, rest⟩
  refine (Sat.forall (ι := a.denote × List U256 × Nat) (a.zero, [], 0) fun u =>
    ih u.1 (c := c) (post := fun _ => Q) ws to u.2.1 u.2.2 lo
      (fun next => pure (.continue_ [next])) g (ready u.1 u.2.1 u.2.2)
      (stable _ _ _) reads dest ?_ (fun _ _ _ _ => Sat.pure' ?_)).mono fun _ _ each s m hp => ?_
  · rintro _ _ ⟨pos, vals, held, clear, low, high, above, fits, _⟩
    exact ⟨pos, vals, held, clear, low, high, above, fits⟩
  · rintro s m' ⟨m, ⟨_, _, _, _, _, _, _, _, after⟩, wrote, words, pos⟩
    simp only [Ir.Code.run, List.map_cons, List.map_nil, pos]
    exact after m' wrote words
  · obtain ⟨x, ls, B, h⟩ := facts s m hp
    exact each (x, ls, B) s m h

def SerialPrefix (c : Ir.Context) (counted : Bool) (a : Ty) (xs : List a.denote)
    (B : Nat) (pre : Ir.Scope → Ir.Machine → Prop) (i : Nat) (vals : List U256)
    (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  let out := (xs.take i).flatMap (serialWords counted a)
  let stop := B + 32 * out.length
  vals = [BitVec.ofNat 256 stop] ∧ Serialized c pre B out (lit stop) s m

structure SerialInput (c : Ir.Context) (counted : Bool) (a : Ty) (xs : List a.denote)
    (p : Ir.Expr) (P B lo : Nat) (s : Ir.Scope) (m : Ir.Machine) : Prop where
  ptr : p.eval c s.vars = BitVec.ofNat 256 P
  held : ArrayAt a xs m.memory lo m.heap P
  clear : ∀ cell, c.cells = some cell → cell.hi ≤ lo
  above : m.heap ≤ B
  fits : B + 32 * (xs.flatMap (serialWords counted a)).length < 2 ^ 256

theorem serial_turn (ih : SerialLaw counted a) (xs : List a.denote) (p : Ir.Expr)
    (P B lo idx : Nat) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (lt : idx + 1 < g.nextVar) (rp : Sim.Reads idx [p])
    (eval : ∀ s m, pre s m → SerialInput c counted a xs p P B lo s m) :
    Sat (loadAt (itemAt p (.var idx) a.size) a.size fun ws =>
      serial counted a ws (.var (idx + 1)) fun next => pure (.continue_ [next])) g
      fun code _ => Does c code (Turn idx [idx + 1] xs.length
        (SerialPrefix c counted a xs B pre) Q) Q := by
  let addr := itemAt p (.var idx) a.size
  let turn := Turn idx [idx + 1] xs.length (SerialPrefix c counted a xs B pre) Q
  have reads : Sim.Reads g.nextVar [addr] :=
    Reads.itemAt (rp.mono (by omega)) (Reads.var (by omega)) _
  have room (s m) (hp : turn s m) :
      ∃ s₀ i vals, i < xs.length ∧ SerialPrefix c counted a xs B pre i vals s₀ m ∧
        (∀ vals' m', SerialPrefix c counted a xs B pre (i + 1) vals' s₀ m' →
          Q (s.next vals' m')) ∧ SerialInput c counted a xs p P B lo s m ∧
        [s.vars (idx + 1)] = vals ∧ (addr.eval c s.vars).toNat = P + 32 + 32 * a.size * i ∧
        (addr.eval c s.vars).toNat + 32 * a.size ≤ m.heap := by
    obtain ⟨s₀, i, vals, bound, inv, _, same, at_, cursor, after⟩ := hp
    obtain ⟨m₀, hp, wrote, _⟩ := inv.2
    obtain ⟨ptr, arr, clear, above, fit⟩ := eval s₀ m₀ hp
    have heap : m.heap = m₀.heap := by rw [wrote.rest]
    have held := arr.wrote wrote (fun j r => Nat.le_trans above r.1)
    have ap : p.eval c s.vars = BitVec.ofNat 256 P := (Ir.Expr.eval_congr c p fun v hv =>
      same v (rp p List.mem_cons_self v hv)).trans ptr
    refine ⟨s₀, i, vals, bound, inv, after, ⟨ap, held, clear, by omega, fit⟩, cursor, ?_⟩
    have top := held.2.1
    have high := held.2.2.1
    have count := held.2.2.2.1
    have few := (m.memory.loadWord P).isLt
    have limit := Nat.mul_le_mul_left (32 * a.size) bound
    rw [Nat.mul_succ] at limit
    unfold addr
    rw [itemAt_eval c s.vars p (.var idx) a.size P i ap at_
      (by omega) (by omega) (by omega), toNat_lit (by omega)]
    exact ⟨rfl, by omega⟩
  refine loadAt_does (Q := fun _ => Q) addr a.size _ g turn
    (Turn.stable (by omega) (by simp; omega)) reads (fun s m hp => ?_) fun ws g' le rw => ?_
  · obtain ⟨_, _, _, _, _, _, input, _, pos, top⟩ := room s m hp
    have := input.held.2.2.1
    have := input.held.1
    exact ⟨by omega, fun cell h => by have := input.clear cell h; omega⟩
  refine serial_continue ih ws _ lo g' _ rw (Reads.var (Nat.lt_of_lt_of_le lt le.vars)) ?_
  rintro s m ⟨hp, words⟩
  obtain ⟨s₀, i, vals, bound, inv, after, input, cursor, pos, _⟩ := room s m hp
  let front := (xs.take i).flatMap (serialWords counted a)
  let value := serialWords counted a xs[i]
  let T := B + 32 * front.length
  have split := congrArg (fun ys => (ys.flatMap (serialWords counted a)).length)
    (List.take_append_drop (i + 1) xs)
  simp only [List.take_succ_eq_append_getElem bound, List.flatMap_append,
    List.flatMap_singleton, List.length_append] at split
  rw [pos] at words
  have above := input.above
  have arr := input.held
  have low := arr.1
  have top := arr.2.1
  refine ⟨xs[i], _, T, (List.cons.inj (cursor.trans inv.1)).1, words,
    arr.2.2.2.2 i bound, input.clear, by omega, arr.2.2.1, by unfold T; omega, ?_, ?_⟩
  · have := input.fits
    unfold T front
    omega
  · intro m' w data
    apply after
    simp only [SerialPrefix, List.take_succ_eq_append_getElem bound, List.flatMap_append,
      List.flatMap_singleton]
    have endEq : T + 32 * value.length = B + 32 * (front ++ value).length := by
      rw [List.length_append]
      unfold T
      omega
    refine ⟨congrArg (fun n => [BitVec.ofNat 256 n]) endEq, ?_⟩
    exact Serialized.append ⟨m, inv.2, w, data, congrArg (BitVec.ofNat 256) endEq.symm⟩

/-- The loop writes all elements without a leading count. The caller
chooses whether to store the count immediately before this range. -/
theorem serial_loop {post : Lowering → Ir.Outcome → Prop} (ih : SerialLaw counted a)
    (xs : List a.denote) (p start n : Ir.Expr) (P B lo : Nat)
    (use : Ir.Expr → LowerM Ir.Code) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (stable : Stable g.nextVar pre) (rp : Sim.Reads g.nextVar [p])
    (eval : ∀ s m, pre s m → SerialInput c counted a xs p P B lo s m ∧
      start.eval c s.vars = BitVec.ofNat 256 B ∧ n.eval c s.vars = BitVec.ofNat 256 xs.length)
    (cont : ∀ stop g₁, g.Le g₁ → Sim.Reads g₁.nextVar [stop] →
      Sat (use stop) g₁ fun k g₂ =>
        Does c k (Serialized c pre B (xs.flatMap (serialWords counted a)) stop) (post g₂)) :
    Sat (repeated n [start]
      (fun i state continue_ => do
        let cursor ← oneWord "a cursor" state
        loadAt (itemAt p i a.size) a.size fun ws =>
          serial counted a ws cursor fun next => continue_ [next])
      fun state => do use (← oneWord "a cursor" state)) g fun code g' =>
        Does c code pre (post g') := by
  refine repeated_does n _ _ _ g pre xs.length (SerialPrefix c counted a xs B pre)
    (fun _ _ _ _ h => by rw [h.1]; rfl) (fun s m hp => ?_) (fun g₁ _ next => ?_)
    (fun g₂ le next => ?_)
  · obtain ⟨input, pos, len⟩ := eval s m hp
    have few := input.held.2.2.2.1
    refine ⟨len, by rw [← few]; exact BitVec.isLt _, ?_⟩
    simp only [SerialPrefix, List.take_zero, List.flatMap_nil, List.length_nil, Nat.mul_zero,
      Nat.add_zero, List.map_cons, List.map_nil, pos]
    exact ⟨trivial, m, hp, Wrote.refl m _, rfl, rfl⟩
  · refine (Sat.forall (ι := Lowering) g fun g' =>
      serial_turn (c := c) (Q := post g') ih xs p P B lo g.nextVar g₁ pre
        (by rw [next]; exact Nat.lt_succ_self _) rp
        (fun s m hp => (eval s m hp).1)).mono fun _ _ each g' _ => each g'
  · let v := g.nextVar + 1
    refine (cont (.var v) g₂ le (Reads.var next)).mono fun _ _ d => d.weaken ?_
    rintro s m ⟨s₀, vals, rfl, inv⟩
    simp only [SerialPrefix, List.take_length] at inv
    obtain ⟨rfl, m₀, hp, w, words, _⟩ := inv
    let cur := BitVec.ofNat 256 (B + 32 * (xs.flatMap (serialWords counted a)).length)
    refine ⟨m₀, stable s₀ m₀ v cur (Nat.le_succ _) hp, w, words, ?_⟩
    change (s₀.vars.set v cur) v = _
    simp [Ir.Vars.set, cur]

end Omegyu.Compile.Codec
