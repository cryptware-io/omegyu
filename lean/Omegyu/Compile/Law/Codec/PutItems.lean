import Omegyu.Compile.Law.Codec.PutArray
import Omegyu.Compile.Law.Codec.Loop
import Omegyu.Compile.Law.Codec.Load

/-!
# Writing the elements of a dynamic array

The loop uses one cursor. The prefix already written occupies two ranges
of the output, leaving a gap for the offsets still to be written.

Mutations of the loop in isolation. Starting with zero breaks `putLoop_does`.
Using an extra word of stride breaks `putTurn_does`. Continuing with the
old cursor breaks `putContinue_does`.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

theorem offsets_snoc (x : List U256) : (ms : List (List U256)) → (N : Nat) →
    Abi.offsets (ms ++ [x]) N =
      Abi.offsets ms N ++ [BitVec.ofNat 256 (32 * (N + ms.flatten.length))]
  | [], _ => by simp [Abi.offsets]
  | m :: ms, N => by
    simp only [List.cons_append, Abi.offsets, offsets_snoc x ms, List.flatten_cons,
      List.length_append, Nat.add_assoc]

/-- The cursor and both output ranges after writing the first `i` values. -/
def Written (c : Ir.Context) (a : Ty) (xs : List a.denote) (B : Nat)
    (pre : Ir.Scope → Ir.Machine → Prop) (i : Nat) (vals : List U256)
    (s : Ir.Scope) (m : Ir.Machine) : Prop :=
  let ms := (xs.take i).map a.abi
  let t := 32 * (xs.length + ms.flatten.length)
  vals = [BitVec.ofNat 256 t] ∧
    Puts c pre B 0 xs.length (Abi.offsets ms xs.length) ms.flatten (lit t) s m

/-- Appending one element extends both ranges and moves the cursor. -/
theorem Written.step {c : Ir.Context} {a : Ty} {xs : List a.denote} {B : Nat}
    {pre : Ir.Scope → Ir.Machine → Prop} {i : Nat} {vals : List U256}
    {s : Ir.Scope} {m m' : Ir.Machine} (dyn : a.dynamic = true)
    (lt : i < xs.length) (inv : Written c a xs B pre i vals s m)
    (T : Nat) (tail : T = 32 * (xs.length + ((xs.take i).map a.abi).flatten.length))
    (w : Wrote m m' (Spans B (32 * i) T a.headSize (tailWords a xs[i])))
    (hd : wordsAt m'.memory (B + 32 * i) a.headSize = headOf a xs[i] T)
    (tl : wordsAt m'.memory (B + T) (tailWords a xs[i]) = tailOf a xs[i]) :
    Written c a xs B pre (i + 1) [BitVec.ofNat 256 (T + 32 * tailWords a xs[i])] s m' := by
  let ms := (xs.take i).map a.abi
  let t := 32 * (xs.length + ms.flatten.length)
  have len : (Abi.offsets ms xs.length).length = i := by
    rw [length_offsets, List.length_map, List.length_take, Nat.min_eq_left (by omega)]
  have tw := tailWords_dynamic dyn xs[i]
  have hs : a.headSize = 1 := by simp [Ty.headSize, dyn]
  subst T
  have both : Puts c pre B 0 xs.length
      (Abi.offsets ms xs.length ++ headOf a xs[i] t) (ms.flatten ++ tailOf a xs[i])
      (lit (t + 32 * tailWords a xs[i])) s m' := by
    refine Puts.then (t' := lit t) ?_ ?_
    · rw [len, length_headOf, hs]; omega
    · rw [len, Nat.zero_add]
      exact put_puts ⟨m, inv.2, w, hd, tl, eval_lit _ _ _⟩
  simp only [Written]
  rw [List.take_succ_eq_append_getElem lt, List.map_append, List.map_singleton,
    List.flatten_append, List.flatten_singleton, offsets_snoc]
  change _ ∧ Puts c pre B 0 xs.length (Abi.offsets ms xs.length ++
    [BitVec.ofNat 256 t]) (ms.flatten ++ a.abi xs[i]) _ s m'
  have endEq : 32 * (xs.length + (ms.flatten ++ a.abi xs[i]).length) =
      t + 32 * tailWords a xs[i] := by rw [List.length_append, tw]; unfold t; omega
  simp only [headOf, tailOf, dyn, ↓reduceIte] at both
  exact ⟨congrArg (fun n => [BitVec.ofNat 256 n]) endEq.symm, endEq.symm ▸ both⟩

/-- A loop turn uses the element writer on the value available at run time.
The next iteration receives exactly the end of that element's tail. -/
theorem putContinue_does {c : Ir.Context} {Q : Ir.Outcome → Prop} {a : Ty}
    (ih : PutLaw a) (small : a.small = true) (ws : List Ir.Expr) (base head tail : Ir.Expr)
    (B lo : Nat) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (rw : Sim.Reads g.nextVar ws) (rb : Sim.Reads g.nextVar [base])
    (rh : Sim.Reads g.nextVar [head]) (rt : Sim.Reads g.nextVar [tail])
    (facts : ∀ s m, pre s m → ∃ x ls h T,
      PutPre c ws base head tail a x ls B h T lo s m ∧
      ∀ m', Wrote m m' (Spans B h T a.headSize (tailWords a x)) →
        wordsAt m'.memory (B + h) a.headSize = headOf a x T →
        wordsAt m'.memory (B + T) (tailWords a x) = tailOf a x →
        Q (s.next [BitVec.ofNat 256 (T + 32 * tailWords a x)] m')) :
    Sat (put a ws base head tail fun ended => pure (.continue_ [ended])) g
      fun code _ => Does c code pre Q := by
  let ready (x : a.denote) (ls : List U256) (h T : Nat) (s : Ir.Scope) (m : Ir.Machine) :=
    PutPre c ws base head tail a x ls B h T lo s m ∧
      ∀ m', Wrote m m' (Spans B h T a.headSize (tailWords a x)) →
        wordsAt m'.memory (B + h) a.headSize = headOf a x T →
        wordsAt m'.memory (B + T) (tailWords a x) = tailOf a x →
        Q (s.next [BitVec.ofNat 256 (T + 32 * tailWords a x)] m')
  have stable (x ls h T) : Stable g.nextVar (ready x ls h T) := by
    rintro s m v w le ⟨⟨b, hd, t, words, rest⟩, after⟩
    exact ⟨⟨Stable.eval rb _ s m v w le b, Stable.eval rh _ s m v w le hd,
      Stable.eval rt _ s m v w le t, Stable.evals rw _ s m v w le words, rest⟩, after⟩
  refine (Sat.forall (ι := a.denote × List U256 × Nat × Nat) (a.zero, [], 0, 0)
    fun u => ih (c := c) (post := fun _ => Q) ws base head tail u.1 u.2.1 B u.2.2.1 u.2.2.2 lo
      (fun ended => pure (.continue_ [ended])) g (ready u.1 u.2.1 u.2.2.1 u.2.2.2) small
      (stable _ _ _ _) rw rb rh rt (fun _ _ hp => hp.1)
      (fun ended _ _ _ => Sat.pure' ?_)).mono fun _ _ each s m hp => ?_
  · rintro s m' ⟨m, ⟨_, after⟩, w, hd, tl, at_⟩
    simp only [Ir.Code.run, List.map_cons, List.map_nil, at_]
    exact after m' w hd tl
  · obtain ⟨x, ls, h, T, ok⟩ := facts s m hp
    exact each (x, ls, h, T) s m ok

/-- Input and output buffers at the start of the writer loop. -/
structure ArrayInput (c : Ir.Context) (a : Ty) (xs : List a.denote) (inner p : Ir.Expr)
    (B lo : Nat) (ptr : U256) (s : Ir.Scope) (m : Ir.Machine) : Prop where
  base : inner.eval c s.vars = BitVec.ofNat 256 B
  array : p.eval c s.vars = ptr
  held : Leaves m.memory lo m.heap (.array a) xs [ptr]
  clear : ∀ cells, c.cells = some cells → cells.hi ≤ lo
  high : m.heap < 2 ^ 64
  above : m.heap ≤ B
  fits : B + 32 * xs.length + 32 * (xs.map a.abi).flatten.length < 2 ^ 256

/-- Each turn reads one element and writes its offset and encoding. -/
theorem putTurn_does {c : Ir.Context} {Q : Ir.Outcome → Prop} {a : Ty}
    (dyn : a.dynamic = true) (small : a.small = true) (ih : PutLaw a)
    (xs : List a.denote) (inner p : Ir.Expr) (B lo idx : Nat) (ptr : U256)
    (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop) (lt : idx + 1 < g.nextVar)
    (ri : Sim.Reads idx [inner]) (rp : Sim.Reads idx [p])
    (eval : ∀ s m, pre s m → ArrayInput c a xs inner p B lo ptr s m) :
    Sat (loadAt (itemAt p (.var idx) a.size) a.size fun ws =>
      put a ws inner (.bin .add inner (times (.var idx) 32)) (.var (idx + 1))
        fun ended => pure (.continue_ [ended])) g fun code _ =>
      Does c code (Turn idx [idx + 1] xs.length (Written c a xs B pre) Q) Q := by
  let addr := itemAt p (.var idx) a.size
  let turn := Turn idx [idx + 1] xs.length (Written c a xs B pre) Q
  have rs : Sim.Reads g.nextVar [addr] :=
    Reads.itemAt (rp.mono (by omega)) (Reads.var (by omega)) _
  have sizeLe := size_le_of_small a small
  have room (s m) (hp : turn s m) :
      ∃ s₀ i vals, i < xs.length ∧ Written c a xs B pre i vals s₀ m ∧
        (∀ vals' m', Written c a xs B pre (i + 1) vals' s₀ m' → Q (s.next vals' m')) ∧
        ArrayInput c a xs inner p B lo ptr s m ∧
        s.vars idx = BitVec.ofNat 256 i ∧ [s.vars (idx + 1)] = vals ∧
        (addr.eval c s.vars).toNat = ptr.toNat + 32 + 32 * a.size * i ∧
        (addr.eval c s.vars).toNat + 32 * a.size ≤ m.heap ∧ lo ≤ ptr.toNat := by
    obtain ⟨s₀, i, vals, bound, inv, _, same, at_, cursor, after⟩ := hp
    obtain ⟨m₀, hp, w, _⟩ := inv.2
    obtain ⟨atB, atP, arr, clear, high, above, fits⟩ := eval s₀ m₀ hp
    have heap : m.heap = m₀.heap := by rw [w.rest]
    have held := Leaves.wrote w (fun j r => by unfold Spans Within at r; omega) high arr
    have ap : p.eval c s.vars = ptr := (Ir.Expr.eval_congr c p fun v hv =>
      same v (rp p List.mem_cons_self v hv)).trans atP
    have ab : inner.eval c s.vars = BitVec.ofNat 256 B := (Ir.Expr.eval_congr c inner fun v hv =>
      same v (ri inner List.mem_cons_self v hv)).trans atB
    refine ⟨s₀, i, vals, bound, inv, after, ⟨ab, ap, held, clear, by omega, by omega, fits⟩,
      at_, cursor, ?_⟩
    obtain ⟨q, eq, low, top, _⟩ := held
    cases eq
    have limit := Nat.mul_le_mul_left (32 * a.size) bound
    rw [Nat.mul_succ] at limit
    unfold addr
    rw [itemAt_eval c s.vars p (.var idx) a.size ptr.toNat i (by simpa using ap) at_
      (by omega) (by omega) (by omega), toNat_lit (by omega)]
    exact ⟨rfl, by omega, low⟩
  refine loadAt_does (Q := fun _ => Q) addr a.size _ g turn (Turn.stable (by omega) (by simp; omega)) rs
    (fun s m hp => ?_) fun ws g' le reads => ?_
  · obtain ⟨_, _, _, _, _, _, input, _, _, atP, top, low⟩ := room s m hp
    have := input.high
    exact ⟨by omega, fun cells found => by have := input.clear cells found; omega⟩
  have below : idx + 1 < g'.nextVar := Nat.lt_of_lt_of_le lt le.vars
  have rb := ri.mono (show idx ≤ g'.nextVar by omega)
  refine putContinue_does ih small ws inner _ _ B lo g' _ reads rb
    (Reads.bin.mpr ⟨rb, Reads.times (Reads.var (by omega)) _⟩) (Reads.var below) ?_
  rintro s m ⟨hp, words⟩
  obtain ⟨s₀, i, vals, bound, inv, after, input, at_, cursor, atP, top, low⟩ := room s m hp
  let t := 32 * (xs.length + ((xs.take i).map a.abi).flatten.length)
  rw [atP] at words
  refine ⟨xs[i], wordsAt m.memory (ptr.toNat + 32 + 32 * a.size * i) a.size, 32 * i, t, ?_, fun _ w hd tl =>
    after _ _ (Written.step dyn bound inv t rfl w hd tl)⟩
  obtain ⟨ab, _, ⟨q, eq, _, _, _, _, held⟩, clear, high, above, fits⟩ := input
  cases eq
  have hs : a.headSize = 1 := by simp [Ty.headSize, dyn]
  refine ⟨ab, ?_, (List.cons.inj (cursor.trans inv.1)).1, words, held i bound, clear,
    by omega, high, above, by rw [hs]; unfold t; omega, ?_⟩
  · show inner.eval c s.vars + (times (.var idx) 32).eval c s.vars = _
    rw [ab, times_eval c s.vars (.var idx) 32 i at_ (by decide) (by omega) (by omega),
      ← BitVec.ofNat_add, Nat.mul_comm i]
  · have split := congrArg (fun ys => (ys.map a.abi).flatten.length)
      (List.take_append_drop (i + 1) xs)
    simp only [List.take_succ_eq_append_getElem bound, List.map_append, List.map_singleton,
      List.flatten_append, List.flatten_singleton, List.length_append] at split
    rw [tailWords_dynamic dyn]
    unfold t
    omega

/-- At loop exit the offsets fill the head and the tails are contiguous. -/
theorem putLoop_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop} {a : Ty}
    (dyn : a.dynamic = true) (small : a.small = true) (ih : PutLaw a)
    (xs : List a.denote) (inner p count : Ir.Expr) (B lo : Nat) (ptr : U256)
    (use : Use) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (stable : Stable g.nextVar pre) (ri : Sim.Reads g.nextVar [inner])
    (rp : Sim.Reads g.nextVar [p])
    (eval : ∀ s m, pre s m → ArrayInput c a xs inner p B lo ptr s m ∧
      count.eval c s.vars = BitVec.ofNat 256 xs.length)
    (cont : ∀ t' g', g.Le g' → Sim.Reads g'.nextVar [t'] → Sat (use [t']) g' fun k g'' =>
      Does c k (Puts c pre B 0 xs.length (Abi.offsets (xs.map a.abi) xs.length)
        (xs.map a.abi).flatten t') (post g'')) :
    Sat (repeated count [times count 32]
      (fun i state continue_ => do
        let cursor ← oneWord "a cursor" state
        loadAt (itemAt p i a.size) a.size fun ws =>
          put a ws inner (.bin .add inner (times i 32)) cursor fun ended =>
            continue_ [ended]) use) g fun code g' => Does c code pre (post g') := by
  refine repeated_does count _ _ _ g pre xs.length (Written c a xs B pre)
    (fun _ _ _ _ h => by rw [h.1]; rfl) (fun s m hp => ?_) (fun g₁ _ next => ?_)
    (fun g₂ le next => ?_)
  · obtain ⟨input, hc⟩ := eval s m hp
    have := input.fits
    refine ⟨hc, by omega, ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, List.take_zero, List.flatten_nil,
        List.length_nil, Nat.add_zero]
      rw [times_eval c s.vars count 32 xs.length hc (by decide) (by omega) (by omega),
        Nat.mul_comm]
    · exact Puts.none hp (by simp [eval_lit])
  · refine (Sat.forall (ι := Lowering) g fun g' =>
      putTurn_does (c := c) (Q := post g') dyn small ih xs inner p B lo g.nextVar ptr
        g₁ pre (by rw [next]; exact Nat.lt_succ_self _) ri rp
        (fun s m hp => (eval s m hp).1)).mono fun _ _ each g' _ => each g'
  · let v := g.nextVar + 1
    refine (cont (.var v) g₂ le (Reads.var next)).mono fun _ _ does => does.weaken ?_
    rintro s m ⟨s₀, vals, rfl, inv⟩
    simp only [Written, List.take_length] at inv
    obtain ⟨rfl, m₀, hp, w, hd, tl, _⟩ := inv
    let cur := BitVec.ofNat 256 (32 * (xs.length + (xs.map a.abi).flatten.length))
    refine ⟨m₀, stable s₀ m₀ v cur (Nat.le_succ _) hp, w, hd, tl, ?_⟩
    change (s₀.vars.set v cur) v = _
    simp [Ir.Vars.set, cur, Nat.mul_add]

end Omegyu.Compile.Codec
