import Omegyu.Compile.Law.Lower.LoadElements

/-!
# Reading arrays of arbitrary elements

Allocation reserves the header and exactly the element words. The
element law covers nested payloads allocated after this buffer.
-/

namespace Omegyu.Compile.Sim.StorageArray

open LowerM
open Codec (Stable Does Grown)
open StorageHeader (withLength)

variable {S : Setting} {base : U256} {slot n : Ir.Expr} {g : Lowering}
  {pre : Ir.Scope → Ir.Machine → Prop} {post : Lowering → Ir.Outcome → Prop}
  {r : Region} {a : Ty} {xs : List a.denote}

/-- The payload leaves occupy the same buffer whether the emitter copies
a contiguous row or invokes a reader for each element. -/
theorem read_payload {P : Nat} {p : Ir.Expr} (law : Fetches a) (tags : a.tagsFit = true)
    (rp : Reads g.nextVar [p]) (stable : Stable g.nextVar pre)
    (input : ∀ s m, pre s m → slot.eval S.c s.vars = base ∧ Heap S.c S.lo m ∧ 32 ≤ S.lo ∧
      n.eval S.c s.vars = BitVec.ofNat 256 xs.length ∧ p.eval S.c s.vars = BitVec.ofNat 256 P ∧
      S.floor ≤ P ∧ address P a.size xs.length ≤ m.heap ∧ xs.length < 2 ^ 256 ∧
      (∀ x ∈ xs, a.StorageFits x) ∧
      (Image.many a.size a.image xs).Installed r (keccakWords [base]) m)
    (oom : ∀ g', Sim.AllowsLimit (post g')) {rest : LowerM Ir.Code}
    (cont : ∀ g₁, g.Le g₁ → Sat rest g₁ fun code g₂ =>
      Does S.c code (fun s m => ∃ m₀, pre s m₀ ∧ Filling S a xs P xs.length m₀ m) (post g₂)) :
    Sat (if a.size = 0 then rest else elements slot fun first => named first fun start =>
      if a.dynamic then repeated n [] (readOne r a start p) (fun _ => rest)
      else repeated (times n a.size) [] (StorageCopy.turn true r start p) (fun _ => rest)) g
        fun code g' => Does S.c code pre (post g') := by
  cases dyn : a.dynamic with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine copy (S := S) (base := base) (P := P) (xs := xs) dyn rp stable ?_ ?_
    · intro s m hp
      obtain ⟨key, heap, room, count, ptr, low, top, _, _, inst⟩ := input s m hp
      exact ⟨key, heap, room, count, ptr, low, top, inst⟩
    · intro g₁ le
      refine (cont g₁ le).mono fun _ _ run => run.weaken ?_
      rintro s _ ⟨m, M, hp, agree, rfl⟩
      have heap := (input s m hp).2.1
      refine ⟨m, hp, heap.machine rfl, Nat.le_refl _, ?_, rfl, ?_⟩
      · intro j lo hi
        exact (agree j lo).trans (storedAt_outside _ _ _ j (.inl hi)).symm
      · intro i _ hi
        have within : i * a.size + a.size ≤ (xs.flatMap a.encode).length := by
          rw [Image.length_static dyn, ← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hi
        have words := wordsAt_storedAt M (P + 32) _ _ _ within
        rw [Codec.chunk_flatMap _ _ (fun x => Ty.length_encode _ x dyn) xs i hi,
          Nat.mul_comm i, ← Nat.mul_assoc] at words
        simp only [StorageCopy.moved, ↓reduceIte, address, words]
        exact Codec.leaves_encode a dyn tags xs[i]
  | true =>
    simp only [Nat.ne_of_gt (Codec.Ty.size_pos a dyn), ↓reduceIte]
    refine first_slot (base := base) stable (fun s m hp => ?_) fun first g₁ le₁ rf => ?_
    · obtain ⟨key, heap, room, _⟩ := input s m hp
      exact ⟨key, heap, room⟩
    refine read_loop (base := keccakWords [base]) (xs := xs) (P := P)
      law rf (rp.mono le₁.vars) ?_ oom ?_
    · rintro s _ ⟨m, M, hp, key, _, rfl⟩
      obtain ⟨_, heap, room, count, ptr, low, top, few, fits, inst⟩ := input s m hp
      refine ⟨key, ptr, count, heap.machine rfl, room, low, top, few, fits, ?_⟩
      intro t w cell
      cases r <;> exact inst t w cell
    · intro g₂ le₂
      refine (cont g₂ (le₁.trans le₂)).mono fun _ _ run => run.weaken ?_
      rintro s _ ⟨_, ⟨m, M, hp, _, agree, rfl⟩, done⟩
      exact ⟨m, hp, done.heap, done.le, fun j lo hi => (agree j lo).trans (done.agree j lo hi),
        done.rest, done.items⟩

theorem read (law : Fetches a) (tags : a.tagsFit = true)
    (stable : Stable g.nextVar pre) (rn : Reads g.nextVar [n])
    (input : ∀ s m, pre s m → slot.eval S.c s.vars = base ∧ Heap S.c S.lo m ∧ 32 ≤ S.lo ∧
      n.eval S.c s.vars = BitVec.ofNat 256 xs.length ∧ xs.length < 2 ^ 256 ∧
      32 * a.size * xs.length < 2 ^ 64 ∧ (∀ x ∈ xs, a.StorageFits x) ∧
      (Image.many a.size a.image xs).Installed r (keccakWords [base]) m)
    (oom : ∀ g', Sim.AllowsLimit (post g')) {use : Use}
    (cont : ∀ p g₁, g.Le g₁ → Reads g₁.nextVar [p] → Sat (use [p]) g₁ fun code g₂ =>
      Does S.c code (fun s m => ∃ m₀, pre s m₀ ∧
        Fetched S (.array a) xs m₀ [p.eval S.c s.vars] m) (post g₂)) :
    Sat (allocate (plus (times n (32 * a.size)) 32) fun p => do
      let body ←
        (if a.size = 0 then use [p] else elements slot fun first => named first fun start =>
          if a.dynamic then repeated n [] (readOne r a start p) (fun _ => use [p])
          else repeated (times n a.size) [] (StorageCopy.turn true r start p) (fun _ => use [p]))
      return .mstore p n body) g fun code g' => Does S.c code pre (post g') := by
  let len := 32 * a.size * xs.length + 32
  refine Codec.allocate_does _ len S.lo _ _ _ stable
    (Codec.Reads.plus (Codec.Reads.times rn _) _) ?_ (fun _ _ _ exceeds g => oom g _ exceeds) ?_
  · intro s m hp
    obtain ⟨_, heap, _, count, _, bound, _⟩ := input _ _ hp
    refine ⟨?_, ?_, ?_, heap⟩
    · rw [Codec.eval_plus, Codec.times_bounded_product _ _ _ _ _ count
        (by rw [Nat.mul_comm xs.length]; omega), Nat.mul_comm xs.length, ← BitVec.ofNat_add]
    · simp [len, Nat.mul_assoc]
    · unfold len
      omega
  · intro p g₁ le₁ rp
    let ready (P : Nat) (s : Ir.Scope) (m₂ : Ir.Machine) :=
      ∃ m m₁, pre s m ∧ n.eval S.c s.vars = BitVec.ofNat 256 xs.length ∧
        Grown m m₁ ∧ P = m.heap ∧ m₁.heap = P + len ∧ p.eval S.c s.vars = BitVec.ofNat 256 P ∧
        m₂ = withLength m₁ P xs.length
    have stays (P : Nat) : Stable g₁.nextVar (ready P) := by
      rintro s _ v w le ⟨m, m₁, hp, count, grow, rfl, top, ptr, rfl⟩
      exact ⟨m, m₁, stable.mono le₁.vars _ _ _ _ le hp, Stable.eval (rn.mono le₁.vars) _
        s m _ _ le count, grow, rfl, top, Stable.eval rp _ s m _ _ le ptr, rfl⟩
    refine Sat.bind ((Sim.Sat.forall 0 fun P => read_payload (S := S) (base := base)
      (slot := slot) (n := n) (P := P) (r := r) (xs := xs) (post := post) (rest := use [p])
      law tags rp (stays P) ?_ oom ?_).mono fun code _ run => Sat.pure' ?_)
    · rintro s _ ⟨m, m₁, hp, count, grow, rfl, top, ptr, rfl⟩
      obtain ⟨key, heap, room, _, few, _, fits, inst⟩ := input _ _ hp
      refine ⟨key, (Codec.Heap.grow heap grow).machine rfl, room, count, ptr,
        heap.top.low, ?_, few, fits, ?_⟩
      · change address m.heap a.size xs.length ≤ m₁.heap
        unfold address
        unfold len at top
        omega
      · intro t w cell
        rw [grow.rest]
        cases r <;> exact inst t w cell
    · intro g₂ le₂
      refine (cont p g₂ (le₁.trans le₂) (rp.mono le₂.vars)).mono fun _ _ run => run.weaken ?_
      rintro s _ ⟨_, ⟨m, m₁, hp, _, grow, rfl, top, ptr, rfl⟩, done⟩
      rw [ptr]
      obtain ⟨_, heap, _, _, size, _⟩ := input _ _ hp
      exact ⟨m, hp, Filling.complete heap grow top size done⟩
    · rintro s m₁ ⟨m, hp, heap, grow, _, ptr, top⟩
      have high := heap.high
      have count := (input s m hp).2.2.2.1
      rw [Ir.Code.run, ptr, Codec.toNat_lit (by omega), hit_above heap.guarded]
      simp only [Bool.false_eq_true, ↓reduceIte, count]
      exact run m.heap _ _ ⟨m, m₁, hp, count, grow, rfl, top, ptr, rfl⟩

-- Report a changed loop at the application of its law, without unfolding the whole emitter.
attribute [local irreducible] LowerM.Sat repeated elements allocate

theorem fetch (law : Fetches a) (tags : a.tagsFit = true) :
    Fetches (.array a) := by
  intro S r base xs slot i use g pre post rs stable input oom cont
  rw [loadValue]
  simp only [bind_branches]
  refine Codec.named_does stable (rs.slotAt i) fun here g₁ le₁ rh => ?_
  let n := Ir.Expr.var g₁.nextVar
  let namedPre (s : Ir.Scope) (m : Ir.Machine) := pre s m ∧ here.eval S.c s.vars = base
  let ready (s : Ir.Scope) (m : Ir.Machine) :=
    namedPre s m ∧ n.eval S.c s.vars = BitVec.ofNat 256 xs.length
  have stays : Stable g₁.nextVar namedPre := (stable.mono le₁.vars).and (Stable.eval rh _)
  refine Sat.bind (Sim.Sat.freshVar_le fun g₂ le₂ fresh => ?_)
  have rn : Reads g₂.nextVar [n] := Reads.var (by rw [fresh]; exact Nat.lt_succ_self _)
  have kept : Stable g₂.nextVar ready := (stays.mono le₂.vars).and (Stable.eval rn _)
  refine Sat.bind ((read (S := S) (slot := here) (r := r) (base := base) (xs := xs)
    (post := post) (use := use) law tags kept rn ?_ oom ?_).mono fun _ _ run => Sat.pure' ?_)
  · rintro s m ⟨⟨hp, key⟩, count⟩
    obtain ⟨_, heap, room, fits, inst⟩ := input s m hp
    rw [Ty.image] at inst
    exact ⟨key, heap, room, count, fits.1, fits.2.1, fits.2.2, inst.header.2⟩
  · intro p g₃ le₃ rp
    refine (cont _ _ (le₁.trans (le₂.trans le₃)) rp).mono fun _ g₄ run => (run g₄ (.refl _)).weaken ?_
    rintro s m ⟨m₀, ⟨⟨hp, _⟩, _⟩, fetched⟩
    exact ⟨m₀, hp, fetched⟩
  · rintro s m ⟨hp, eq⟩
    obtain ⟨start, _, _, _, inst⟩ := input s m hp
    rw [Ty.image] at inst
    have key := eq.trans ((eval_slotAt _ _ _ _).trans start)
    rw [run_sload, key, inst.header.1]
    exact run _ m ⟨stays _ _ _ _ (Nat.le_refl _) ⟨hp, key⟩,
      by simp [n, Ir.Expr.eval, Ir.Vars.set]⟩

end Omegyu.Compile.Sim.StorageArray
