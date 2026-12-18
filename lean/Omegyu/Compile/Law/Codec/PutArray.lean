import Omegyu.Compile.Law.Codec.ArrayChecked
import Omegyu.Compile.Law.Codec.PutVector

/-!
# Writing arrays of static values

`putLaw_array_static`: an array of static values is written as its offset
in the head, then its count word and its values' words copied in one move
from where memory holds them: they are their encoding (`encode_of_leaves`).

Mutation checks on the isolated array branch of `put`. Swapping source and
destination breaks the copy proof. Removing the count word from the copy
size breaks the size proof.
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- Words in chunks of `k`, each one of `ms`, are `ms` flattened. -/
theorem wordsAt_flatten (M : Ir.Memory) (k : Nat) : (ms : List (List U256)) → (q : Nat) →
    (∀ i (lt : i < ms.length), wordsAt M (q + 32 * k * i) k = ms[i]) →
      wordsAt M q (ms.length * k) = ms.flatten
  | [], _, _ => by simp
  | w :: ms, q, each => by
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, wordsAt_append, List.flatten_cons]
    have first := each 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at first
    rw [first, wordsAt_flatten M k ms (q + 32 * k) fun i lt => ?_]
    have := each (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ, Nat.mul_succ] at this
    rw [← this]
    congr 1
    omega

/-- An array of static values: its offset in the head, then its count and
its values' words, copied in one move. -/
theorem putLaw_array_static {a : Ty} (static : a.dynamic = false) : PutLaw (.array a) := by
  intro c post ws base head tail x ls B h T lo use g pre small stable _ readsBase _ readsTail
    eval cont
  have size64 := size_le_of_small a small
  have abi : (Ty.array a).abi x = BitVec.ofNat 256 x.length :: (x.map a.abi).flatten := by
    simp [Ty.abi, Abi.sequence, static]
  have tw : tailWords (.array a) x = 1 + x.length * a.size := by
    rw [tailWords_dynamic rfl, abi, List.length_cons, length_flatten_static static x,
      Nat.add_comm]
  have comm : 32 * a.size * x.length = 32 * (x.length * a.size) := by
    rw [Nat.mul_assoc, Nat.mul_comm a.size]
  let N := 32 * (1 + x.length * a.size)
  let P := (ls.headD 0).toNat
  match ws with
  | [] => exact Sat.bind Sat.throw'
  | _ :: _ :: _ => exact Sat.bind Sat.throw'
  | [p] =>
  -- What the leaves say: the array at `P`, its values' words after its count.
  have held : ∀ s m, pre s m → (p.eval c s.vars).toNat = P ∧ lo ≤ P ∧
      P + 32 + 32 * (x.length * a.size) ≤ m.heap ∧
      wordsAt m.memory P (1 + x.length * a.size) = (Ty.array a).abi x := by
    intro s m hp
    obtain ⟨_, _, _, evals, leaves, _⟩ := eval s m hp
    obtain ⟨p', rfl, low, top, _, count, each⟩ := leaves
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at evals
    refine ⟨by rw [evals]; rfl, low, by rw [← comm]; exact top, ?_⟩
    change wordsAt m.memory p'.toNat (1 + x.length * a.size) = _
    have header := congrArg (BitVec.ofNat 256) count
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at header
    rw [abi, Nat.add_comm, wordsAt_succ, header]
    refine congrArg _ ?_
    have := wordsAt_flatten m.memory a.size (x.map a.abi) (p'.toNat + 32) fun i lt => ?_
    · simpa using this
    · rw [List.getElem_map, Ty.abi_of_static a _ static]
      simp only [List.length_map] at lt
      exact encode_of_leaves a static _ _ (each i lt)
  simp only [put, oneWord, pure_bind, static, Bool.false_eq_true, ↓reduceIte]
  let stored (m₀ : Ir.Machine) : Ir.Machine :=
    { m₀ with memory := m₀.memory.storeWord (B + h) (BitVec.ofNat 256 T) }
  let pre₁ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    (∃ m₀, pre s m₀ ∧ m = stored m₀) ∧
      (Ir.Expr.var g.nextVar).eval c s.vars = m.memory.loadWord P
  refine Sat.bind (Sat.freshVar' ?_)
  have le₁ : g.Le { g with nextVar := g.nextVar + 1 } :=
    ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  have stable₁ : Stable (g.nextVar + 1) pre₁ := by
    rintro s m u w lu ⟨⟨m₀, hp, same⟩, var⟩
    refine ⟨⟨m₀, stable s m₀ u w (by omega) hp, same⟩, ?_⟩
    rw [eval_set_one (Reads.var (Nat.lt_succ_self g.nextVar)) c s.vars lu w]
    exact var
  -- After the head and the count are read: the count is the array's.
  have counted : ∀ s m, pre₁ s m → ∃ m₀, pre s m₀ ∧ m = stored m₀ ∧
      (Ir.Expr.var g.nextVar).eval c s.vars = BitVec.ofNat 256 x.length := by
    rintro s m ⟨⟨m₀, hp, rfl⟩, var⟩
    obtain ⟨_, _, _, _, _, _, _, _, above, _, _⟩ := eval s m₀ hp
    obtain ⟨_, _, top, words⟩ := held s m₀ hp
    refine ⟨m₀, hp, rfl, ?_⟩
    rw [var]
    simp only [stored, loadWord_storeWord_apart _ _ (o := B + h) (o' := P) (.inl (by omega))]
    rw [abi, Nat.add_comm, wordsAt_succ] at words
    exact (List.cons.inj words).1
  refine Sat.bind (Sat.mono (Q := fun code g' => Does c code pre₁ (post g'))
    (fun written g' does => Sat.pure' ?_) ?_)
  rotate_left
  · have readsStart : Sim.Reads (g.nextVar + 1) [sum base tail] :=
      Reads.sum (readsBase.mono (Nat.le_succ _)) (readsTail.mono (Nat.le_succ _))
    refine named_does stable₁ readsStart fun start g₂ le₂ readsS => ?_
    have below : g.nextVar + 1 ≤ g₂.nextVar := le₂.vars
    let pre₂ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
      pre₁ s m ∧ start.eval c s.vars = (sum base tail).eval c s.vars
    have stable₂ : Stable g₂.nextVar pre₂ := by
      rintro s m u w lu ⟨h₁, same⟩
      refine ⟨stable₁ s m u w (Nat.le_trans below lu) h₁, ?_⟩
      rw [eval_set_one readsS c s.vars lu w, eval_set_one (readsStart.mono below) c s.vars lu w]
      exact same
    have readsCount : Sim.Reads g₂.nextVar [.var g.nextVar] :=
      Reads.var (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) below)
    have readsSpan : Sim.Reads g₂.nextVar
        [plus (times (.var g.nextVar) (32 * a.size)) 32] :=
      Reads.plus (Reads.times readsCount _) 32
    refine named_does stable₂ readsSpan fun size g₃ le₃ readsSize => ?_
    let pre₃ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
      pre₂ s m ∧ size.eval c s.vars =
        (plus (times (.var g.nextVar) (32 * a.size)) 32).eval c s.vars
    let pre₄ (s : Ir.Scope) (m : Ir.Machine) : Prop :=
      ∃ m₁, pre₃ s m₁ ∧ m = { m₁ with memory := m₁.memory.write (B + T) (m₁.memory.read P N) }
    -- What holds where the copy is made.
    have sized : ∀ s m, pre₃ s m → ∃ m₀, pre s m₀ ∧ m = stored m₀ ∧
        start.eval c s.vars = BitVec.ofNat 256 (B + T) ∧
        size.eval c s.vars = BitVec.ofNat 256 N := by
      rintro s m ⟨⟨h₁, atStart⟩, atSize⟩
      obtain ⟨m₀, hp, rfl, count⟩ := counted s _ h₁
      obtain ⟨atBase, _, atTail, _⟩ := eval s m₀ hp
      refine ⟨m₀, hp, rfl, by rw [atStart, eval_sum, atBase, atTail, BitVec.ofNat_add], ?_⟩
      rw [atSize, eval_plus]
      have times : (times (.var g.nextVar) (32 * a.size)).eval c s.vars =
          BitVec.ofNat 256 (x.length * (32 * a.size)) := by
        apply BitVec.eq_of_toNat_eq
        rw [eval_times c s.vars _ (by omega), count, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_mul_mod]
      rw [times, ← BitVec.ofNat_add]
      congr 1
      rw [Nat.mul_left_comm]
      omega
    have stable₃ : Stable g₃.nextVar pre₃ := by
      rintro s m u w lu ⟨h₂, same⟩
      refine ⟨stable₂ s m u w (Nat.le_trans le₃.vars lu) h₂, ?_⟩
      rw [eval_set_one readsSize c s.vars lu w,
        eval_set_one (readsSpan.mono le₃.vars) c s.vars lu w]
      exact same
    have stable₄ : Stable g₃.nextVar pre₄ := fun s m u w lu ⟨m₁, h₃, same⟩ =>
      ⟨m₁, stable₃ s m₁ u w lu h₃, same⟩
    refine Sat.bind (Sat.mono (Q := fun code g' => Does c code pre₄ (post g'))
      (fun rest g' does => Sat.pure' ?_) ?_)
    rotate_left
    · have readsEnd : Sim.Reads g₃.nextVar [.bin .add tail size] :=
        Reads.bin.mpr ⟨readsTail.mono (Nat.le_trans (Nat.le_succ _)
          (Nat.le_trans below le₃.vars)), readsSize⟩
      refine named_does stable₄ readsEnd fun t' g₄ le₄ readsT => ?_
      refine (cont t' g₄ (((le₁.trans le₂).trans le₃).trans le₄) readsT).mono fun k g₅ does =>
        does.weaken fun s m ⟨h₄, at_⟩ => ?_
      obtain ⟨m₁, h₃, rfl⟩ := h₄
      obtain ⟨m₀, hp, rfl, _, atSize⟩ := sized s m₁ h₃
      obtain ⟨_, _, atTail, _, _, _, _, _, above, before, fits⟩ := eval s m₀ hp
      obtain ⟨_, _, top, words⟩ := held s m₀ hp
      have hs : (Ty.array a).headSize = 1 := rfl
      rw [hs] at before
      rw [tw] at fits
      have copied := Wrote.write (stored m₀) (B + T) ((stored m₀).memory.read P N)
      rw [Ir.Memory.size_read] at copied
      refine ⟨m₀, hp, ?_, ?_, ?_, ?_⟩
      · rw [hs, tw]
        exact (Wrote.storeWord m₀ (B + h) _).trans copied
          (fun i r => .inl (by unfold Within at r ⊢; omega))
          (fun i r => .inr (by unfold Within at r ⊢; omega))
      · rw [hs, wordsAt_wrote copied fun i lo hi r => by unfold Within at r; omega]
        simp only [headOf, Ty.dynamic, ↓reduceIte]
        exact wordsAt_storeWord _ _ _
      · rw [tw, wordsAt_copy _ _ _ _ _ (Nat.le_refl _),
          wordsAt_wrote (Wrote.storeWord m₀ (B + h) _) fun i lo hi r => by
            unfold Within at r; omega, words]
        simp only [tailOf, Ty.dynamic, ↓reduceIte]
      · rw [at_, Ir.Expr.eval, atTail, atSize, tw]
        show BitVec.ofNat 256 T + BitVec.ofNat 256 N = _
        rw [← BitVec.ofNat_add]
    · refine does_mcopy (B + T) P N (fun s m h₃ => ?_) does
      obtain ⟨m₀, hp, rfl, atStart, atSize⟩ := sized s m h₃
      obtain ⟨_, _, _, _, _, clear, _, _, above, before, fits⟩ := eval s m₀ hp
      obtain ⟨atP, low, top, _⟩ := held s m₀ hp
      rw [tw] at fits
      refine ⟨by rw [atStart, toNat_ofNat_lt (by omega)], atP,
        by rw [atSize, toNat_ofNat_lt (by omega)], fun cells found => ?_, fun cells found => ?_⟩
      · have := clear cells found; omega
      · have := clear cells found; omega
  · -- The head, then the count.
    refine does_mstore (B + h) (BitVec.ofNat 256 T) (fun s m hp => ?_)
      (does_mload g.nextVar P (Nat.le_refl _) (fun s m u w lu ⟨m₀, hp, same⟩ =>
        ⟨m₀, stable s m₀ u w lu hp, same⟩) (fun s m ⟨m₀, hp, _⟩ => ?_) does)
    · obtain ⟨_, atHead, atTail, _, _, clear, low, _, above, before, fits⟩ := eval s m hp
      have hs : (Ty.array a).headSize = 1 := rfl
      rw [hs] at before
      rw [tw] at fits
      refine ⟨by rw [atHead, toNat_ofNat_lt (by omega)], atTail, fun cells found => ?_⟩
      have := clear cells found; omega
    · obtain ⟨_, _, _, _, _, clear, _, _, _, _, _⟩ := eval s m₀ hp
      obtain ⟨atP, low, _, _⟩ := held s m₀ hp
      exact ⟨atP, fun cells found => Nat.le_trans (clear cells found) low⟩

end Omegyu.Compile.Codec
