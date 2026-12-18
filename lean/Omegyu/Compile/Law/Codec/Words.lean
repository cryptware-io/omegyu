import Omegyu.Compile.Law.Codec.Source

/-!
# Static words, read and checked

`words src τs offset use` reads a word for each of the leaf types `τs`, a
word apart from `offset`, and reverts unless each word encodes a value of
its type (`leafOk`, what `validated` checks).  `words_does`: from where
`offset` is the address `a`, it continues with expressions of the words
`wordsFrom W a τs.length` when they are all valid, and reverts otherwise.
-/

namespace Omegyu.Compile.Codec

open LowerM

/-- Whether a word encodes a value of a one-word type, as `invalid` checks
it: the bits above an integer's, an address's or a boolean's zero, a
signed integer's word the sign extension of its low bits, and the bytes
after a fixed byte string's zero. -/
def leafOk : Ty → U256 → Bool
  | .uint n, w => if n.val < 256 then w >>> n.val == 0 else true
  | .int n, w => if n.val < 256 then w == (w.setWidth n.val).signExtend 256 else true
  | .address, w => w >>> 160 == 0
  | .bool, w => w >>> 1 == 0
  | .fixed n, w => if n.val < 32 then w <<< (8 * n.val) == 0 else true
  | .tuple _ _, _ | .bytes, _ | .string, _ | .array _, _ | .vector _ _ _, _ | .wide _, _
  | .sum _ _ _, _ => true

/-- `leafOk` of each word, as `validated` checks them. -/
def leavesOk : List Ty → List U256 → Bool
  | τ :: τs, w :: ws => leafOk τ w && leavesOk τs ws
  | _, _ => true

/-- `n` words a word apart from an address. -/
def wordsFrom (W : Nat → U256) (a n : Nat) : List U256 :=
  (List.range n).map fun k => W (a + 32 * k)

@[simp] theorem length_wordsFrom (W : Nat → U256) (a n : Nat) : (wordsFrom W a n).length = n := by
  simp [wordsFrom]

theorem wordsFrom_succ (W : Nat → U256) (a n : Nat) :
    wordsFrom W a (n + 1) = W a :: wordsFrom W (a + 32) n := by
  apply List.ext_getElem (by simp)
  intro i _ _
  cases i with
  | zero => simp [wordsFrom]
  | succ i =>
    simp only [wordsFrom, List.getElem_map, List.getElem_range, List.getElem_cons_succ]
    congr 1
    omega

theorem wordsFrom_add (W : Nat → U256) (a n k : Nat) :
    wordsFrom W a (n + k) = wordsFrom W a n ++ wordsFrom W (a + 32 * n) k := by
  induction n generalizing a with
  | zero => simp [wordsFrom]
  | succ n ih =>
    rw [Nat.add_right_comm, wordsFrom_succ, ih, wordsFrom_succ]
    simp only [List.cons_append]
    congr 3
    omega

theorem shr_lit (x : U256) (n : Nat) (small : n < 256) :
    Ir.Op2.eval .shr (BitVec.ofNat 256 n) x = x >>> n := by
  have h : (BitVec.ofNat 256 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  show x >>> (BitVec.ofNat 256 n).toNat = _
  rw [h]

theorem shl_lit (x : U256) (n : Nat) (small : n < 256) :
    Ir.Op2.eval .shl (BitVec.ofNat 256 n) x = x <<< n := by
  have h : (BitVec.ofNat 256 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  show (if (BitVec.ofNat 256 n).toNat < 256 then x <<< (BitVec.ofNat 256 n).toNat else 0) = _
  rw [h, ite_eq_left_iff.mpr (fun no => absurd small no)]

/-- The check `invalid` makes of a word is zero exactly when the word is
valid. -/
theorem invalid_eval (c : Ir.Context) (ρ : Ir.Vars) (τ : Ty) (e : Ir.Expr) (bad : Ir.Expr)
    (found : invalid τ e = some bad) : bad.eval c ρ = 0 ↔ leafOk τ (e.eval c ρ) = true := by
  cases τ with
  | uint n =>
    change (if n.val < 256 then some (.bin .shr (lit n.val) e) else none) = some bad at found
    by_cases small : n.val < 256
    · simp only [small, ↓reduceIte, Option.some.injEq] at found
      subst found
      show Ir.Op2.eval .shr (BitVec.ofNat 256 n.val) (e.eval c ρ) = 0 ↔ _
      rw [shr_lit _ _ small]
      simp [leafOk, small]
    · simp [small] at found
  | int n =>
    change (if n.val < 256 then some (.bin .xor e (signExtended n.val e)) else none) = some bad
      at found
    by_cases small : n.val < 256
    · simp only [small, ↓reduceIte, Option.some.injEq] at found
      subst found
      have := Signed.outside_zero n.val e c ρ
      simp only [leafOk, small, ↓reduceIte, beq_iff_eq]
      exact this
    · simp [small] at found
  | address =>
    change some (.bin .shr (lit 160) e) = some bad at found
    rw [Option.some.injEq] at found
    subst found
    show Ir.Op2.eval .shr (BitVec.ofNat 256 160) (e.eval c ρ) = 0 ↔ _
    rw [shr_lit _ _ (by decide)]
    simp [leafOk]
  | bool =>
    change some (.bin .shr (lit 1) e) = some bad at found
    rw [Option.some.injEq] at found
    subst found
    show Ir.Op2.eval .shr (BitVec.ofNat 256 1) (e.eval c ρ) = 0 ↔ _
    rw [shr_lit _ _ (by decide)]
    simp [leafOk]
  | fixed n =>
    change (if n.val < 32 then some (.bin .shl (lit (8 * n.val)) e) else none) = some bad at found
    by_cases small : n.val < 32
    · simp only [small, ↓reduceIte, Option.some.injEq] at found
      subst found
      show Ir.Op2.eval .shl (BitVec.ofNat 256 (8 * n.val)) (e.eval c ρ) = 0 ↔ _
      rw [shl_lit _ _ (by omega)]
      simp [leafOk, small]
    · simp [small] at found
  | tuple | bytes | string | array | vector | wide | sum => cases found

theorem leafOk_of_none (τ : Ty) (e : Ir.Expr) (w : U256) (found : invalid τ e = none) :
    leafOk τ w = true := by
  cases τ with
  | uint n =>
    change (if n.val < 256 then some (Ir.Expr.bin .shr (lit n.val) e) else none) = none at found
    by_cases small : n.val < 256
    · simp [small] at found
    · simp [leafOk, small]
  | int n =>
    change (if n.val < 256 then some (Ir.Expr.bin .xor e (signExtended n.val e)) else none) =
      none at found
    by_cases small : n.val < 256
    · simp [small] at found
    · simp [leafOk, small]
  | address | bool => cases found
  | fixed n =>
    change (if n.val < 32 then some (Ir.Expr.bin .shl (lit (8 * n.val)) e) else none) = none
      at found
    by_cases small : n.val < 32
    · simp [small] at found
    · simp [leafOk, small]
  | tuple | bytes | string | array | vector | wide | sum => rfl

/-- What `validated` does: the code after it when every word is valid, a
revert without data otherwise. -/
theorem run_validated (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) (rest : Ir.Code) :
    (τs : List Ty) → (es : List Ir.Expr) →
    (validated τs es rest).run c s m =
      if leavesOk τs (es.map (·.eval c s.vars)) then rest.run c s m else .reverted .empty
  | τ :: τs, e :: es => by
    have ih := run_validated c s m rest τs es
    simp only [validated, List.map_cons, leavesOk]
    split
    · next bad found =>
      rw [run_branch, ih]
      by_cases ok : leafOk τ (e.eval c s.vars) = true
      · have zero := (invalid_eval c s.vars τ e bad found).mpr ok
        simp [zero, ok]
      · have nz : bad.eval c s.vars ≠ 0 := fun z =>
          ok ((invalid_eval c s.vars τ e bad found).mp z)
        simp only [ne_eq, nz, not_false_eq_true, ↓reduceIte, run_revertEmpty]
        simp [Bool.eq_false_iff.mpr ok]
    · next found =>
      rw [ih, leafOk_of_none τ e _ found, Bool.true_and]
  | [], _ => by simp [validated, leavesOk]
  | _ :: _, [] => by simp [validated, leavesOk]

theorem leavesOk_cons (τ : Ty) (τs : List Ty) (w : U256) (ws : List U256) :
    leavesOk (τ :: τs) (w :: ws) = (leafOk τ w && leavesOk τs ws) := rfl

/-- Reading static words: from where `offset` is `a`, the code goes on with
expressions of the words from `a` when each is valid for its type, and
reverts without data otherwise. -/
theorem words_does {c : Ir.Context} {src : Source} (M : Model c src)
    {post : Lowering → Ir.Outcome → Prop} :
    (τs : List Ty) → (offset : Ir.Expr) → (a : Nat) → (use : Use) → (g : Lowering) →
    (pre : Ir.Scope → Ir.Machine → Prop) →
    M.vars ≤ g.nextVar → Stable g.nextVar pre → Sim.Reads g.nextVar [offset] →
    (∀ s m, pre s m → M.inv s m ∧ offset.eval c s.vars = BitVec.ofNat 256 a ∧
      M.start ≤ a ∧ a + 32 * τs.length ≤ M.stop) →
    ((∃ s m, pre s m) → leavesOk τs (wordsFrom M.W a τs.length) = false →
      ∀ g', post g' (.reverted .empty)) →
    (∀ es g₁, g.Le g₁ → Sim.Reads g₁.nextVar es →
      Sat (use es) g₁ fun k g₂ => Does c k
        (fun s m => pre s m ∧ es.map (·.eval c s.vars) = wordsFrom M.W a τs.length ∧
          leavesOk τs (wordsFrom M.W a τs.length) = true) (post g₂)) →
    Sat (words src τs offset use) g fun code g' => Does c code pre (post g')
  | [], offset, a, use, g, pre, _, _, _, _, _, cont => by
    simp only [words]
    exact (cont [] g (.refl g) (fun _ mem => nomatch mem)).mono fun k _ does s m h =>
      does s m ⟨h, by simp [wordsFrom], by simp [leavesOk]⟩
  | τ :: τs, offset, a, use, g, pre, vars, stable, reads, eval, bad, cont => by
    simp only [words]
    simp only [List.length_cons] at eval bad cont
    refine M.word offset a _ g pre post vars stable reads
      (fun s m h => by have := eval s m h; exact ⟨this.1, this.2.1, this.2.2.1, by omega⟩) ?_
    intro e g₁ le₁ readsE
    refine named_does (pre := fun s m => pre s m ∧ e.eval c s.vars = M.W a)
      ((stable.mono le₁.vars).and (Stable.eval readsE _)) readsE ?_
    intro v g₂ le₂ readsV
    refine Sat.bind ?_
    have stable₂ : Stable g₂.nextVar fun s m => ((pre s m ∧ e.eval c s.vars = M.W a) ∧
        v.eval c s.vars = e.eval c s.vars) ∧ leafOk τ (M.W a) = true :=
      ((((stable.mono le₁.vars).and (Stable.eval readsE _)).mono le₂.vars).and
        (fun s m x w hx h => by
          have e₁ := Stable.eval readsV (v.eval c s.vars) s m x w hx rfl
          have e₂ := Stable.eval (readsE.mono le₂.vars) (e.eval c s.vars) s m x w hx rfl
          rw [e₁, e₂]; exact h)).and (Stable.const _)
    have offsetReads : Sim.Reads g₂.nextVar [plus offset 32] :=
      Reads.plus (reads.mono (Nat.le_trans le₁.vars le₂.vars)) 32
    have rest := words_does M τs (plus offset 32) (a + 32) (fun vs => use (v :: vs)) g₂ _
      (Nat.le_trans vars (Nat.le_trans le₁.vars le₂.vars)) stable₂ offsetReads
      (fun s m h => by
        have ⟨inv, at_, low, high⟩ := eval s m h.1.1.1
        exact ⟨inv, by rw [eval_plus, at_, BitVec.ofNat_add], by omega, by omega⟩)
      (fun ⟨s, m, h⟩ no => bad ⟨s, m, h.1.1.1⟩
        (by rw [wordsFrom_succ, leavesOk_cons, no, Bool.and_false]))
      (fun es g₃ le₃ readsEs => by
        refine (cont (v :: es) g₃ (le₁.trans (le₂.trans le₃))
          (Reads.cons.mpr ⟨readsV.mono le₃.vars, readsEs⟩)).mono fun k _ does s m h => ?_
        obtain ⟨⟨⟨⟨hpre, he⟩, hv⟩, hok⟩, hes, hrest⟩ := h
        refine does s m ⟨hpre, ?_, ?_⟩
        · simp only [List.map_cons, hv, he, hes, wordsFrom_succ]
        · rw [wordsFrom_succ, leavesOk_cons, hok, hrest, Bool.and_true])
    refine rest.mono fun r g₃ does => Sat.pure' ?_
    intro s m h
    rw [run_validated]
    simp only [List.map_singleton, leavesOk, Bool.and_true]
    have hv : v.eval c s.vars = M.W a := h.2.trans h.1.2
    rw [hv]
    split
    · next ok => exact does s m ⟨h, ok⟩
    · next no =>
      exact bad ⟨s, m, h.1.1⟩
        (by rw [wordsFrom_succ, leavesOk_cons, Bool.eq_false_iff.mpr no, Bool.false_and]) g₃

end Omegyu.Compile.Codec
