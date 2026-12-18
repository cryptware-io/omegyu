import Omegyu.Compile.Law.Lower.Static

/-!
# Values of one word

A flat value occupies one word or none. A single word in code is one
expression, which computes the value's word (`rep_word`), whatever the
memory.  A panic reverts with the data of the source's failure
(`panicData_eq`), the selector of `Panic(uint256)` computed by the kernel.
-/

namespace Omegyu

/-- A value of one word. -/
def Ty.word : Ty → Bool
  | .uint _ | .address | .bool => true
  | _ => false

/-- A result of one word or none. -/
def Ty.flat : Ty → Bool
  | .tuple [] _ => true
  | τ => τ.word

end Omegyu

namespace Omegyu.Compile.Sim

open LowerM

/-- The selector of Solidity's `Panic(uint256)`. -/
theorem selectorBytes_panic : selectorBytes "Panic" [.u256] = ⟨#[0x4e, 0x48, 0x7b, 0x71]⟩ := by
  decide +kernel

/-- What a panic reverts with is the data of the failure. -/
theorem panicData_eq (code : Nat) : Ir.panicData code = (Failure.panic code).data := by
  simp only [Ir.panicData, Failure.data, selectorBytes_panic, wordBytes, List.foldl,
    ByteArray.empty_append]

theorem final_panic {β : Type} (ok : Ir.Outcome → β → State → Prop) (code : Nat) :
    Final ok (.reverted (Ir.panicData code)) (.error (.panic code)) :=
  .inr (panicData_eq code)

theorem Ty.word_cases {τ : Ty} (h : τ.word = true) :
    τ = .address ∨ τ = .bool ∨ ∃ n, τ = .uint n := by
  cases τ with
  | uint n => exact .inr (.inr ⟨n, rfl⟩)
  | address => exact .inl rfl
  | bool => exact .inr (.inl rfl)
  | _ => cases h

theorem Ty.flat_cases {τ : Ty} (h : τ.flat = true) :
    τ.word = true ∨ ∃ ns, τ = .tuple [] ns := by
  cases τ with
  | tuple τs ns =>
    cases τs with
    | nil => exact .inr ⟨ns, rfl⟩
    | cons => cases h
  | uint | address | bool => exact .inl rfl
  | _ => cases h

theorem leaves_word {M : Ir.Memory} {lo heap : Nat} {τ : Ty} (word : τ.word = true)
    (v : τ.denote) (ws : List U256) : Leaves M lo heap τ v ws ↔ ws = τ.encode v := by
  rcases Ty.word_cases word with rfl | rfl | ⟨n, rfl⟩ <;> exact Iff.rfl

theorem leaves_flat {M : Ir.Memory} {lo heap : Nat} {τ : Ty} (flat : τ.flat = true)
    (v : τ.denote) (ws : List U256) : Leaves M lo heap τ v ws ↔ ws = τ.encode v := by
  rcases Ty.flat_cases flat with word | ⟨ns, rfl⟩
  · exact leaves_word word v ws
  · exact Iff.rfl

theorem rep_flat {c : Ir.Context} {ρ : Ir.Vars} {m : Ir.Machine} {lo : Nat} {τ : Ty}
    (flat : τ.flat = true) (v : τ.denote) (ws : List Ir.Expr) :
    Rep c ρ m lo τ v ws ↔ ws.map (·.eval c ρ) = τ.encode v :=
  leaves_flat flat v _

theorem flat_of_word {τ : Ty} (word : τ.word = true) : τ.flat = true := by
  rcases Ty.word_cases word with rfl | rfl | ⟨n, rfl⟩ <;> rfl

/-- The word of a value of one word. -/
def wordOf (τ : Ty) (v : τ.denote) : U256 := (τ.encode v).headD 0

theorem encode_word {τ : Ty} (word : τ.word = true) (v : τ.denote) :
    τ.encode v = [wordOf τ v] := by
  rcases Ty.word_cases word with rfl | rfl | ⟨n, rfl⟩ <;> rfl

/-- Words of a value of one word: one expression, of its word. -/
theorem rep_word {c : Ir.Context} {ρ : Ir.Vars} {m : Ir.Machine} {lo : Nat} {τ : Ty}
    (word : τ.word = true) {v : τ.denote} {ws : List Ir.Expr} :
    Rep c ρ m lo τ v ws ↔ ∃ e, ws = [e] ∧ e.eval c ρ = wordOf τ v := by
  rw [rep_flat (flat_of_word word), encode_word word]
  constructor
  · intro same
    cases ws with
    | nil => simp at same
    | cons e rest =>
      cases rest with
      | nil => exact ⟨e, rfl, by simpa using same⟩
      | cons => simp at same
  · rintro ⟨e, rfl, same⟩
    simp [same]

/-- A known source variable of one word: its expression computes its word. -/
theorem Env.word {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars} {m : Ir.Machine}
    {lo : Nat} (env : Env c Γ ρ m lo) {τ : Ty} (word : τ.word = true) {v : τ.denote} {e : Ir.Expr}
    (mem : ⟨τ, v, [e]⟩ ∈ Γ) : e.eval c ρ = wordOf τ v := by
  obtain ⟨e', same, eval⟩ := (rep_word word).mp (env _ mem)
  cases same
  exact eval

/-- A fresh variable that holds the word of a value is a source variable of
it. -/
theorem Env.fresh {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars} {m : Ir.Machine}
    {lo n : Nat} (env : Env c Γ ρ m lo) (below : Below Γ n) {τ : Ty} (word : τ.word = true)
    (v : τ.denote) : Env c (⟨τ, v, [.var n]⟩ :: Γ) (ρ.set n (wordOf τ v)) m lo := by
  refine Env.cons ?_ (env.set below (Nat.le_refl _) _)
  rw [rep_word word]
  exact ⟨_, rfl, by simp [Ir.Expr.eval, Ir.Vars.set]⟩

/-- Expressions of the word of a value make a source variable of it. -/
theorem Env.known {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars} {m : Ir.Machine}
    {lo : Nat} (env : Env c Γ ρ m lo) {τ : Ty} (word : τ.word = true) {v : τ.denote}
    {e : Ir.Expr} (eval : e.eval c ρ = wordOf τ v) : Env c (⟨τ, v, [e]⟩ :: Γ) ρ m lo :=
  Env.cons ((rep_word word).mpr ⟨e, rfl, eval⟩) env

/-- The one word of a value that is one. -/
theorem oneWord_sat {what : String} {ws : List Ir.Expr} {g : Lowering}
    {Q : Ir.Expr → Lowering → Prop} (q : ∀ e, ws = [e] → Q e g) : Sat (oneWord what ws) g Q := by
  unfold oneWord
  split
  · exact Sat.pure' (q _ rfl)
  · exact Sat.throw'

theorem wordOf_uint {n : Fin 257} (v : BitVec n.val) : wordOf (.uint n) v = v.setWidth 256 := rfl

theorem toNat_wordOf_uint {n : Fin 257} (v : BitVec n.val) :
    (wordOf (.uint n) v).toNat = v.toNat := by
  rw [wordOf_uint, BitVec.toNat_setWidth]
  have := v.isLt
  have : 2 ^ n.val ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) (by omega)
  exact Nat.mod_eq_of_lt (by omega)

theorem wordOf_bool (b : Bool) : wordOf .bool b = Ir.ofBool b := by
  cases b <;> rfl

theorem ofBool_eq_zero (b : Bool) : Ir.ofBool b = 0 ↔ b = false := by
  cases b <;> decide

theorem ofBool_ne_zero (b : Bool) : Ir.ofBool b ≠ 0 ↔ b = true := by
  cases b <;> decide

/-- Two values of one word are equal when their words are. -/
theorem wordOf_inj {τ : Ty} (word : τ.word = true) {x y : τ.denote}
    (same : wordOf τ x = wordOf τ y) : x = y := by
  have fx := Ty.fits_of_static τ x (by rcases Ty.word_cases word with rfl | rfl | ⟨n, rfl⟩ <;> rfl)
  have fy := Ty.fits_of_static τ y (by rcases Ty.word_cases word with rfl | rfl | ⟨n, rfl⟩ <;> rfl)
  apply Ty.encode_injective τ fx fy
  rw [encode_word word, encode_word word, same]

/-- A step that sets a fresh variable keeps every source variable. -/
theorem le_fresh (g : Lowering) : g.Le { g with nextVar := g.nextVar + 1 } :=
  ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩

/-- A branch to a panic: the panic when the condition holds. -/
theorem run_check (c : Ir.Context) (cond : Ir.Expr) (k : Nat) (rest : Ir.Code) (s : Ir.Scope)
    (m : Ir.Machine) :
    (Ir.Code.branch cond (.panic k) rest).run c s m =
      if cond.eval c s.vars ≠ 0 then .reverted (Ir.panicData k) else rest.run c s m := rfl

end Omegyu.Compile.Sim
