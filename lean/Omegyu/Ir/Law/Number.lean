import Omegyu.Ir.Law.Fold
import Omegyu.Ir.Law.Free
import Omegyu.Ir.Pass.Number

/-!
# Numbering keeps what code does

Numbered code ends every call as the code did, from every machine and in
every scope: `Code.run_number`.  The equations the pass knows at a point
hold there (`Facts.Holds`): a binding's holds after it, what a branch
tells holds in its arm, and an equation reading a variable is forgotten
where the variable is bound again.  Under equations that hold, a word is
at most the number they and its form bound it by (`Facts.most_eval`).

Rejected mutations of `Pass/Number.lean`:

| Mutation | Rejected at |
|---|---|
| omit the index from the count's shadowing check | `Facts.inLoop_holds` |
| run a turn with the next index instead of the current one | `turns_bounded` |
| `or` uses only its left operand's bound | `Op2.most_eval` |
| `sub` counts as commutative | `Expr.key_eval` |
| a binding keeps the equations that read its variable | `Facts.set_holds` |
| a join point's body keeps the equations that read its parameters | `Code.run_numberUnder` |
| a loop's body keeps the equations that read its index | `Code.run_numberUnder` |
| `lt x y` not zero records `lt y x` as 1, not 0 | `Expr.told_holds` |
| `shr s x` is 0 where `x` is at most `2^s`, not below it | `Facts.ranged_eval` |
| the code after an invocation keeps the equations that read its results | `Code.run_numberUnder` |
-/

namespace Omegyu.Ir

/-- Equations hold under values of the variables when the two sides of
each have one value. -/
def Facts.Holds (c : Context) (ρ : Vars) (K : Facts) : Prop :=
  ∀ f ∈ K, f.1.eval c ρ = f.2.eval c ρ

/-- A word that is 1 or 0 is not zero when it is 1. -/
private theorem ofBool_bne (b : Bool) : (ofBool b != 0) = b := by
  cases b <;> decide

private theorem set_other {ρ : Vars} {v u : Var} (w : U256) (other : u ≠ v) :
    ρ.set v w u = ρ u := by
  simp [Vars.set, other]

private theorem bind_other {ρ : Vars} {u : Var} (ps : List Var) (ws : List U256) (other : u ∉ ps) :
    ρ.bind ps ws u = ρ u := by
  induction ps generalizing ρ ws with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.mem_cons, not_or] at other
    simp only [Vars.bind]
    rw [ih _ other.2, set_other _ other.1]

namespace Expr

/-- An expression matched as its key has its value. -/
theorem key_eval (c : Context) (ρ : Vars) (e : Expr) : e.key.eval c ρ = e.eval c ρ := by
  cases e with
  | bin op x y =>
    cases op <;>
      simp only [key, Op2.commutes, Bool.true_and, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte] <;>
      (try split) <;>
      simp only [eval, Op2.eval, BitVec.add_comm, BitVec.mul_comm, BitVec.and_comm,
        BitVec.or_comm, BitVec.xor_comm, Bool.beq_comm]
  | _ => rfl

/-- A variable bound again does not change an expression that does not read it. -/
theorem eval_set_unread (c : Context) {ρ : Vars} {v : Var} (w : U256) {e : Expr}
    (unread : v ∉ e.free) : e.eval c (ρ.set v w) = e.eval c ρ :=
  eval_congr c e fun _ hu => set_other w fun same => unread (same ▸ hu)

end Expr

private theorem le_greatest (w : U256) : w.toNat ≤ greatest :=
  Nat.le_sub_one_of_lt w.isLt

private theorem ofBool_toNat (b : Bool) : (ofBool b).toNat ≤ 1 := by
  cases b <;> decide

private theorem ofBool_zero {b : Bool} : ofBool b = 0 ↔ b = false := by
  cases b <;> decide

private theorem ofBool_one {b : Bool} : ofBool b = 1 ↔ b = true := by
  cases b <;> decide

private theorem ofBool_decide_pos {p : Prop} [Decidable p] (h : p) : ofBool (decide p) = 1 := by
  simp [ofBool, h]

private theorem ofBool_decide_neg {p : Prop} [Decidable p] (h : ¬p) : ofBool (decide p) = 0 := by
  simp [ofBool, h]

theorem Expr.includes_le {c : Context} {ρ : Vars} {e x : Expr} (sub : e.includes x = true) :
    (e.eval c ρ).toNat ≤ (x.eval c ρ).toNat := by
  fun_induction Expr.includes e x with
  | case1 x y ihx ihy =>
    simp only [Bool.or_eq_true, beq_iff_eq] at sub
    rcases sub with (rfl | left) | right
    · exact Nat.le_refl _
    · simp only [eval, Op2.eval, BitVec.toNat_or]
      exact Nat.le_trans (ihx left) Nat.left_le_or
    · simp only [eval, Op2.eval, BitVec.toNat_or]
      exact Nat.le_trans (ihy right) Nat.right_le_or
  | case2 => rw [beq_iff_eq.mp sub]; exact Nat.le_refl _

/-- An expression is at most the number an equation that holds bounds it by. -/
theorem Fact.bound_holds {c : Context} {ρ : Vars} (e : Expr) {f : Fact}
    (holds : f.1.eval c ρ = f.2.eval c ρ) : (e.eval c ρ).toNat ≤ f.bound e := by
  unfold Fact.bound
  split
  next k x w =>
    split
    next same =>
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      obtain ⟨sub, rfl⟩ := same
      apply Nat.le_trans (Expr.includes_le sub)
      exact BitVec.le_def.1 (BitVec.not_lt.1 (of_decide_eq_false (ofBool_zero.1 holds)))
    next => exact le_greatest _
  next =>
    split
    next same =>
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      obtain ⟨sub, rfl⟩ := same
      apply Nat.le_trans (Expr.includes_le sub)
      exact Nat.le_sub_one_of_lt (BitVec.lt_def.1 (of_decide_eq_true (ofBool_one.1 holds)))
    next => exact le_greatest _
  next =>
    split
    next same =>
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      obtain ⟨⟨sub, rfl⟩, _⟩ := same
      apply Nat.le_trans (Expr.includes_le sub)
      have zero := congrArg BitVec.toNat holds
      simp only [Expr.eval, Op2.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at zero
      have below := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 zero
      exact Nat.le_sub_one_of_lt below
    next => exact le_greatest _
  next => exact le_greatest _

/-- A fact of the call is at most its bound. -/
theorem Env.most_eval (c : Context) (x : Env) : (x.eval c).toNat ≤ x.most := by
  have address (a : Address) : (a.setWidth 256).toNat ≤ 2 ^ 160 - 1 := by
    rw [BitVec.toNat_setWidth]
    exact Nat.le_sub_one_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)
  cases x
  all_goals first | exact address _ | exact le_greatest _

-- Bound the high bits recursively. The low bit of either operand pays for the low bit of OR.
private theorem or_le_sum (x y : Nat) : x ||| y ≤ x + y := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    by_cases zero : y = 0
    · simp [zero]
    have upper := ih (y / 2) (by omega) (x / 2)
    rw [← Nat.or_div_two] at upper
    have low : (x ||| y) % 2 = 1 → x % 2 = 1 ∨ y % 2 = 1 := Nat.or_mod_two_eq_one.mp
    omega

/-- An instruction's value is at most the bound of its operands' bounds. -/
theorem Op2.most_eval (op : Op2) {x y : U256} {a b : Nat} (hx : x.toNat ≤ a)
    (hy : y.toNat ≤ b) : (op.eval x y).toNat ≤ op.most a b := by
  cases op <;> simp only [Op2.eval, Op2.most]
  case add =>
    rw [Nat.le_min]
    refine ⟨le_greatest (x + y), ?_⟩
    rw [BitVec.toNat_add]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add hx hy)
  case or =>
    rw [Nat.le_min]
    refine ⟨le_greatest (x ||| y), ?_⟩
    rw [BitVec.toNat_or]
    exact Nat.le_trans (or_le_sum _ _) (Nat.add_le_add hx hy)
  case shl =>
    split
    · split
      · rw [Nat.le_min]
        refine ⟨le_greatest _, ?_⟩
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
        exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul hy (Nat.pow_le_pow_right (by decide) hx))
      · exact le_greatest _
    · exact Nat.zero_le _
  case mul =>
    rw [Nat.le_min]
    refine ⟨le_greatest (x * y), ?_⟩
    rw [BitVec.toNat_mul]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.mul_le_mul hx hy)
  case div =>
    split
    · exact Nat.zero_le _
    · rw [BitVec.toNat_udiv]
      exact Nat.le_trans (Nat.div_le_self _ _) hx
  case mod =>
    split
    · exact Nat.zero_le _
    · rename_i nonzero
      have positive : 0 < y.toNat := by
        rw [Nat.pos_iff_ne_zero]
        exact fun zero => nonzero (BitVec.eq_of_toNat_eq zero)
      rw [BitVec.toNat_umod, Nat.le_min]
      have := Nat.mod_lt x.toNat positive
      exact ⟨Nat.le_trans (Nat.mod_le _ _) hx, by omega⟩
  case lt | gt | eq => exact ofBool_toNat _
  case and =>
    rw [BitVec.toNat_and, Nat.le_min]
    exact ⟨Nat.le_trans Nat.and_le_left hx, Nat.le_trans Nat.and_le_right hy⟩
  case shr =>
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.le_trans (Nat.div_le_self _ _) hy
  case byte =>
    split
    · exact Nat.zero_le _
    · rw [BitVec.toNat_and]
      exact Nat.and_le_right
  all_goals exact le_greatest _

namespace Facts

/-- An equation that holds added to equations that hold. -/
theorem holds_cons {c : Context} {ρ : Vars} {f : Fact} {K : Facts}
    (head : f.1.eval c ρ = f.2.eval c ρ) (tail : K.Holds c ρ) : Facts.Holds c ρ (f :: K) := by
  intro g mem
  cases List.mem_cons.1 mem with
  | inl same => exact same ▸ head
  | inr mem => exact tail g mem

/-- Equations that hold added to equations that hold. -/
theorem holds_append {c : Context} {ρ : Vars} {A B : Facts} (first : A.Holds c ρ)
    (second : B.Holds c ρ) : Facts.Holds c ρ (A ++ B) := by
  intro g mem
  cases List.mem_append.1 mem with
  | inl mem => exact first g mem
  | inr mem => exact second g mem

/-- The atom an equation gives for an expression has its value. -/
theorem find_eval {c : Context} {ρ : Vars} {K : Facts} (holds : K.Holds c ρ) (e : Expr) :
    (K.find e).eval c ρ = e.eval c ρ := by
  unfold find
  dsimp only
  split
  next f found =>
    have same := List.find?_some found
    rw [beq_iff_eq] at same
    rw [← holds f (List.mem_of_find?_eq_some found), same, Expr.key_eval]
  next => rfl

/-- Equations that read no variable bound again still hold. -/
theorem forget_holds {c : Context} {ρ ρ' : Vars} {K : Facts} {vs : List Var}
    (holds : K.Holds c ρ) (same : ∀ u, u ∉ vs → ρ' u = ρ u) : (K.forget vs).Holds c ρ' := by
  intro f mem
  simp only [forget, List.mem_filter, Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true,
    List.contains_iff_mem, not_or] at mem
  have agree (e : Expr) (apart : ∀ v ∈ vs, v ∉ e.free) : e.eval c ρ' = e.eval c ρ :=
    Expr.eval_congr c e fun u hu => same u fun hv => apart u hv hu
  rw [agree f.1 fun v hv => (mem.2 v hv).1, agree f.2 fun v hv => (mem.2 v hv).2]
  exact holds f mem.1

/-- Equations still hold, but those reading it, where a variable is bound again. -/
theorem forget_set {c : Context} {ρ : Vars} {K : Facts} (holds : K.Holds c ρ) (v : Var)
    (w : U256) : (K.forget [v]).Holds c (ρ.set v w) :=
  forget_holds holds fun _ hu => set_other w (by simpa using hu)

/-- An expression is at most the least number the equations bound it by. -/
theorem bound_holds {c : Context} {ρ : Vars} {K : Facts} (holds : K.Holds c ρ) (e : Expr) :
    (e.eval c ρ).toNat ≤ K.bound e := by
  induction K with
  | nil => exact le_greatest _
  | cons f K ih =>
    simp only [bound, List.foldr_cons] at ih ⊢
    exact Nat.le_min.2 ⟨Fact.bound_holds e (holds f (.head _)), ih fun g h => holds g (.tail _ h)⟩

/-- An expression is at most the number its form and the equations bound it by. -/
theorem most_eval {c : Context} {ρ : Vars} {K : Facts} (holds : K.Holds c ρ) (e : Expr) :
    (e.eval c ρ).toNat ≤ K.most e := by
  fun_induction most K e with
  | case1 => exact Nat.le_refl _
  | case2 | case3 => exact bound_holds holds _
  | case4 x => exact Nat.le_min.2 ⟨bound_holds holds _, Env.most_eval c x⟩
  | case5 op =>
    refine Nat.le_min.2 ⟨bound_holds holds _, ?_⟩
    cases op
    · exact ofBool_toNat _
    · exact le_greatest _
  | case6 s x ih =>
    refine Nat.le_min.2 ⟨bound_holds holds _, ?_⟩
    show (x.eval c ρ >>> s.toNat).toNat ≤ _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_div_right ih
  | case7 op _ _ _ ihx ihy => exact Nat.le_min.2 ⟨bound_holds holds _, Op2.most_eval op ihx ihy⟩
  | case8 op _ _ n ih =>
    refine Nat.le_min.2 ⟨bound_holds holds _, ?_⟩
    cases op <;> simp only [Expr.eval, Op3.eval] <;> split
    all_goals first
      | exact Nat.zero_le _
      | (rename_i nonzero
         have positive : 0 < (n.eval c ρ).toNat :=
           Nat.pos_of_ne_zero fun zero => nonzero (BitVec.eq_of_toNat_eq zero)
         rw [BitVec.toNat_ofNat]
         exact Nat.le_trans (Nat.mod_le _ _)
           (Nat.le_sub_one_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ positive) ih)))

/-- An expression decided by bounds has its value. -/
theorem ranged_eval {c : Context} {ρ : Vars} {K : Facts} (holds : K.Holds c ρ) (e : Expr) :
    (K.ranged e).eval c ρ = e.eval c ρ := by
  have below {x : Expr} {k : U256} (most : K.most x < k.toNat) : x.eval c ρ < k :=
    BitVec.lt_def.2 (Nat.lt_of_le_of_lt (most_eval holds x) most)
  have above {x : Expr} {k : U256} (most : K.most x ≤ k.toNat) : ¬k < x.eval c ρ :=
    BitVec.not_lt.2 (BitVec.le_def.2 (Nat.le_trans (most_eval holds x) most))
  have mask {x : Expr} {m : U256}
      (fits : keeps (K.most x) m.toNat = true) :
      x.eval c ρ &&& m = x.eval c ρ := by
    simp only [keeps, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at fits
    have low := Nat.lt_of_le_of_lt (most_eval holds x) Nat.lt_log2_self
    have intact := (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_eq_of_lt low)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, ← intact, Nat.and_assoc, fits.2]
  unfold ranged
  split <;> (try split) <;> (try rfl)
  all_goals first
    | (rename_i most
       exact (ofBool_decide_pos (below most)).symm)
    | (rename_i most
       exact (ofBool_decide_neg (above most)).symm)
    | skip
  · rename_i fits
    apply BitVec.eq_of_toNat_eq
    simp only [Expr.eval, Op2.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    refine (Nat.div_eq_of_lt ?_).symm
    simp only [Bool.or_eq_true, decide_eq_true_eq] at fits
    rcases fits with wide | fits
    · exact Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) wide)
    · exact Nat.lt_of_le_of_lt (most_eval holds _) fits
  · exact (mask ‹_›).symm
  · simp only [Expr.eval, Op2.eval, BitVec.and_comm _ (Expr.eval c ρ _)]
    exact (mask ‹_›).symm

/-- The equations after a binding hold where it bound its variable. -/
theorem set_holds {c : Context} {ρ : Vars} {K : Facts} (holds : K.Holds c ρ) (v : Var)
    (e : Expr) : (K.set v e).Holds c (ρ.set v (e.eval c ρ)) := by
  have rest := forget_set holds v (e.eval c ρ)
  have bound : (Expr.var v).eval c (ρ.set v (e.eval c ρ)) = e.eval c ρ := by
    simp [Expr.eval, Vars.set]
  have key (reads : (e.key.free.contains v) = false) :
      e.key.eval c (ρ.set v (e.eval c ρ)) = e.eval c ρ := by
    have unread : v ∉ e.key.free := by simpa [List.contains_iff_mem] using reads
    rw [Expr.eval_set_unread c _ unread, Expr.key_eval]
  unfold set
  simp only
  split
  · split
    · exact rest
    · exact holds_cons (by rw [key (Bool.eq_false_iff.2 ‹_›), bound]) rest
  · have most : Facts.Holds c (ρ.set v (e.eval c ρ))
        (if K.most e < greatest then
          (.bin .lt (.lit (BitVec.ofNat 256 (K.most e))) (.var v), .lit 0) :: K.forget [v]
        else K.forget [v]) := by
      split
      · rename_i below
        have small : K.most e < 2 ^ 256 := Nat.lt_of_lt_of_le below (Nat.sub_le _ _)
        have above : ¬BitVec.ofNat 256 (K.most e) < e.eval c ρ := by
          rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
          exact Nat.not_lt.2 (most_eval holds e)
        refine holds_cons ?_ rest
        simp only [Expr.eval, Op2.eval, Vars.set, ↓reduceIte, above, decide_false]
        rfl
      · exact rest
    split
    · exact most
    · exact holds_cons (by rw [key (Bool.eq_false_iff.2 ‹_›), bound]) most

end Facts

namespace Expr

/-- An expression read with what equations know has its value. -/
theorem known_eval {c : Context} {ρ : Vars} {K : Facts} (holds : K.Holds c ρ) (e : Expr) :
    (e.known K).eval c ρ = e.eval c ρ := by
  induction e with
  | lit => rfl
  | var | env => exact Facts.find_eval holds _
  | input op x ih => rw [known, Facts.find_eval holds]; simp only [eval, ih]
  | un op x ih => rw [known, Facts.find_eval holds, step1_eval, ih]; rfl
  | bin op x y ihx ihy =>
    rw [known, Facts.find_eval holds, Facts.ranged_eval holds, step2_eval, ihx, ihy]; rfl
  | tern op x y z ihx ihy ihz =>
    rw [known, Facts.find_eval holds, step3_eval, ihx, ihy, ihz]; rfl

/-- Expressions read with what equations know have their values. -/
theorem map_known_eval {c : Context} {ρ : Vars} {K : Facts} (holds : K.Holds c ρ)
    (es : List Expr) : (es.map (·.known K)).map (·.eval c ρ) = es.map (·.eval c ρ) := by
  simp [List.map_map, Function.comp_def, known_eval holds]

/-- The equation of two expressions of one value holds. -/
theorem equal_holds {c : Context} {ρ : Vars} {a b : Expr} (same : a.eval c ρ = b.eval c ρ) :
    (equal a b).Holds c ρ := by
  unfold equal
  split
  · exact Facts.holds_cons (by rw [key_eval, same]) fun _ h => nomatch h
  · split
    · exact Facts.holds_cons (by rw [key_eval, same]) fun _ h => nomatch h
    · exact fun _ h => nomatch h

/-- The equation a condition gives holds where it is not zero or zero. -/
theorem said_holds {c : Context} {ρ : Vars} (e : Expr) (holds : Bool)
    (truth : (e.eval c ρ != 0) = holds) :
    (e.said holds).1.eval c ρ = (e.said holds).2.eval c ρ := by
  cases holds with
  | true =>
    simp only [said]
    split
    · rename_i flag
      rw [key_eval]
      cases flag_eval c ρ flag with
      | inl zero => simp [zero] at truth
      | inr one => exact one
    · have nonzero : (e.eval c ρ == 0) = false := by simpa using truth
      simp only [eval, Op1.eval, nonzero]
      rfl
  | false =>
    simp only [said, key_eval, eval]
    simpa using truth

/-- What a condition tells holds where it is not zero or zero. -/
theorem told_holds {c : Context} {ρ : Vars} (e : Expr) (holds : Bool)
    (truth : (e.eval c ρ != 0) = holds) : (e.told holds).Holds c ρ := by
  have none : Facts.Holds c ρ [] := fun _ h => nomatch h
  fun_induction told e holds with
  | case1 x holds ih =>
    apply ih
    simp only [eval, Op1.eval, ofBool_bne] at truth
    simp only [bne, truth]
  | case2 x y ihx ihy =>
    have nonzero : x.eval c ρ &&& y.eval c ρ ≠ 0 := bne_iff_ne.1 truth
    refine Facts.holds_cons (said_holds _ true truth) (Facts.holds_append (ihx ?_) (ihy ?_)) <;>
      refine bne_iff_ne.2 fun zero => nonzero ?_ <;> simp [zero]
  | case3 x y ihx ihy =>
    have zero := BitVec.or_eq_zero_iff.1 (bne_eq_false_iff_eq.1 truth)
    exact Facts.holds_cons (said_holds _ false truth) (Facts.holds_append
      (ihx (bne_eq_false_iff_eq.2 zero.1)) (ihy (bne_eq_false_iff_eq.2 zero.2)))
  | case4 x y =>
    have less : x.eval c ρ < y.eval c ρ := by simpa [eval, Op2.eval, ofBool] using truth
    refine Facts.holds_cons (said_holds _ true truth) (Facts.holds_cons ?_
      (Facts.holds_cons ?_ none))
    · simp [eval, Op2.eval, ofBool, BitVec.lt_asymm less]
    · simp [key_eval, eval, Op2.eval, ofBool, BitVec.ne_of_lt less]
  | case5 x y =>
    have less : y.eval c ρ < x.eval c ρ := by simpa [eval, Op2.eval, ofBool] using truth
    refine Facts.holds_cons (said_holds _ true truth) (Facts.holds_cons ?_
      (Facts.holds_cons ?_ none))
    · simp [eval, Op2.eval, ofBool, BitVec.lt_asymm less]
    · simp [key_eval, eval, Op2.eval, ofBool, Ne.symm (BitVec.ne_of_lt less)]
  | case6 x y =>
    have same : x.eval c ρ = y.eval c ρ := by simpa [eval, Op2.eval, ofBool] using truth
    exact Facts.holds_cons (said_holds _ true truth) (equal_holds same)
  | case7 x y =>
    have zero : x.eval c ρ - y.eval c ρ = 0 := bne_eq_false_iff_eq.1 truth
    have same := BitVec.sub_add_cancel (x.eval c ρ) (y.eval c ρ)
    rw [zero] at same
    exact Facts.holds_cons (said_holds _ false truth) (equal_holds (by simpa using same.symm))
  | case8 x y =>
    have same := BitVec.xor_eq_zero_iff.1 (bne_eq_false_iff_eq.1 truth)
    exact Facts.holds_cons (said_holds _ false truth) (equal_holds same)
  | case9 e holds => exact Facts.holds_cons (said_holds e holds truth) none

end Expr

/-- A condition the equations decide is not zero as they decide. -/
theorem Facts.decides_eval {c : Context} {ρ : Vars} {K : Facts} (holds : K.Holds c ρ)
    {e : Expr} {b : Bool} (found : K.decides e = some b) : (e.eval c ρ != 0) = b := by
  unfold decides at found
  split at found
  next w known =>
    cases found
    have value := find_eval holds (Expr.step1 .iszero e)
    rw [known, Expr.step1_eval] at value
    simp only [Expr.eval, Op1.eval] at value
    rw [value]
    cases zero : (e.eval c ρ == 0) <;> simp_all [bne, ofBool]
  next => cases found

/-- Every equation supplied at a loop header holds in the actual
environment for an arbitrary iteration and arbitrary carried words. -/
theorem Facts.inLoop_holds {c : Context} {ρ : Vars} {K : Facts} (holds : K.Holds c ρ)
    (count : Expr) (index : Var) (state : List Var) (values : List U256) {i : U256}
    (below : i < count.eval c ρ) :
    (K.inLoop count index state).Holds c ((ρ.set index i).bind state values) := by
  have fixed : (K.forget (index :: state)).Holds c ((ρ.set index i).bind state values) :=
    Facts.forget_holds holds fun _ hu => by
      simp only [List.mem_cons, not_or] at hu
      exact (bind_other _ _ hu.2).trans (set_other _ hu.1)
  simp only [inLoop]
  split
  · exact fixed
  next safe =>
    refine Facts.holds_append (Expr.told_holds _ true ?_) fixed
    have same : (count.known K).eval c ((ρ.set index i).bind state values) = count.eval c ρ := by
      refine Eq.trans (Expr.eval_congr c _ ?_) (Expr.known_eval holds count)
      intro v hv
      have free : v ∉ index :: state := fun h => safe (.inr ⟨v, hv, h⟩)
      simp only [List.mem_cons, not_or] at free
      exact (bind_other _ _ free.2).trans (set_other _ free.1)
    have fresh : index ∉ state := fun h => safe (.inl h)
    simp only [Expr.eval, Op2.eval, same, bind_other state values fresh, ofBool_bne]
    simpa [Vars.set] using below

/-- Two loops agree if their turns agree below the actual bound.
The induction keeps the index below 2^256 up to the last turn. -/
theorem turns_bounded {turn₁ turn₂ : U256 → List U256 → Target → Machine → Outcome}
    (bound : U256) (after : Target)
    (same : ∀ i, i < bound → ∀ values next m, turn₁ i values next m = turn₂ i values next m)
    (n start : Nat) (within : start + n ≤ bound.toNat) :
    turns turn₁ after n start = turns turn₂ after n start := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have lt : start < bound.toNat := by omega
    have idx : BitVec.ofNat 256 start < bound := by
      rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans lt bound.isLt)]
      exact lt
    funext values m
    rw [turns, turns, ih (start + 1) (by omega), same _ idx]

namespace Code

/-- Code numbered under equations that hold where it starts does what the
code did. -/
theorem run_numberUnder (c : Context) (code : Code) (K : Facts) (s : Scope) (m : Machine)
    (holds : K.Holds c s.vars) : (code.numberUnder K).run c s m = code.run c s m := by
  induction code generalizing K s m with
  | let_ v e rest ih =>
    simp only [numberUnder, run]
    rw [ih _ _ m (Facts.set_holds holds v _), Expr.known_eval holds]
  | sload v region key rest ih =>
    simp only [numberUnder, run, Expr.known_eval holds]
    exact ih _ _ m (Facts.forget_set holds v _)
  | alloc v offset rest ih | extcodesize v offset rest ih | balance v offset rest ih =>
    simp only [numberUnder, run, Expr.known_eval holds]
    exact ih _ _ _ (Facts.forget_set holds v _)
  | returndatasize v rest ih =>
    simp only [numberUnder, run]
    exact ih _ _ _ (Facts.forget_set holds v _)
  | mload v offset rest ih | keccak v offset _ rest ih =>
    simp only [numberUnder, run, Expr.known_eval holds]
    exact Outcome.touched_congr (ih _ _ _ (Facts.forget_set holds v _))
  | create v value offset size salt rest ih =>
    cases salt <;> simp only [numberUnder, run, Option.map, Expr.known_eval holds] <;>
      split
    all_goals first | rfl | exact Outcome.touched_congr (ih _ _ _ (Facts.forget_set holds v _))
  | call ok kind target value offset size out outSize rest ih =>
    simp only [numberUnder, run, Expr.known_eval holds]
    refine Outcome.touched_congr ?_
    split
    · rfl
    · exact ih _ _ _ (Facts.forget_set holds ok _)
  | returndatacopy target source size rest ih =>
    simp only [numberUnder, run, Expr.known_eval holds]
    split
    · rfl
    · exact Outcome.touched_congr (ih _ _ _ holds)
  | branch condition nonzero zero ihn ihz =>
    simp only [numberUnder]
    split
    next found =>
      have taken := Facts.decides_eval holds found
      rw [Expr.known_eval holds, bne_iff_ne] at taken
      simp only [run, ne_eq, taken, not_false_eq_true, ite_true]
      exact ihn _ _ m holds
    next found =>
      have taken := Facts.decides_eval holds found
      rw [Expr.known_eval holds, bne_eq_false_iff_eq] at taken
      simp only [run, ne_eq, taken, not_true_eq_false, ite_false]
      exact ihz _ _ m holds
    next =>
      simp only [run, Expr.known_eval holds]
      split
      next nonzero =>
        refine ihn _ _ m (Facts.holds_append (Expr.told_holds _ true ?_) holds)
        rw [Expr.known_eval holds]
        exact bne_iff_ne.2 nonzero
      next zero =>
        refine ihz _ _ m (Facts.holds_append (Expr.told_holds _ false ?_) holds)
        rw [Expr.known_eval holds]
        exact bne_eq_false_iff_eq.2 (Classical.not_not.1 zero)
  | join j params body scope ihb ihs =>
    have hb : ∀ args m,
        (body.numberUnder (K.forget params)).run c { s with vars := s.vars.bind params args } m =
          body.run c { s with vars := s.vars.bind params args } m :=
      fun args m => ihb _ _ m (Facts.forget_holds holds fun _ hu => bind_other _ _ hu)
    simp only [numberUnder, run, hb]
    exact ihs _ _ m holds
  | loop count index state init body after ihb iha =>
    have hb : ∀ i, i < count.eval c s.vars → ∀ values next m,
        (body.numberUnder (K.inLoop count index state)).run c
            { s with vars := (s.vars.set index i).bind state values, next } m =
          body.run c { s with vars := (s.vars.set index i).bind state values, next } m :=
      fun _ below values _ m => ihb _ _ m (Facts.inLoop_holds holds _ _ _ values below)
    have ha : ∀ values m,
        (after.numberUnder (K.forget state)).run c { s with vars := s.vars.bind state values } m =
          after.run c { s with vars := s.vars.bind state values } m :=
      fun values m => iha _ _ m (Facts.forget_holds holds fun _ hu => bind_other _ _ hu)
    simp only [numberUnder, run, ha, Expr.known_eval holds, Expr.map_known_eval holds]
    rw [turns_bounded (count.eval c s.vars) _ hb _ 0 (by simp)]
  | proc p params body scope ihb ihs =>
    -- The body knows nothing, which holds of any variables.
    have hb : ∀ s m, (body.numberUnder []).run c s m = body.run c s m :=
      fun s m => ihb [] s m fun _ h => nomatch h
    simp only [numberUnder, run, hb]
    exact ihs _ _ m holds
  | invoke p args results rest ih =>
    have hr : ∀ values m,
        (rest.numberUnder (K.forget results)).run c
            { s with vars := s.vars.bind results values } m =
          rest.run c { s with vars := s.vars.bind results values } m :=
      fun values m => ih _ _ m (Facts.forget_holds holds fun _ hu => bind_other _ _ hu)
    simp only [numberUnder, run, hr, Expr.map_known_eval holds]
  | jump j args => simp only [numberUnder, run, Expr.map_known_eval holds]
  | continue_ state => simp only [numberUnder, run, Expr.map_known_eval holds]
  | yield results => simp only [numberUnder, run, Expr.map_known_eval holds]
  | log topics offset size rest ih =>
    simp only [numberUnder, run, Expr.known_eval holds, Expr.map_known_eval holds]
    exact Outcome.touched_congr (ih _ _ _ holds)
  | stop | panic | bubble | deploy => rfl
  | ret offset size | revert offset size | limit _ offset size =>
    simp only [numberUnder, run, Expr.known_eval holds]
  | sstore _ _ _ rest ih =>
    simp only [numberUnder, run, Expr.known_eval holds]
    exact ih _ _ _ holds
  | mstore _ _ rest ih | mstore8 _ _ rest ih | mcopy _ _ _ rest ih | calldatacopy _ _ _ rest ih
  | codecopy _ _ _ rest ih =>
    simp only [numberUnder, run, Expr.known_eval holds]
    exact Outcome.touched_congr (ih _ _ _ holds)

/-- Numbered code does what the code did. -/
theorem run_number (c : Context) (code : Code) (s : Scope) (m : Machine) :
    code.number.run c s m = code.run c s m :=
  run_numberUnder c code [] s m fun _ h => nomatch h

end Code
end Omegyu.Ir
