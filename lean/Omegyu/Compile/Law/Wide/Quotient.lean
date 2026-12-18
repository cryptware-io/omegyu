import Omegyu.Compile.Law.Wide.Word
import Omegyu.Compile.Law.Wide.Add

/-!
# Quotient of a wide integer by a word

The law of `byOne`: it panics with 0x12 for a zero divisor and with 0x11
when the quotient does not fit a word, and otherwise continues with the
quotient.
-/

namespace Omegyu.Compile.Wide

/-- A list of at least two parts ends with two. -/
theorem split_two {α : Type} (l : List α) (h : 2 ≤ l.length) : ∃ hs a b, l = hs ++ [a, b] := by
  obtain ⟨hs, rest, rfl, len⟩ : ∃ hs rest, l = hs ++ rest ∧ rest.length = 2 :=
    ⟨l.take (l.length - 2), l.drop (l.length - 2), (List.take_append_drop _ _).symm,
      by rw [List.length_drop]; omega⟩
  match rest, len with
  | [a, b], _ => exact ⟨hs, a, b, rfl⟩

theorem value_two (hs : List U256) (a b : U256) :
    value (hs ++ [a, b]) = (value hs * 2 ^ 256 + a.toNat) * 2 ^ 256 + b.toNat := by
  rw [show hs ++ [a, b] = hs ++ [a] ++ [b] by simp, value_snoc, value_snoc]

/-- The quotient of a number by a nonzero word fits a word exactly when the
limbs above the two lowest are zero and the higher of these is below the
word. -/
theorem fits_iff {H h l Y : Nat} (hl : l < 2 ^ 256) (pos : 0 < Y) (hY : Y < 2 ^ 256) :
    ((H * 2 ^ 256 + h) * 2 ^ 256 + l) / Y < 2 ^ 256 ↔ H = 0 ∧ h < Y := by
  rw [Nat.div_lt_iff_lt_mul pos]
  generalize 2 ^ 256 = B at *
  constructor
  · intro lt
    have upper : (H * B + h) * B < Y * B := by
      rw [Nat.mul_comm Y B]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) lt
    have upper' := Nat.lt_of_mul_lt_mul_right upper
    rcases Nat.eq_zero_or_pos H with hz | hp
    · subst hz
      rw [Nat.zero_mul, Nat.zero_add] at upper'
      exact ⟨rfl, upper'⟩
    · exfalso
      have : B ≤ H * B := Nat.le_mul_of_pos_left _ hp
      omega
  · intro ⟨hz, lt⟩
    subst hz
    have := Nat.mul_le_mul_right B (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    rw [Nat.zero_mul, Nat.zero_add, Nat.mul_comm B Y]
    omega

/-- The test that the quotient fits: no higher limb, and the high limb below
the divisor. -/
theorem fits_eval (a b d : U256) :
    Ir.Op2.eval .and (Ir.Op1.eval .iszero a) (Ir.Op2.eval .lt b d) ≠ 0 ↔
      a = 0 ∧ b.toNat < d.toNat := by
  rw [lt_eval]
  show Ir.ofBool (a == 0) &&& _ ≠ 0 ↔ _
  rw [ofBool_and, Ne, ofBool_eq_zero]
  simp

/-- A continuation given one expression as a continuation given a list. -/
theorem Continues.single {use : Use} {g g' : Lowering} {code : Ir.Code} {c : Ir.Context}
    {s : Ir.Scope} {m : Ir.Machine} {P : List U256 → Prop}
    (h : Continues (fun q => use [q]) (fun q => [q]) g g' code c s m P) :
    Continues use id g g' code c s m P := by
  obtain ⟨a, g₁, k, g₂, ρ, grows₁, built, grows₂, reads, agree, holds, runs⟩ := h
  exact ⟨[a], g₁, k, g₂, ρ, grows₁, built, grows₂, reads, agree, holds, runs⟩

/-- Straight-line code that ends in one jump jumps once. -/
theorem code_jumps {α : Type} {mb : Build α} {f : α → Ir.Expr} {j : Ir.Join} {g g' : Lowering}
    {code : Ir.Code} (h : (Build.code mb fun a => pure (.jump j [f a])).run g = .ok (code, g')) :
    jumpsTo j code = 1 := by
  unfold Build.code at h
  obtain ⟨⟨a, bs⟩, g₁, -, h⟩ := bind_ok h
  obtain ⟨k, g₂, hk, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok hk
  obtain ⟨rfl, rfl⟩ := pure_ok h
  rw [jumpsTo_lets]
  simp [jumpsTo]

theorem means_empty {c : Ir.Context} {ρ : Ir.Vars} {g : Lowering} {e : Ir.Expr}
    (h : Reads g.nextVar e) : Means c ρ #[] g e (e.eval c ρ) := ⟨h, rfl⟩

/-- The path of `byOne` past its checks: two words, the high one below the
divisor, divided by it. -/
theorem byOne_divided {h l d : Ir.Expr} {j : Ir.Join} {g g' : Lowering}
    {scope : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine} {dw : U256}
    (built : (do
        let full ← (do
            let base ← wrapped d
            step (← exact d) h l (← remainder base d h l)).code fun q => pure (.jump j [q])
        return .branch h full (← pure (.jump j [.bin .div l d])) : LowerM Ir.Code).run g =
      .ok (scope, g'))
    (rh : Reads g.nextVar h) (rl : Reads g.nextVar l) (rd : Reads g.nextVar d)
    (hd : d.eval c s.vars = dw) (nz : dw ≠ 0)
    (lt : (h.eval c s.vars).toNat < dw.toNat) :
    2 ≤ jumpsTo j scope ∧
      Continues (fun ws => pure (.jump j ws)) id g g' scope c s m (fun ws =>
        ws = [BitVec.ofNat 256 (((h.eval c s.vars).toNat * 2 ^ 256 + (l.eval c s.vars).toNat) /
          dw.toNat)] ∧ ws.length = 1) := by
  obtain ⟨full, g₁, hfull, built⟩ := bind_ok built
  obtain ⟨other, g₂, hother, built⟩ := bind_ok built
  obtain ⟨rfl, rfl⟩ := pure_ok hother
  obtain ⟨rfl, rfl⟩ := pure_ok built
  have cf : Continues (fun ws => pure (.jump j ws)) id g g' full c s m (fun ws =>
      ws = [BitVec.ofNat 256 (((h.eval c s.vars).toNat * 2 ^ 256 + (l.eval c s.vars).toNat) /
        dw.toNat)] ∧ ws.length = 1) := by
    refine Continues.single (code_continues hfull ?_)
    intro q bs g₃ ran
    obtain ⟨base, bs₁, g₄, h₁, ran⟩ := Ran.bind ran
    obtain ⟨grew₁, mb⟩ := wrapped_means h₁ (hd ▸ means_empty rd) nz
    obtain ⟨e, bs₂, g₅, h₂, ran⟩ := Ran.bind ran
    obtain ⟨grew₂, tw, fl, inv, mt, mf, mi, sh⟩ :=
      exact_means h₂ ((hd ▸ means_empty rd).grow grew₁) nz
    obtain ⟨r, bs₃, g₆, h₃, ran⟩ := Ran.bind ran
    have g₁₂ := grew₁.trans grew₂
    obtain ⟨grew₃, mr⟩ := remainder_means h₃ (mb.grow grew₂) ((hd ▸ means_empty rd).grow g₁₂)
      ((means_empty rh).grow g₁₂) ((means_empty rl).grow g₁₂) nz
    obtain ⟨grew₄, mq⟩ := step_means ran (mt.grow grew₃) (mf.grow grew₃) (mi.grow grew₃) sh
      (((means_empty rh).grow g₁₂).grow grew₃) (((means_empty rl).grow g₁₂).grow grew₃) mr lt
    exact ⟨g₁₂.trans (grew₃.trans grew₄), _, MeansAll.cons.2 ⟨mq, MeansAll.nil c _ _ _⟩, rfl, rfl⟩
  have grows₁ := cf.grows
  refine ⟨by rw [jumpsTo, code_jumps hfull]; simp [jumpsTo], ?_⟩
  refine Continues.branch (Grows.refl g) grows₁ (Grows.refl g') (fun _ => cf) (fun hz => ?_)
  · refine Continues.here (a := [.bin .div l d]) rfl ?_ ⟨?_, rfl⟩
    · intro e he
      simp only [id, List.mem_singleton] at he
      subst he
      exact Reads.bin.2 ⟨rl.mono grows₁.1, rd.mono grows₁.1⟩
    · simp only [id, List.map_cons, List.map_nil, Ir.Expr.eval, hd, div_eval nz, udiv_eq, hz,
        toNat_zero, Nat.zero_mul, Nat.zero_add]

/-- `byOne`: a zero divisor panics with 0x12, a quotient that does not fit
a word with 0x11, and otherwise the code continues with the quotient. -/
theorem byOne_lands {xs : List Ir.Expr} {d : Ir.Expr} {use : Use} {g g' : Lowering}
    {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine} {X : Nat} {dw : U256}
    (built : (byOne xs d use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (rd : Reads g.nextVar d) (mono : Monotone g use)
    (two : 2 ≤ xs.length) (hX : value (xs.map (·.eval c s.vars)) = X)
    (hd : d.eval c s.vars = dw) :
    (dw = 0 → code.run c s m = .reverted (Ir.panicData 0x12)) ∧
      (dw ≠ 0 → 2 ^ 256 ≤ X / dw.toNat → code.run c s m = .reverted (Ir.panicData 0x11)) ∧
      (dw ≠ 0 → X / dw.toNat < 2 ^ 256 →
        Continues use id g g' code c s m (· = [BitVec.ofNat 256 (X / dw.toNat)])) := by
  unfold byOne at built
  obtain ⟨xs', g₁, k₁, g₂, ρ₁, grows₁, built₁, grows₂, reads₁, agree₁, holds₁, runs₁⟩ :=
    namedAll_continues xs built rx c s m
  obtain ⟨d', g₃, k₂, g₄, ρ₂, grows₃, built₂, grows₄, readsd, agree₂, holdsd, runs₂⟩ :=
    named_continues built₁ (rd.mono grows₁.1) c { s with vars := ρ₁ } m
  simp only [id] at holds₁ reads₁
  simp only [List.mem_singleton, forall_eq, List.map_cons, List.map_nil, List.cons.injEq,
    and_true] at readsd holdsd
  have dv : d'.eval c ρ₂ = dw := holdsd.trans ((rd.eval c agree₁).trans hd)
  have xv : xs'.map (·.eval c ρ₂) = xs.map (·.eval c s.vars) := by
    rw [← holds₁]
    exact List.map_congr_left fun e he => (reads₁ e he).eval c agree₂
  have len : 2 ≤ xs'.length := by
    have := congrArg List.length xv
    rw [List.length_map, List.length_map] at this
    omega
  obtain ⟨hs, h, l, rfl⟩ := split_two xs' len
  have e₁ : (hs ++ [h, l]).take ((hs ++ [h, l]).length - 2) = hs := by simp
  have e₂ : (hs ++ [h, l]).getD ((hs ++ [h, l]).length - 2) (lit 0) = h := by simp
  have e₃ : (hs ++ [h, l]).getLastD (lit 0) = l := by simp
  simp only [e₁, e₂, e₃] at built₂
  obtain ⟨divided, g₅, hm, built₂⟩ := bind_ok built₂
  obtain ⟨rfl, rfl⟩ := pure_ok built₂
  have runs : code.run c s m = Ir.Code.run c _ { s with vars := ρ₂ } m := runs₁.trans runs₂
  have mx := List.map_append (f := (·.eval c ρ₂)) (l₁ := hs) (l₂ := [h, l])
  rw [xv, List.map_cons, List.map_cons, List.map_nil] at mx
  rw [mx, value_two] at hX
  have fits := fits_eval ((anyOf hs).eval c ρ₂) (h.eval c ρ₂) dw
  have nohigh : (anyOf hs).eval c ρ₂ = 0 ↔ value (hs.map (·.eval c ρ₂)) = 0 := by
    rw [anyOf_eval, value_eq_zero, List.forall_mem_map]
  rw [run_branch, run_branch, run_panic, run_panic] at runs
  simp only [Ir.Expr.eval, dv] at runs
  refine ⟨fun z => by rw [runs, z]; rfl, fun nz big => ?_, fun nz small => ?_⟩
  all_goals have pos : 0 < dw.toNat := Nat.pos_of_ne_zero fun z => nz ((zero_iff dw).2 z)
  all_goals have key := fits.trans ((and_congr_left' nohigh).trans
    (hX ▸ fits_iff (l.eval c ρ₂).isLt pos dw.isLt).symm)
  · rw [runs, ite_eq_left_of_eq_true _ _ (eq_true nz),
      ite_eq_right_of_eq_false _ _ (eq_false fun hF => Nat.not_lt.2 big (key.1 hF))]
  · have ⟨zero, lt⟩ := fits.1 (key.2 small)
    rw [nohigh.1 zero, Nat.zero_mul, Nat.zero_add] at hX
    subst hX
    have divided := merge_continues (c := c) (s := { s with vars := ρ₂ }) (m := m)
      (P := fun ws => ws = [BitVec.ofNat 256 (((h.eval c ρ₂).toNat * 2 ^ 256 +
        (l.eval c ρ₂).toNat) / dw.toNat)]) hm (mono.after (grows₁.trans grows₃))
        fun j g₆ g₇ scope J grows₆ hp =>
      byOne_divided (s := { s with vars := ρ₂, joins := J }) (m := m) hp
        (((reads₁ h (by simp)).mono grows₃.1).mono grows₆.1)
        (((reads₁ l (by simp)).mono grows₃.1).mono grows₆.1) (readsd.mono grows₆.1) dv nz lt
    refine Continues.under (grows₁.trans grows₃) (grows₄.trans grows₂)
      (fun v hv => (agree₂ v (Nat.lt_of_lt_of_le hv grows₁.1)).trans (agree₁ v hv)) ?_ divided
    rw [runs, ite_eq_left_of_eq_true _ _ (eq_true nz),
      ite_eq_left_of_eq_true _ _ (eq_true (key.2 small))]

section
variable {k : Nat} (x : (Ty.wide k).denote) (y : Ty.u256.denote) {xs ys : List Ir.Expr}
  {use : Use} {g g' : Lowering} {code : Ir.Code} (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)

/-- The quotient of a wide integer by a word, which panics for a zero divisor
and when the quotient does not fit a word. -/
theorem quotient_lands {res : Except Failure Ty.u256.denote}
    (hres : (WideOp.quotient (k := k)).eval x y = res)
    (built : (binOp (.quotient (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode .u256 y) (mono : Monotone g use) :
    Lands use id g g' code c s m res := by
  rcases ys with _ | ⟨e, _ | ⟨e', ys⟩⟩
  · cases hy
  · have he : e.eval c s.vars = y := (List.cons.inj hy).1.trans (BitVec.setWidth_eq y)
    obtain ⟨a, g₁, ha, built⟩ := bind_ok built
    obtain ⟨hae, hg⟩ := pure_ok (a := e) ha
    rw [hae, hg] at built
    obtain ⟨len, hv⟩ := (encode_wide x).1 hx
    have two : 2 ≤ xs.length := by
      rw [← List.length_map (f := (·.eval c s.vars)), len]
      omega
    obtain ⟨zero, big, fits⟩ := byOne_lands (m := m) built rx (ry e (.head _)) mono two hv he
    rw [WideOp.eval] at hres
    by_cases hz : y = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz)] at hres
      subst hres
      exact zero hz
    rw [ite_eq_right_of_eq_false _ _ (eq_false hz)] at hres
    by_cases hf : x.toNat / y.toNat < 2 ^ 256
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hf)] at hres
      refine Lands.of_ok hres ((fits hz hf).weaken fun ws h => ?_)
      rw [h]
      exact congrArg (· :: []) (BitVec.setWidth_eq _).symm
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hf)] at hres
      subst hres
      exact big hz (Nat.not_lt.1 hf)
  · cases (List.cons.inj hy).2

end

end Omegyu.Compile.Wide
