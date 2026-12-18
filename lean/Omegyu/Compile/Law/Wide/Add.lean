import Omegyu.Compile.Law.Wide.Sum

/-!
# Sums, differences, comparisons and bits of wide integers

The laws of `binOp` for the operations whose code is straight: a sum or a
difference is the carry chain followed by `ending`, which panics on the
carry out when checked; a comparison names the limbs and compares them; a
bitwise operation is one on each pair of limbs.
-/

namespace Omegyu.Compile.Wide

/-! ## Ending and landing -/

theorem toNat_ofNat_zero : (BitVec.ofNat 256 0).toNat = 0 := rfl

/-- `Ends` carries over to an equal ending and a weaker predicate. -/
theorem Ends.transport {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {out out' : Option Nat} {P Q : List U256 → Prop}
    (h : Ends use leaves g g' code c s m out P) (same : out = out') (imp : ∀ ws, P ws → Q ws) :
    Ends use leaves g g' code c s m out' Q := by
  subst same
  cases out with
  | some p => exact h
  | none => exact Continues.weaken h imp

/-- Code lands on a checked result when it panics on a flag that is not zero
exactly where the check fails, and continues with the result otherwise.

The result is a variable with an equation: a closed check on
`2 ^ (256 * (k + 2))` in a goal sends `whnf` into unary recursion. -/
theorem Lands.of_check {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {τ : Ty} {r : τ.denote} {holds : Prop} [Decidable holds] {p : Nat} {o : U256}
    {res : Except Failure τ.denote}
    (hres : (if holds then (pure r : Except Failure τ.denote) else throw (.panic p)) = res)
    (flag : o ≠ 0 ↔ ¬holds)
    (h : Ends use leaves g g' code c s m (if true = true ∧ o ≠ 0 then some p else none)
      (· = τ.encode r)) :
    Lands use leaves g g' code c s m res := by
  subst hres
  by_cases hh : holds
  · rw [ite_eq_right fun h => flag.1 h.2 hh] at h
    rw [ite_eq_left hh]
    exact h
  · rw [ite_eq_left ⟨rfl, flag.2 hh⟩] at h
    rw [ite_eq_right hh]
    exact h

/-- An unchecked ending continues. -/
theorem Ends.unchecked {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {o : U256} {p : Nat} {P : List U256 → Prop}
    (h : Ends use leaves g g' code c s m (if false = true ∧ o ≠ 0 then some p else none) P) :
    Continues use leaves g g' code c s m P := by
  rw [ite_eq_right fun h => Bool.false_ne_true h.1] at h
  exact h

/-- `ending` gives the limbs, the most significant first, unless it checks
an overflow that is not zero. -/
theorem ending_ends {checked : Bool} {limbs : List Ir.Expr} {overflow : Ir.Expr} {use : Use}
    {g g' : Lowering} {code : Ir.Code}
    (h : (ending checked limbs overflow use).run g = .ok (code, g'))
    (reads : ∀ e ∈ limbs, Reads g.nextVar e) (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) :
    Ends use id g g' code c s m
      (if checked = true ∧ overflow.eval c s.vars ≠ 0 then some 0x11 else none)
      (· = (limbs.map (·.eval c s.vars)).reverse) := by
  have readsR : ∀ e ∈ id limbs.reverse, Reads g.nextVar e := fun e he =>
    reads e (List.mem_reverse.1 he)
  unfold ending at h
  split at h
  · next ch =>
    obtain ⟨k, g₁, hk, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    by_cases zero : overflow.eval c s.vars = 0
    · rw [ite_eq_right (fun h => h.2 zero)]
      refine ⟨limbs.reverse, g, k, g', s.vars, Grows.refl g, hk, Grows.refl g', readsR,
        fun _ _ => rfl, by simp [List.map_reverse], ?_⟩
      rw [run_branch, ite_eq_right (fun h => h zero)]
    · rw [ite_eq_left ⟨ch, zero⟩]
      show Ir.Code.run c (.branch overflow (.panic 0x11) k) s m = _
      rw [run_branch, ite_eq_left zero, run_panic]
  · next ch =>
    rw [ite_eq_right (fun h => ch h.1)]
    exact Continues.here (P := (· = (limbs.map (·.eval c s.vars)).reverse)) h readsR
      (by simp [List.map_reverse])

/-- Straight-line code followed by `ending` on the limbs and the carry it
computed. -/
theorem code_ending {mb : Build (List Ir.Expr × Ir.Expr)}
    {rest : List Ir.Expr × Ir.Expr → LowerM Ir.Code} {checked : Bool} {use : Use}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {R : List U256 → U256 → Prop} (h : (Build.code mb rest).run g = .ok (code, g'))
    (isEnding : ∀ a b, rest (a, b) = ending checked a b use)
    (spec : ∀ a b bs g₁, Ran mb #[] g (a, b) bs g₁ → Grew #[] g bs g₁ ∧
      ∃ r o, MeansAll c s.vars bs g₁ a r ∧ Means c s.vars bs g₁ b o ∧ R r o) :
    ∃ r o, R r o ∧ Ends use id g g' code c s m
      (if checked = true ∧ o ≠ 0 then some 0x11 else none) (· = r.reverse) := by
  unfold Build.code at h
  obtain ⟨⟨⟨a, b⟩, bs⟩, g₁, hm, h⟩ := bind_ok h
  obtain ⟨k, g₂, hk, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  obtain ⟨grew, r, o, mr, mo, holds⟩ := spec a b bs g₁ hm
  refine ⟨r, o, holds, ?_⟩
  rw [isEnding] at hk
  have inner := ending_ends hk mr.1 c { s with vars := after c s.vars bs } m
  have agree : ∀ v, v < g.nextVar → after c s.vars bs v = s.vars v :=
    fun v hv => (grew.after c s.vars v hv).trans rfl
  have runs : (bs.foldr (fun (v, e) rest => Ir.Code.let_ v e rest) k).run c s m =
      k.run c { s with vars := after c s.vars bs } m := run_lets c bs k s m
  simp only [mo.2, mr.2] at inner
  cases hout : (if checked = true ∧ o ≠ 0 then some 0x11 else none) with
  | some p =>
    rw [hout] at inner
    exact runs.trans inner
  | none =>
    rw [hout] at inner
    obtain ⟨a', g₃, k', g₄, ρ', grows₃, built', grows₄, reads', agree', holds', runs'⟩ := inner
    exact ⟨a', g₃, k', g₄, ρ', grew.grows.trans grows₃, built', grows₄, reads',
      fun v hv => (agree' v (Nat.lt_of_lt_of_le hv grew.1)).trans (agree v hv), holds',
      runs.trans runs'⟩

/-! ## Operands -/

/-- Leaves of a wide integer read where it is in the code under
construction. -/
theorem wide_means {k : Nat} {x : (Ty.wide k).denote} {xs : List Ir.Expr} {c : Ir.Context}
    {ρ : Ir.Vars} {g : Lowering} (reads : ∀ e ∈ xs, Reads g.nextVar e)
    (hx : xs.map (·.eval c ρ) = Ty.encode (.wide k) x) :
    MeansAll c ρ #[] g xs.reverse (xs.map (·.eval c ρ)).reverse ∧
      xs.reverse.length = k + 2 ∧ low (xs.map (·.eval c ρ)).reverse = x.toNat := by
  have := (encode_wide x).1 hx
  refine ⟨⟨fun e he => reads e (List.mem_reverse.1 he), by simp [List.map_reverse, after]⟩,
    ?_, ?_⟩
  · rw [List.length_reverse, ← this.1, List.length_map]
  · rw [low_reverse, this.2]

/-- Limbs that make a number modulo the width are the words of the wide
integer of that number. -/
theorem encode_of_low {k : Nat} {r : List U256} {v : (Ty.wide k).denote}
    (len : r.length = k + 2) (val : low r = v.toNat) : r.reverse = Ty.encode (.wide k) v := by
  rw [encode_wide, List.length_reverse, value_reverse]
  exact ⟨len, val⟩

/-- A carry of 0 or 1 out of limbs is 1 exactly when the sum reached the
width. -/
private theorem carry_iff {P r o n : Nat} (lt : r < P) (o1 : o ≤ 1) (eq : r + P * o = n) :
    (o ≠ 0 ↔ P ≤ n) ∧ r = n % P := by
  rcases Nat.lt_or_ge o 1 with h0 | h1
  · have : o = 0 := by omega
    subst this
    rw [Nat.mul_zero, Nat.add_zero] at eq
    subst eq
    exact ⟨by omega, (Nat.mod_eq_of_lt lt).symm⟩
  · have : o = 1 := by omega
    subst this
    rw [Nat.mul_one] at eq
    refine ⟨by omega, ?_⟩
    rw [← eq, Nat.add_mod_right, Nat.mod_eq_of_lt lt]

/-! ## Sums and differences -/

section
variable {k : Nat} (x y : (Ty.wide k).denote) {xs ys : List Ir.Expr} {use : Use}
  {g g' : Lowering} {code : Ir.Code} (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)

/-- The carry chain on wide integers: the limbs of the sum modulo the
width, after a panic where the carry out is checked and not zero; the carry
is not zero exactly when the sum reaches the width. -/
theorem sum_ends {checked : Bool}
    (h : (Build.code (sum (lit 0) xs.reverse ys.reverse)
      (fun (r, carry) => ending checked r carry use)).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    ∃ o : U256, (o ≠ 0 ↔ 2 ^ (256 * (k + 2)) ≤ x.toNat + y.toNat) ∧
      Ends use id g g' code c s m (if checked = true ∧ o ≠ 0 then some 0x11 else none)
        (· = Ty.encode (.wide k) (x + y)) := by
  obtain ⟨mx, lx, vx⟩ := wide_means rx hx
  obtain ⟨my, ly, vy⟩ := wide_means ry hy
  obtain ⟨r, o, ⟨rlen, ro, o1⟩, ends⟩ := code_ending (R := fun r o =>
      r.length = k + 2 ∧ low r + 2 ^ (256 * (k + 2)) * o.toNat = x.toNat + y.toNat ∧ o.toNat ≤ 1)
    h (fun _ _ => rfl) (by
      intro a b bs g₁ ran
      obtain ⟨grew, r, co, mr, mco, co1, rlen, sum'⟩ :=
        sum_means _ _ _ ran mx my (Means.lit 0) (by decide) (lx.trans ly.symm)
      refine ⟨grew, r, co, mr, mco, rlen.trans lx, ?_, co1⟩
      rw [lx, vx, vy, toNat_ofNat_zero] at sum'
      exact sum'.trans (Nat.add_zero _))
  have lt := low_lt r
  rw [rlen] at lt
  obtain ⟨over, val⟩ := carry_iff lt o1 ro
  refine ⟨o, by rw [ne_eq, zero_iff]; exact over, Ends.transport ends rfl ?_⟩
  intro ws hws
  rw [hws]
  exact encode_of_low rlen (by rw [val, BitVec.toNat_add])

/-- The borrow chain on wide integers: the limbs of the difference modulo
the width, after a panic where the borrow out is checked and not zero; the
borrow is not zero exactly when the subtrahend is the greater. -/
theorem difference_ends {checked : Bool}
    (h : (Build.code (difference (lit 0) xs.reverse ys.reverse)
      (fun (d, borrow) => ending checked d borrow use)).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    ∃ o : U256, (o ≠ 0 ↔ x.toNat < y.toNat) ∧
      Ends use id g g' code c s m (if checked = true ∧ o ≠ 0 then some 0x11 else none)
        (· = Ty.encode (.wide k) (x - y)) := by
  obtain ⟨mx, lx, vx⟩ := wide_means rx hx
  obtain ⟨my, ly, vy⟩ := wide_means ry hy
  obtain ⟨r, o, ⟨rlen, ro, o1⟩, ends⟩ := code_ending (R := fun r o =>
      r.length = k + 2 ∧ low r + y.toNat = x.toNat + 2 ^ (256 * (k + 2)) * o.toNat ∧ o.toNat ≤ 1)
    h (fun _ _ => rfl) (by
      intro a b bs g₁ ran
      obtain ⟨grew, r, bo, mr, mbo, bo1, rlen, diff⟩ :=
        difference_means _ _ _ ran mx my (Means.lit 0) (by decide) (lx.trans ly.symm)
      refine ⟨grew, r, bo, mr, mbo, rlen.trans lx, ?_, bo1⟩
      rw [lx, vx, vy, toNat_ofNat_zero] at diff
      exact (Nat.add_zero _).symm.trans diff)
  have lt := low_lt r
  rw [rlen] at lt
  have hy := y.isLt
  have hx := x.isLt
  have under : o ≠ 0 ↔ x.toNat < y.toNat := by
    rw [ne_eq, zero_iff]
    rcases Nat.lt_or_ge o.toNat 1 with h0 | h1
    · have : o.toNat = 0 := by omega
      rw [this, Nat.mul_zero] at ro
      omega
    · have : o.toNat = 1 := by omega
      rw [this, Nat.mul_one] at ro
      omega
  refine ⟨o, under, Ends.transport ends rfl ?_⟩
  intro ws hws
  rw [hws]
  refine encode_of_low rlen ?_
  rw [BitVec.toNat_sub]
  rcases Nat.lt_or_ge o.toNat 1 with h0 | h1
  · have : o.toNat = 0 := by omega
    rw [this, Nat.mul_zero] at ro
    rw [show 2 ^ (256 * (k + 2)) - y.toNat + x.toNat = low r + 2 ^ (256 * (k + 2)) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt lt]
  · have : o.toNat = 1 := by omega
    rw [this, Nat.mul_one] at ro
    rw [show 2 ^ (256 * (k + 2)) - y.toNat + x.toNat = low r by omega, Nat.mod_eq_of_lt lt]

/-! Each law of `binOp` takes the meaning's result `res` through an
equation: see `Lands.of_check`. -/

/-- Checked sum: the limbs of `x + y`, or panic 0x11 when it reaches
`2 ^ (256 * (k + 2))`. -/
theorem add_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.add (k := k)).eval x y = res)
    (built : (binOp (.add (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res := by
  obtain ⟨o, flag, ends⟩ := @sum_ends k x y xs ys use g g' code c s m true built rx ry hx hy
  rw [WideOp.eval] at hres
  exact Lands.of_check hres (flag.trans Nat.not_lt.symm) ends

/-- Sum modulo the width. -/
theorem wrapAdd_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.wrapAdd (k := k)).eval x y = res)
    (built : (binOp (.wrapAdd (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res := by
  obtain ⟨o, -, ends⟩ := @sum_ends k x y xs ys use g g' code c s m false built rx ry hx hy
  exact Lands.of_ok hres ends.unchecked

/-- Checked difference: the limbs of `x - y`, or panic 0x11 when `y > x`. -/
theorem sub_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.sub (k := k)).eval x y = res)
    (built : (binOp (.sub (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res := by
  obtain ⟨o, flag, ends⟩ :=
    @difference_ends k x y xs ys use g g' code c s m true built rx ry hx hy
  rw [WideOp.eval] at hres
  exact Lands.of_check hres (flag.trans Nat.not_le.symm) ends

/-- Difference modulo the width. -/
theorem wrapSub_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.wrapSub (k := k)).eval x y = res)
    (built : (binOp (.wrapSub (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res := by
  obtain ⟨o, -, ends⟩ :=
    @difference_ends k x y xs ys use g g' code c s m false built rx ry hx hy
  exact Lands.of_ok hres ends.unchecked

end

/-! ## Comparisons -/

/-- Two lists of leaves, each named: what follows runs with names of the
same values. -/
theorem namedAll₂_continues {xs ys : List Ir.Expr}
    {F : List Ir.Expr → List Ir.Expr → LowerM Ir.Code} {g g' : Lowering} {code : Ir.Code}
    (h : (namedAll xs fun xs => namedAll ys fun ys => F xs ys).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine) :
    ∃ xs' ys' g₁ k g₂ ρ, Grows g g₁ ∧ (F xs' ys').run g₁ = .ok (k, g₂) ∧ Grows g₂ g' ∧
      (∀ e ∈ xs', Reads g₁.nextVar e) ∧ (∀ e ∈ ys', Reads g₁.nextVar e) ∧
      (∀ v, v < g.nextVar → ρ v = s.vars v) ∧ xs'.map (·.eval c ρ) = xs.map (·.eval c s.vars) ∧
      ys'.map (·.eval c ρ) = ys.map (·.eval c s.vars) ∧
      code.run c s m = k.run c { s with vars := ρ } m := by
  obtain ⟨xs', g₁, k₁, g₂, ρ₁, grows₁, built₁, grows₂, reads₁, agree₁, holds₁, runs₁⟩ :=
    namedAll_continues xs h rx c s m
  obtain ⟨ys', g₃, k, g₄, ρ, grows₃, built₃, grows₄, reads₃, agree₃, holds₃, runs₃⟩ :=
    namedAll_continues ys built₁ (fun e he => (ry e he).mono grows₁.1) c { s with vars := ρ₁ } m
  refine ⟨xs', ys', g₃, k, g₄, ρ, grows₁.trans grows₃, built₃, grows₄.trans grows₂,
    fun e he => (reads₁ e he).mono grows₃.1, reads₃,
    fun v hv => (agree₃ v (Nat.lt_of_lt_of_le hv grows₁.1)).trans (agree₁ v hv), ?_, ?_,
    runs₁.trans runs₃⟩
  · simp only [id] at holds₁
    rw [← holds₁]
    exact List.map_congr_left fun e he => (reads₁ e he).eval c agree₃
  · simp only [id] at holds₃
    rw [holds₃]
    exact List.map_congr_left fun e he => (ry e he).eval c agree₁

theorem less_reads {n : Nat} : (xs ys : List Ir.Expr) → (∀ e ∈ xs, Reads n e) →
    (∀ e ∈ ys, Reads n e) → Reads n (less xs ys)
  | [], _, _, _ => by unfold less; exact Reads.lit n _
  | [_], [], _, _ => by unfold less; exact Reads.lit n _
  | _ :: _ :: _, [], _, _ => by unfold less; exact Reads.lit n _
  | x :: xs, y :: ys, rx, ry => by
    have rest := less_reads xs ys (fun e he => rx e (.tail _ he))
      (fun e he => ry e (.tail _ he))
    have hx := rx x (.head _)
    have hy := ry y (.head _)
    have both : Reads n (.bin .lt x y) := Reads.bin.2 ⟨hx, hy⟩
    have step : Reads n (.bin .or (.bin .lt x y) (.bin .and (.bin .eq x y) (less xs ys))) :=
      Reads.bin.2 ⟨both, Reads.bin.2 ⟨Reads.bin.2 ⟨hx, hy⟩, rest⟩⟩
    rcases xs with _ | ⟨x', xs⟩ <;> rcases ys with _ | ⟨y', ys⟩
    · exact both
    · exact step
    · exact step
    · exact step

theorem encode_bool (b : Bool) : Ty.encode .bool b = [Ir.ofBool b] := by
  cases b <;> rfl

theorem iszero_ofBool (b : Bool) : Ir.Op1.eval .iszero (Ir.ofBool b) = Ir.ofBool !b := by
  cases b <;> rfl

section
variable {k : Nat} (x y : (Ty.wide k).denote) {xs ys : List Ir.Expr} {use : Use}
  {g g' : Lowering} {code : Ir.Code} (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)

/-- The names of two wide integers, compared by `less`. -/
private theorem compare_continues {F : List Ir.Expr → List Ir.Expr → Ir.Expr} {P : List U256 → Prop}
    (built : (namedAll xs fun xs => namedAll ys fun ys => use [F xs ys]).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y)
    (reads : ∀ n xs' ys', (∀ e ∈ xs', Reads n e) → (∀ e ∈ ys', Reads n e) → Reads n (F xs' ys'))
    (holds : ∀ ρ xs' ys', xs'.length = ys'.length → xs'.map (·.eval c ρ) = Ty.encode (.wide k) x →
      ys'.map (·.eval c ρ) = Ty.encode (.wide k) y → P [(F xs' ys').eval c ρ]) :
    Continues use id g g' code c s m P := by
  obtain ⟨xs', ys', g₁, k', g₂, ρ, grows₁, built', grows₂, reads₁, reads₂, agree, vx, vy, runs⟩ :=
    namedAll₂_continues built rx ry c s m
  have len : xs'.length = ys'.length := by
    have lx := congrArg List.length (vx.trans hx)
    have ly := congrArg List.length (vy.trans hy)
    rw [List.length_map] at lx ly
    rw [lx, ly, ((encode_wide x).1 rfl).1, ((encode_wide y).1 rfl).1]
  refine ⟨[F xs' ys'], g₁, k', g₂, ρ, grows₁, built', grows₂, ?_, agree, ?_, runs⟩
  · intro e he
    simp only [id, List.mem_singleton] at he
    exact he ▸ reads _ xs' ys' reads₁ reads₂
  · exact holds ρ xs' ys' len (vx.trans hx) (vy.trans hy)

/-- `x < y`, comparing the limbs from the most significant. -/
theorem lt_lands {res : Except Failure Ty.bool.denote}
    (hres : (WideOp.lt (k := k)).eval x y = res)
    (built : (binOp (.lt (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res := by
  refine Lands.of_ok hres (compare_continues x y c s m built rx ry hx hy
    (fun _ xs' ys' r r' => less_reads xs' ys' r r') ?_)
  intro ρ xs' ys' len vx vy
  rw [encode_bool, less_eval c ρ xs' ys' len, vx, vy, ((encode_wide x).1 rfl).2,
    ((encode_wide y).1 rfl).2]
  simp only [BitVec.lt_def]

/-- `x ≤ y`, as `y < x` negated. -/
theorem le_lands {res : Except Failure Ty.bool.denote}
    (hres : (WideOp.le (k := k)).eval x y = res)
    (built : (binOp (.le (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res := by
  refine Lands.of_ok hres (compare_continues x y c s m built rx ry hx hy
    (fun _ xs' ys' r r' => Reads.un.2 (less_reads ys' xs' r' r)) ?_)
  intro ρ xs' ys' len vx vy
  rw [encode_bool, Ir.Expr.eval, less_eval c ρ ys' xs' len.symm, vx, vy,
    ((encode_wide x).1 rfl).2, ((encode_wide y).1 rfl).2, iszero_ofBool]
  simp only [BitVec.le_def]
  rw [← decide_not]
  simp only [Nat.not_lt]

end

/-! ## Bits -/

/-- The limbs of a bitwise operation are the operation on the limbs. -/
theorem ofNat_bitwise {F : U256 → U256 → U256} {N : Nat → Nat → Nat}
    (shr : ∀ a b j, N a b / 2 ^ j = N (a / 2 ^ j) (b / 2 ^ j))
    (word : ∀ u v, BitVec.ofNat 256 (N u v) = F (BitVec.ofNat 256 u) (BitVec.ofNat 256 v)) :
    (count a b : Nat) →
      Limbs.ofNat count (N a b) = List.zipWith F (Limbs.ofNat count a) (Limbs.ofNat count b)
  | 0, _, _ => rfl
  | count + 1, a, b => by
    rw [Limbs.ofNat, Limbs.ofNat, Limbs.ofNat, List.zipWith_cons_cons, shr, word,
      ofNat_bitwise shr word count a b]

theorem zipWith_reads {n : Nat} {op : Ir.Op2} : (xs ys : List Ir.Expr) →
    (∀ e ∈ xs, Reads n e) → (∀ e ∈ ys, Reads n e) →
    ∀ e ∈ List.zipWith (.bin op) xs ys, Reads n e
  | [], _, _, _, _, he => nomatch he
  | _ :: _, [], _, _, _, he => nomatch he
  | x :: xs, y :: ys, rx, ry, e, he => by
    rw [List.zipWith_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact Reads.bin.2 ⟨rx x (.head _), ry y (.head _)⟩
    · exact zipWith_reads xs ys (fun e he => rx e (.tail _ he)) (fun e he => ry e (.tail _ he))
        e he

section
variable {k : Nat} (x y : (Ty.wide k).denote) {xs ys : List Ir.Expr} {use : Use}
  {g g' : Lowering} {code : Ir.Code} (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)

/-- An operation on each pair of limbs: the limbs of the operation on the
numbers. -/
private theorem bitwise_lands {op : Ir.Op2} {F : U256 → U256 → U256} {N : Nat → Nat → Nat}
    {z : (Ty.wide k).denote} {res : Except Failure (Ty.wide k).denote}
    (shr : ∀ a b j, N a b / 2 ^ j = N (a / 2 ^ j) (b / 2 ^ j))
    (word : ∀ u v, BitVec.ofNat 256 (N u v) = F (BitVec.ofNat 256 u) (BitVec.ofNat 256 v))
    (evalOp : ∀ u v, op.eval u v = F u v) (hz : z.toNat = N x.toNat y.toNat)
    (hres : (pure z : Except Failure (Ty.wide k).denote) = res)
    (built : (use (List.zipWith (.bin op) xs ys)).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res := by
  refine Lands.of_ok hres (Continues.here built (zipWith_reads xs ys rx ry) ?_)
  show List.map _ (List.zipWith _ xs ys) = Limbs.ofNat (k + 2) z.toNat
  rw [hz, ofNat_bitwise shr word, List.map_zipWith]
  simp only [Ir.Expr.eval, evalOp]
  have := List.zipWith_map (f := F) (g := (·.eval c s.vars)) (h := (·.eval c s.vars))
    (l₁ := xs) (l₂ := ys)
  rw [hx, hy] at this
  exact this.symm

theorem bitAnd_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.bitAnd (k := k)).eval x y = res)
    (built : (binOp (.bitAnd (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res :=
  bitwise_lands x y c s m (op := .and) (F := (· &&& ·)) (N := (· &&& ·))
    (fun a b j => by simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib])
    (fun _ _ => BitVec.ofNat_and) (fun _ _ => rfl) (BitVec.toNat_and x y) hres built rx ry hx hy

theorem bitOr_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.bitOr (k := k)).eval x y = res)
    (built : (binOp (.bitOr (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res :=
  bitwise_lands x y c s m (op := .or) (F := (· ||| ·)) (N := (· ||| ·))
    (fun a b j => by simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib])
    (fun _ _ => BitVec.ofNat_or) (fun _ _ => rfl) (BitVec.toNat_or x y) hres built rx ry hx hy

theorem bitXor_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.bitXor (k := k)).eval x y = res)
    (built : (binOp (.bitXor (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res :=
  bitwise_lands x y c s m (op := .xor) (F := (· ^^^ ·)) (N := (· ^^^ ·))
    (fun a b j => by simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib])
    (fun _ _ => BitVec.ofNat_xor) (fun _ _ => rfl) (BitVec.toNat_xor x y) hres built rx ry hx hy

end

end Omegyu.Compile.Wide
