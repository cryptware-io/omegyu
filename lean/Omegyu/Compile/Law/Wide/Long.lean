import Omegyu.Compile.Law.Wide.Turn
import Omegyu.Compile.Law.Wide.Word

/-!
# Division of wide integers

The laws of `binOp` for `div` and `mod`, which `divide` lowers.  A divisor
of one limb goes to `byWord`; a wider one to `bitwise`, a loop of `turn`s
over the `T = 256 * (n - 1)` bits of the dividend below its top limb.  The
state of `n` limbs `R` and `n` limbs `Z` starts as the top limb and the
others moved up a limb; after `t` turns `R` is `⌊X / 2 ^ (T - t)⌋ mod Y`
and `Z` holds the bits of `X` not yet brought down above the quotient so
far (`Inv`).  Before each turn `R` is at most the number the bits brought
down make, below `2 ^ (256 * n - 1)` (`remainder_lt`), as a turn needs.  The top limb is
below `2 ^ 256 ≤ Y`, so `T` turns give the remainder in `R` and the
quotient in `Z`.
-/

namespace Omegyu.Compile.Wide.Long

open Omegyu.Compile.Wide

/-! ## The arithmetic of the loop -/

/-- A turn brings down the next bit of `X`, given that `X` has `w` bits,
`u + 1` of them not yet brought down after `t` turns. -/
theorem bit_step {X Y u t w A Z : Nat} (hw : w = u + 1 + t + 256) (hX : X < 2 ^ w)
    (hY : 2 ^ 256 ≤ Y) (hA : X / 2 ^ (u + 1) = A)
    (hZ : X % 2 ^ (u + 1) * 2 ^ (256 + t) + A / Y = Z) :
    (2 * (A % Y) + Z / 2 ^ (w - 1)) % Y = X / 2 ^ u % Y ∧
    2 * Z % 2 ^ w + (2 * (A % Y) + Z / 2 ^ (w - 1)) / Y =
      X % 2 ^ u * 2 ^ (256 + (t + 1)) + X / 2 ^ u / Y := by
  have Ypos : 0 < Y := Nat.lt_of_lt_of_le (Nat.two_pow_pos 256) hY
  have pp : 0 < 2 ^ u := Nat.two_pow_pos u
  have Pp : 0 < 2 ^ (256 + t) := Nat.two_pow_pos _
  -- The bit of `X` brought down.
  have e1 : X / 2 ^ u = 2 * A + X / 2 ^ u % 2 := by
    rw [← hA, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    exact (Nat.div_add_mod _ 2).symm
  have e2 : X % 2 ^ (u + 1) = X % 2 ^ u + 2 ^ u * (X / 2 ^ u % 2) := Nat.mod_pow_succ
  have bt1 := Nat.mod_two_eq_zero_or_one (X / 2 ^ u)
  generalize X / 2 ^ u % 2 = bt at e1 e2 bt1
  have hxl := Nat.mod_lt X pp
  generalize X % 2 ^ u = xl at e2 hxl ⊢
  -- The quotient so far is below `2 ^ t`.
  have Alt : A < 2 ^ t * 2 ^ 256 := by
    rw [← hA, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← Nat.pow_add]
    rw [hw] at hX
    rw [show t + 256 + (u + 1) = u + 1 + t + 256 by omega]
    exact hX
  have qlt : A / Y < 2 ^ t := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ 256)
    calc A / Y * 2 ^ 256 ≤ A / Y * Y := Nat.mul_le_mul_left _ hY
      _ ≤ A := Nat.div_mul_le_self A Y
      _ < 2 ^ t * 2 ^ 256 := Alt
  have tP : 2 ^ t ≤ 2 ^ (256 + t) := Nat.pow_le_pow_right (by decide) (by omega)
  have AY := Nat.div_add_mod A Y
  generalize A / Y = q at hZ qlt AY
  generalize A % Y = R at AY ⊢
  -- The bit is the top bit of `Z`.
  have pw : 2 ^ (w - 1) = 2 ^ (256 + t) * 2 ^ u := by
    rw [← Nat.pow_add]; congr 1; omega
  have hb : Z / 2 ^ (w - 1) = bt := by
    rw [pw, ← Nat.div_div_eq_div_mul, ← hZ, e2, Nat.add_comm _ q, Nat.add_mul_div_right _ _ Pp,
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le qlt tP), Nat.zero_add, Nat.mul_comm (2 ^ u) bt,
      Nat.add_mul_div_right _ _ pp, Nat.div_eq_of_lt hxl, Nat.zero_add]
  rw [hb]
  -- The number with the bit: `Y * (2 * q) + (2 * R + bt)`.
  have e3 : X / 2 ^ u = Y * (2 * q) + (2 * R + bt) := by
    rw [e1, ← AY, Nat.mul_add, Nat.mul_left_comm]; omega
  refine ⟨by rw [e3, Nat.mul_add_mod], ?_⟩
  rw [e3, Nat.mul_add_div Ypos]
  -- Twice `Z` modulo the width.
  have pW : 2 ^ w = 2 ^ u * (2 * 2 ^ (256 + t)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ u) 2, ← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  have p2 : 2 ^ (256 + (t + 1)) = 2 * 2 ^ (256 + t) := by
    rw [show 256 + (t + 1) = (256 + t) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  generalize 2 ^ (256 + t) = P at Pp tP p2 pW hZ
  generalize 2 ^ u = p at pp e2 hxl pW
  rw [p2, pW, ← hZ, e2]
  have twoZ : 2 * ((xl + p * bt) * P + q) = (xl * (2 * P) + 2 * q) + bt * (p * (2 * P)) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    omega
  have small : xl * (2 * P) + 2 * q < p * (2 * P) := by
    have : (xl + 1) * (2 * P) ≤ p * (2 * P) := Nat.mul_le_mul_right _ hxl
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  rw [twoZ, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]
  omega

/-- The state after `t` of the turns on `n` limbs of `X` by `Y`: `2 * n`
limbs, and when `Y` is not below `2 ^ 256`, the first `n` the remainder of
the bits brought down, the others the bits not yet brought down above the
quotient so far. -/
def Inv (n X Y t : Nat) (vals : List U256) : Prop :=
  vals.length = 2 * n ∧ (2 ^ 256 ≤ Y →
    value (vals.take n) = X / 2 ^ (256 * (n - 1) - t) % Y ∧
    value (vals.drop n) =
      X % 2 ^ (256 * (n - 1) - t) * 2 ^ (256 + t) + X / 2 ^ (256 * (n - 1) - t) / Y)

/-- Before each turn, the bits brought down make a number below half the
width, and so does its remainder. -/
theorem remainder_lt {n X Y t : Nat} (ht : t < 256 * (n - 1)) (hX : X < 2 ^ (256 * n)) :
    X / 2 ^ (256 * (n - 1) - t) % Y < 2 ^ (256 * n - 1) := by
  refine Nat.lt_of_le_of_lt (Nat.mod_le _ _) ?_
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
  exact Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by omega))

theorem inv_step {n X Y t : Nat} {vals ws : List U256} (ht : t < 256 * (n - 1))
    (hX : X < 2 ^ (256 * n)) (hI : Inv n X Y t vals)
    (hw : ws.length = 2 * n ∧ (value (vals.take n) < Y →
      value (vals.take n) < 2 ^ (256 * n - 1) →
      value (ws.take n) =
        (2 * value (vals.take n) + value (vals.drop n) / 2 ^ (256 * n - 1)) % Y ∧
      value (ws.drop n) = 2 * value (vals.drop n) % 2 ^ (256 * n) +
        (2 * value (vals.take n) + value (vals.drop n) / 2 ^ (256 * n - 1)) / Y)) :
    Inv n X Y (t + 1) ws := by
  refine ⟨hw.1, fun big => ?_⟩
  obtain ⟨hR, hZ⟩ := hI.2 big
  have half : value (vals.take n) < 2 ^ (256 * n - 1) := hR ▸ remainder_lt ht hX
  have e : 256 * (n - 1) - t = 256 * (n - 1) - (t + 1) + 1 := by omega
  rw [e] at hR hZ
  have lt : value (vals.take n) < Y :=
    hR ▸ Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.two_pow_pos 256) big)
  obtain ⟨hR', hZ'⟩ := hw.2 lt half
  rw [hR, hZ] at hR' hZ'
  obtain ⟨s1, s2⟩ := bit_step (w := 256 * n) (u := 256 * (n - 1) - (t + 1)) (t := t)
    (by omega) hX big rfl rfl
  exact ⟨hR'.trans s1, hZ'.trans s2⟩

theorem inv_start {n Y : Nat} {x0 : U256} {rest : List U256} (hn : rest.length + 1 = n) :
    Inv n (value (x0 :: rest)) Y 0
      ((List.replicate (n - 1) 0 ++ [x0]) ++ (rest ++ [0])) := by
  have len : (List.replicate (n - 1) (0 : U256) ++ [x0]).length = n := by
    rw [List.length_append, List.length_replicate, List.length_singleton]; omega
  refine ⟨by rw [List.length_append, len, List.length_append, List.length_singleton]; omega,
    fun big => ?_⟩
  rw [List.take_left' len, List.drop_left' len, value_snoc, value_snoc, value_replicate_zero,
    Nat.zero_mul, Nat.zero_add, Nat.sub_zero, show (0 : U256).toNat = 0 from rfl, Nat.add_zero,
    Nat.add_zero, value, show 256 * (n - 1) = 256 * rest.length by omega]
  have lt := value_lt rest
  have x0lt : x0.toNat < Y := Nat.lt_of_lt_of_le x0.isLt big
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt lt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt x0lt, Nat.div_eq_of_lt x0lt]
  exact ⟨rfl, (Nat.add_zero _).symm⟩

theorem inv_end {n X Y : Nat} {vals : List U256} (hI : Inv n X Y (256 * (n - 1)) vals)
    (big : 2 ^ 256 ≤ Y) : value (vals.take n) = X % Y ∧ value (vals.drop n) = X / Y := by
  obtain ⟨hR, hZ⟩ := hI.2 big
  simp only [Nat.sub_self, Nat.pow_zero, Nat.div_one, Nat.mod_one, Nat.zero_mul,
    Nat.zero_add] at hR hZ
  exact ⟨hR, hZ⟩

/-! ## The loop -/

/-- The loop of `bitwise` on `n` limbs of `X` and `Y`, at least two: the
quotient or the remainder in `n` limbs, when `Y` is not below `2 ^ 256`. -/
theorem bitwise_continues {quotient : Bool} {xs ys : List Ir.Expr} {use : Use}
    {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}
    {n : Nat} (h : (bitwise quotient xs ys use).run g = .ok (code, g'))
    (ry : ∀ e ∈ ys, Reads g.nextVar e) (lx : xs.length = n) (ly : ys.length = n)
    (two : 2 ≤ n) (count : 256 * (n - 1) < 2 ^ 256)
    {X Y : Nat} (hX : value (xs.map (·.eval c s.vars)) = X)
    (hY : value (ys.map (·.eval c s.vars)) = Y) :
    Continues use id g g' code c s m fun ws =>
      ws.length = n ∧ (2 ^ 256 ≤ Y → value ws = if quotient then X / Y else X % Y) := by
  subst lx
  obtain ⟨x0e, rest, rfl⟩ : ∃ x0e rest, xs = x0e :: rest := by
    cases xs with
    | nil => simp at two
    | cons x0e rest => exact ⟨x0e, rest, rfl⟩
  generalize hn : (x0e :: rest).length = n at ly two count
  unfold bitwise at h
  simp only [hn] at h
  have hXlt : X < 2 ^ (256 * n) := by
    have := value_lt ((x0e :: rest).map (·.eval c s.vars))
    rw [List.length_map, hn, hX] at this
    exact this
  have lenI : (List.replicate (n - 1) (lit 0) ++ [(x0e :: rest).headD (lit 0)] ++
      ((x0e :: rest).drop 1 ++ [lit 0])).length = 2 * n := by
    simp only [List.length_append, List.length_replicate, List.length_drop, ← hn,
      List.length_cons, List.length_nil]
    omega
  refine Continues.restrict (f := fun a => if quotient then a.drop n else a.take n)
    (F := fun a => if quotient then a.drop n else a.take n) ?_ ?_
    (Continues.weaken (repeated_continues (Inv n X Y) h ?_ (N := 256 * (n - 1)) (by omega)
      ?_ ?_ ?_) ?_)
  · intro a ρ
    cases quotient <;> simp [List.map_drop, List.map_take]
  · intro a k ha e he
    cases quotient
    · exact ha e (List.mem_of_mem_take he)
    · exact ha e (List.mem_of_mem_drop he)
  · show (BitVec.ofNat 256 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt count]
  · -- The state the loop starts from.
    have := inv_start (n := n) (Y := Y) (x0 := x0e.eval c s.vars)
      (rest := rest.map (·.eval c s.vars)) (by rw [List.length_map, ← hn, List.length_cons])
    rw [← List.map_cons, hX] at this
    simpa [List.map_append, List.map_replicate, lit, Ir.Expr.eval] using this
  · intro t vals hI
    rw [hI.1, lenI]
  · -- Each turn.
    intro k g₂ hk t ht s' vals hI agree back
    rw [lenI] at hk back ⊢
    have reads : ∀ e ∈ (List.range' (g.nextVar + 1) (2 * n)).map Ir.Expr.var,
        Reads ({ g with nextVar := g.nextVar + 1 + 2 * n } : Lowering).nextVar e := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 he
      exact Reads.var (List.mem_range'_1.1 hv).2
    have values : ((List.range' (g.nextVar + 1) (2 * n)).map Ir.Expr.var).map
        (·.eval c s'.vars) = vals := by
      rw [List.map_map]
      exact back
    have hY' : value (ys.map (·.eval c s'.vars)) = Y := by
      rw [← hY]
      congr 1
      exact List.map_congr_left fun e he => (ry e he).eval c agree
    have lstate : ((List.range' (g.nextVar + 1) (2 * n)).map Ir.Expr.var).length = 2 * n := by
      rw [List.length_map, List.length_range']
    refine Continues.weaken (turn_continues hk
      (fun e he => (ry e he).mono (by simp only; omega))
      (fun e he => reads e (List.mem_of_mem_take he))
      (fun e he => reads e (List.mem_of_mem_drop he)) c s' m ly
      (by rw [List.length_take, lstate]; omega) (by rw [List.length_drop, lstate]; omega)
      (by omega) (by rw [List.map_take, values]) (by rw [List.map_drop, values]) hY')
      fun ws hw => inv_step ht hXlt hI hw
  · intro vals hI
    have lv := hI.1
    cases quotient
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by rw [List.length_take]; omega, fun big => (inv_end hI big).1⟩
    · simp only [↓reduceIte]
      exact ⟨by rw [List.length_drop]; omega, fun big => (inv_end hI big).2⟩

/-- The code of `bitwise` jumps to a join point it continues to. -/
theorem bitwise_jumps {quotient : Bool} {xs ys : List Ir.Expr} {j : Ir.Join} {g g' : Lowering}
    {code : Ir.Code} (h : (bitwise quotient xs ys fun ws => pure (.jump j ws)).run g =
      .ok (code, g')) : 1 ≤ jumpsTo j code := by
  unfold bitwise repeated at h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨_, _, _, h⟩ := bind_ok h
  obtain ⟨after, _, ha, h⟩ := bind_ok h
  obtain ⟨rfl, -⟩ := pure_ok h
  obtain ⟨rfl, -⟩ := pure_ok ha
  simp [jumpsTo]

/-! ## Division by the lowest limb -/

/-- `byWord` only names fresh variables, whatever the divisor. -/
theorem byWord_fresh (quotient : Bool) (xs : List Ir.Expr) (d : Ir.Expr) :
    Fresh (byWord quotient xs d) := by
  unfold byWord exact step wrapped remainder
  fresh

/-- Code built from `byWord` that jumps to a join point grows and jumps to
it once. -/
theorem byWord_jumps {quotient : Bool} {xs : List Ir.Expr} {d : Ir.Expr} {j : Ir.Join}
    {rest : List Ir.Expr × Ir.Expr → LowerM Ir.Code} {g g' : Lowering} {code : Ir.Code}
    (h : (Build.code (byWord quotient xs d) rest).run g = .ok (code, g'))
    (jumps : ∀ a, ∃ ws, rest a = pure (.jump j ws)) : Grows g g' ∧ jumpsTo j code = 1 := by
  unfold Build.code at h
  obtain ⟨⟨a, bs⟩, g₁, hw, h⟩ := bind_ok h
  obtain ⟨k, g₂, hk, h⟩ := bind_ok h
  obtain ⟨rfl, rfl⟩ := pure_ok h
  obtain ⟨ws, hr⟩ := jumps a
  rw [hr] at hk
  obtain ⟨rfl, rfl⟩ := pure_ok hk
  refine ⟨((byWord_fresh _ _ _).grew hw).grows, ?_⟩
  rw [jumpsTo_lets]
  simp [jumpsTo]

/-! ## Limbs of the divisor -/

theorem isZero_eval {e : Ir.Expr} (h : isZero e = true) (c : Ir.Context) (ρ : Ir.Vars) :
    e.eval c ρ = 0 := by
  cases e with
  | lit w =>
    simp only [isZero, beq_iff_eq] at h
    exact h
  | _ => simp [isZero] at h

/-- A divisor's limbs: those above the lowest, and the lowest. -/
theorem divisor_split {ys : List Ir.Expr} {c : Ir.Context} {ρ : Ir.Vars} (ne : ys ≠ []) :
    value (ys.map (·.eval c ρ)) = value (ys.dropLast.map (·.eval c ρ)) * 2 ^ 256 +
      ((ys.map (fun e : Ir.Expr => e.eval c ρ)).getLastD 0).toNat := by
  have ne' : ys.map (·.eval c ρ) ≠ [] := by simpa using ne
  have split := List.dropLast_concat_getLast ne'
  have hl : (ys.map (·.eval c ρ)).getLastD 0 = (ys.map (·.eval c ρ)).getLast ne' := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast ne']
    rfl
  conv => lhs; rw [← split]
  rw [value_snoc, hl, List.map_dropLast]

/-- A divisor whose limbs above the lowest are zero is below `2 ^ 256`. -/
theorem divisor_small {ys : List Ir.Expr} {c : Ir.Context} {ρ : Ir.Vars} (ne : ys ≠ [])
    (zero : ∀ e ∈ ys.dropLast, e.eval c ρ = 0) :
    value (ys.map (·.eval c ρ)) = ((ys.map (fun e : Ir.Expr => e.eval c ρ)).getLastD 0).toNat := by
  rw [divisor_split ne, (value_eq_zero _).2, Nat.zero_mul, Nat.zero_add]
  intro w hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
  exact zero e he

/-- A divisor with a limb above the lowest that is not zero is not below `2 ^ 256`. -/
theorem divisor_big {ys : List Ir.Expr} {c : Ir.Context} {ρ : Ir.Vars} (ne : ys ≠ [])
    (some : ¬∀ e ∈ ys.dropLast, e.eval c ρ = 0) : 2 ^ 256 ≤ value (ys.map (·.eval c ρ)) := by
  rw [divisor_split ne]
  have : value (ys.dropLast.map (·.eval c ρ)) ≠ 0 := by
    intro z
    apply some
    intro e he
    exact (value_eq_zero _).1 z _ (List.mem_map_of_mem he)
  have : 2 ^ 256 * 1 ≤ 2 ^ 256 * value (ys.dropLast.map (·.eval c ρ)) :=
    Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero this)
  rw [Nat.mul_comm (value _)]
  omega

theorem MeansAll.zeros {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering} (n : Nat) :
    MeansAll c ρ bs g (List.replicate n (lit 0)) (List.replicate n 0) :=
  ⟨fun e he => (List.mem_replicate.1 he).2 ▸ Reads.lit _ _, by
    rw [List.map_replicate]
    rfl⟩

/-- `byWord` by the lowest limb of a divisor below `2 ^ 256`: the quotient,
or the remainder in as many limbs as the dividend. -/
theorem byLimb_continues {quotient : Bool} {xs ys : List Ir.Expr}
    {rest : List Ir.Expr × Ir.Expr → LowerM Ir.Code} {use : Use} {g g' : Lowering}
    {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine} {k : Nat}
    {x y r : (Ty.wide k).denote}
    (h : (Build.code (byWord quotient xs (ys.getLastD (lit 0))) rest).run g = .ok (code, g'))
    (same : ∀ a, rest a =
      use (if quotient then a.1 else List.replicate (xs.length - 1) (lit 0) ++ [a.2]))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y)
    (one : value (ys.map (·.eval c s.vars)) =
      ((ys.map (fun e : Ir.Expr => e.eval c s.vars)).getLastD 0).toNat)
    (nz : y ≠ 0) (hr : r.toNat = if quotient then x.toNat / y.toNat else x.toNat % y.toNat) :
    Continues use id g g' code c s m (· = Ty.encode (.wide k) r) := by
  obtain ⟨lx, vx⟩ := (encode_wide x).1 hx
  obtain ⟨ly, vy⟩ := (encode_wide y).1 hy
  rw [List.length_map] at lx
  rw [vy] at one
  have md : Means c s.vars #[] g (ys.getLastD (lit 0)) ((ys.map (·.eval c s.vars)).getLastD 0) :=
    MeansAll.getLastD (MeansAll.base ry) (Means.lit 0)
  have ypos : 0 < y.toNat := Nat.pos_of_ne_zero fun z => nz (BitVec.eq_of_toNat_eq z)
  have dnz : (ys.map (·.eval c s.vars)).getLastD 0 ≠ 0 := by
    rw [Ne, zero_iff, ← one]
    omega
  have ne : xs.map (·.eval c s.vars) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  refine Continues.via same (code_continues (leaves := fun a =>
    if quotient then a.1 else List.replicate (xs.length - 1) (lit 0) ++ [a.2]) h ?_)
  rintro ⟨qs, rr⟩ bs g₁ ran
  obtain ⟨grew, mr, mq⟩ := byWord_means ran (MeansAll.base (c := c) (ρ := s.vars) rx) md dnz ne
  rw [← one, vx] at mr
  rw [← one, vx, List.length_map, lx] at mq
  refine ⟨grew, ?_⟩
  have xlt := x.isLt
  have ylt := y.isLt
  cases quotient with
  | true =>
    simp only [↓reduceIte] at hr
    refine ⟨_, mq rfl, (encode_wide r).2 ⟨Limbs.length_ofNat _ _, ?_⟩⟩
    rw [value_ofNat, hr, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) xlt)]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hr
    refine ⟨_, MeansAll.append (MeansAll.zeros _) (MeansAll.cons.2 ⟨mr, MeansAll.nil _ _ _ _⟩),
      (encode_wide r).2 ⟨?_, ?_⟩⟩
    · rw [List.length_append, List.length_replicate, List.length_singleton, lx]
      omega
    · have small : x.toNat % y.toNat < 2 ^ 256 :=
        Nat.lt_trans (Nat.mod_lt _ ypos) (by rw [one]; exact BitVec.isLt _)
      rw [value_snoc, value_replicate_zero, Nat.zero_mul, Nat.zero_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt small, hr]

/-! ## The division -/

/-- A branch whose condition is not zero continues as its first path. -/
theorem Continues.taken {α : Type} {use : α → LowerM Ir.Code} {leaves : α → List Ir.Expr}
    {g g' : Lowering} {cond : Ir.Expr} {a b : Ir.Code} {c : Ir.Context} {s : Ir.Scope}
    {m : Ir.Machine} {P : List U256 → Prop} (hc : cond.eval c s.vars ≠ 0)
    (h : Continues use leaves g g' a c s m P) :
    Continues use leaves g g' (.branch cond a b) c s m P := by
  obtain ⟨a', g₁, k, g₂, ρ, grows₁, built, grows₂, reads, agree, holds, runs⟩ := h
  refine ⟨a', g₁, k, g₂, ρ, grows₁, built, grows₂, reads, agree, holds, ?_⟩
  show (if cond.eval c s.vars ≠ 0 then a.run c s m else b.run c s m) = _
  rw [ite_eq_left hc]
  exact runs

/-- The quotient or the remainder of wide integers: a panic for a zero
divisor, and otherwise the limbs of `r`. -/
theorem divide_lands {quotient : Bool} {k : Nat} {x y r : (Ty.wide k).denote}
    {xs ys : List Ir.Expr} {use : Use} {g g' : Lowering} {code : Ir.Code} {c : Ir.Context}
    {s : Ir.Scope} {m : Ir.Machine} {res : Except Failure (Ty.wide k).denote}
    (hr : r.toNat = if quotient then x.toNat / y.toNat else x.toNat % y.toNat)
    (hres : (if y = 0 then throw (.panic 0x12) else pure r) = res)
    (built : (divide quotient xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) (mono : Monotone g use)
    (count : 256 * (k + 1) < 2 ^ 256) :
    Lands use id g g' code c s m res := by
  unfold divide at built
  obtain ⟨xs', ys', g₁, k₁, g₂, ρ, grows₁, built, grows₂, rx', ry', agree, vx, vy, runs⟩ :=
    namedAll₂_continues built rx ry c s m
  rw [hx] at vx
  rw [hy] at vy
  obtain ⟨lx, valx⟩ := (encode_wide x).1 vx
  obtain ⟨ly, valy⟩ := (encode_wide y).1 vy
  rw [List.length_map] at lx ly
  have ne : ys' ≠ [] := List.ne_nil_of_length_pos (by omega)
  dsimp only at built
  -- The code branches to the division, or panics for a zero divisor.
  have tail : ∀ divided, k₁ = .branch (anyOf ys') divided (.panic 0x12) →
      (y ≠ 0 → Continues use id g₁ g₂ divided c { s with vars := ρ } m
        (· = Ty.encode (.wide k) r)) →
      Lands use id g g' code c s m res := by
    intro divided hk cont
    subst hk
    by_cases y0 : y = 0
    · simp only [y0, ↓reduceIte] at hres
      subst hres
      show code.run c s m = .reverted (Ir.panicData 0x12)
      have zero : ∀ e ∈ ys', e.eval c ρ = 0 := by
        have : value (ys'.map (·.eval c ρ)) = 0 := by rw [valy, y0]; simp
        intro e he
        exact (value_eq_zero _).1 this _ (List.mem_map_of_mem he)
      rw [runs]
      show (if (anyOf ys').eval c ρ ≠ 0 then _ else _) = _
      rw [ite_eq_right fun h => h ((anyOf_eval c ρ ys').2 zero)]
      rfl
    simp only [y0, ↓reduceIte] at hres
    subst hres
    have some : (anyOf ys').eval c ρ ≠ 0 := by
      intro z
      apply y0
      have := (value_eq_zero (ys'.map (·.eval c ρ))).2 (by
        intro w hw
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
        exact (anyOf_eval c ρ ys').1 z e he)
      rw [valy] at this
      exact BitVec.eq_of_toNat_eq (by simpa using this)
    exact Continues.under grows₁ grows₂ agree runs (Continues.taken some (cont y0))
  split at built
  · -- The limbs above the lowest are zero as written: division by a word.
    next hz =>
    obtain ⟨divided, g₃, hdiv, h⟩ := bind_ok built
    obtain ⟨rfl, rfl⟩ := pure_ok h
    exact tail divided rfl fun y0 => byLimb_continues hdiv (fun ⟨_, _⟩ => rfl) rx' ry' vx vy
      (divisor_small ne fun e he => isZero_eval (List.all_eq_true.1 hz e he) c ρ) y0 hr
  · -- Otherwise a join of the loop, for a divisor not below `2 ^ 256`, and
    -- division by a word.
    obtain ⟨divided, g₃, hdiv, h⟩ := bind_ok built
    obtain ⟨rfl, rfl⟩ := pure_ok h
    refine tail divided rfl fun y0 => merge_continues hdiv (mono.after grows₁) ?_
    intro j g₄ g₅ scope J reach hpaths
    dsimp only at hpaths
    obtain ⟨B, g₆, hB, h⟩ := bind_ok hpaths
    obtain ⟨L, g₇, hL, h⟩ := bind_ok h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have rx₄ : ∀ e ∈ xs', Reads g₄.nextVar e := fun e he => (rx' e he).mono reach.1
    have ry₄ : ∀ e ∈ ys', Reads g₄.nextVar e := fun e he => (ry' e he).mono reach.1
    have cB := bitwise_continues (s := { { s with vars := ρ } with joins := J }) (m := m) hB
      ry₄ lx ly (by omega) (by rw [show k + 2 - 1 = k + 1 by omega]; exact count) valx valy
    obtain ⟨growsL, jumpsL⟩ := byWord_jumps hL (fun ⟨_, _⟩ => ⟨_, rfl⟩)
    refine ⟨?_, Continues.branch (Grows.refl _) cB.grows growsL ?_ ?_⟩
    · show 2 ≤ jumpsTo j B + jumpsTo j L
      have := bitwise_jumps hB
      omega
    · intro hc
      have big := divisor_big ne fun all => hc ((anyOf_eval c ρ _).2 all)
      rw [valy] at big
      refine Continues.weaken cB fun ws ⟨len, val⟩ =>
        ⟨(encode_wide r).2 ⟨len, by rw [val big, hr]⟩, by omega⟩
    · intro hc
      refine Continues.weaken (byLimb_continues hL (fun ⟨_, _⟩ => rfl)
        (fun e he => (rx₄ e he).mono cB.grows.1) (fun e he => (ry₄ e he).mono cB.grows.1) vx vy
        (divisor_small ne ((anyOf_eval c ρ _).1 hc)) y0 hr) fun ws hw => ⟨hw, ?_⟩
      rw [hw, ((encode_wide r).1 rfl).1, lx]

end Omegyu.Compile.Wide.Long

namespace Omegyu.Compile.Wide

section
variable {k : Nat} {x y : (Ty.wide k).denote} {xs ys : List Ir.Expr} {use : Use}
  {g g' : Lowering} {code : Ir.Code} {c : Ir.Context} {s : Ir.Scope} {m : Ir.Machine}

/-- `x / y`: panic 0x12 for a zero divisor, and otherwise the limbs of the
quotient, for at most `2 ^ 256` bits of the dividend below its top limb. -/
theorem div_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.div (k := k)).eval x y = res)
    (built : (binOp (.div (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) (mono : Monotone g use)
    (count : 256 * (k + 1) < 2 ^ 256) :
    Lands use id g g' code c s m res := by
  rw [WideOp.eval] at hres
  exact Long.divide_lands (quotient := true) (by rw [BitVec.toNat_udiv]; rfl) hres built rx ry
    hx hy mono count

/-- `x % y`: panic 0x12 for a zero divisor, and otherwise the limbs of the
remainder. -/
theorem mod_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.mod (k := k)).eval x y = res)
    (built : (binOp (.mod (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) (mono : Monotone g use)
    (count : 256 * (k + 1) < 2 ^ 256) :
    Lands use id g g' code c s m res := by
  rw [WideOp.eval] at hres
  exact Long.divide_lands (quotient := false) (by rw [BitVec.toNat_umod]; rfl) hres built rx ry
    hx hy mono count

end

end Omegyu.Compile.Wide
