import Omegyu.Compile.Law.Wide.Add

/-!
# Shifts of wide integers

The laws of `binOp` for `shl` and `shr`, which `shift` lowers.  The code
names the limbs and the amount `a`; the distance in limbs `a / 256` selects,
for each limb, the one it moves to by an or of products with comparisons
(`moved`); the low byte `b = a % 256` then moves bits across neighbouring
limbs (`limb`).  Bit `p` of the result is a bit of the operand (`low_shl`,
`low_shr`), so the limbs make `x <<< a` modulo the width and `x >>> a`.

The distances compared with `lit d` must stay below `2 ^ 256`: the laws take
`k + 2 ≤ 2 ^ 256`.  For more limbs `lit d` wraps, two distances match, and
the code is wrong.
-/

namespace Omegyu.Compile.Wide.Shift

/-! ## Lists of expressions -/

/-- A limb by index, or a default. -/
theorem getD_eval (c : Ir.Context) (ρ : Ir.Vars) (dflt : Ir.Expr) : (es : List Ir.Expr) →
    (i : Nat) → (es.getD i dflt).eval c ρ = (es.map (·.eval c ρ)).getD i (dflt.eval c ρ)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: es, i + 1 => getD_eval c ρ dflt es i

theorem getD_reads {n : Nat} {dflt : Ir.Expr} (hd : Reads n dflt) : (es : List Ir.Expr) →
    (∀ e ∈ es, Reads n e) → (i : Nat) → Reads n (es.getD i dflt)
  | [], _, _ => hd
  | e :: _, h, 0 => h e (.head _)
  | _ :: es, h, i + 1 => getD_reads hd es (fun e he => h e (.tail _ he)) i

theorem getD_range_map {α : Type} (f : Nat → α) (n i : Nat) (d : α) :
    ((List.range n).map f).getD i d = if i < n then f i else d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  split
  · next h => rw [List.getElem?_range h]; rfl
  · next h => rw [List.getElem?_eq_none (by rw [List.length_range]; omega)]; rfl

theorem getD_beyond {α : Type} (l : List α) {i : Nat} (d : α) (h : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

section
variable {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering}

theorem Means.of_eq {e : Ir.Expr} {w w' : U256} (h : Means c ρ bs g e w) (eq : w = w') :
    Means c ρ bs g e w' := eq ▸ h

theorem MeansAll.getD {es : List Ir.Expr} {ws : List U256} {dflt : Ir.Expr} {w₀ : U256}
    (h : MeansAll c ρ bs g es ws) (hd : Means c ρ bs g dflt w₀) (i : Nat) :
    Means c ρ bs g (es.getD i dflt) (ws.getD i w₀) :=
  ⟨getD_reads hd.1 es h.1 i, by rw [getD_eval, h.2, hd.2]⟩

theorem MeansAll.ofMap {α : Type} {l : List α} {F : α → Ir.Expr} {W : α → U256}
    (h : ∀ a ∈ l, Means c ρ bs g (F a) (W a)) : MeansAll c ρ bs g (l.map F) (l.map W) := by
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
    exact (h a ha).1
  · rw [List.map_map]
    exact List.map_congr_left fun a ha => (h a ha).2

/-- `anyOf` is the or of the words. -/
theorem anyOf_or (c : Ir.Context) (ρ : Ir.Vars) : (es : List Ir.Expr) →
    (anyOf es).eval c ρ = (es.map (·.eval c ρ)).foldr (· ||| ·) 0
  | [] => rfl
  | [e] => by simp [anyOf]
  | e :: e' :: es => by
    show (Ir.Expr.bin .or e (anyOf (e' :: es))).eval c ρ = _
    rw [Ir.Expr.eval, Ir.Op2.eval, anyOf_or c ρ (e' :: es)]
    rfl

theorem MeansAll.anyOf {es : List Ir.Expr} {ws : List U256} (h : MeansAll c ρ bs g es ws) :
    Means c ρ bs g (Wide.anyOf es) (ws.foldr (· ||| ·) 0) :=
  ⟨anyOf_reads es h.1, by rw [anyOf_or, h.2]⟩

end

/-- Names of expressions that each mean a word: the words. -/
theorem mapM_means {α : Type} {c : Ir.Context} {ρ : Ir.Vars} (F : α → Ir.Expr) (W : α → U256) :
    (l : List α) → {bs bs' : Bindings} → {g g' : Lowering} → {rs : List Ir.Expr} →
    (∀ a ∈ l, Means c ρ bs g (F a) (W a)) → Ran (l.mapM fun a => Wide.name (F a)) bs g rs bs' g' →
    Grew bs g bs' g' ∧ MeansAll c ρ bs' g' rs (l.map W)
  | [], bs, bs', g, g', rs, _, h => by
    simp only [List.mapM_nil] at h
    obtain ⟨ha, hb, hg⟩ := Ran.pure h
    rw [ha, hb, hg]
    exact ⟨Grew.refl bs g, MeansAll.nil c ρ bs g⟩
  | a :: l, bs, bs', g, g', rs, each, h => by
    simp only [List.mapM_cons] at h
    obtain ⟨r, bs₁, g₁, hr, h⟩ := Ran.bind h
    obtain ⟨rs', bs₂, g₂, hrs, h⟩ := Ran.bind h
    obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
    obtain ⟨grew₁, mr⟩ := name_means hr (each a (.head _))
    obtain ⟨grew₂, mrs⟩ := mapM_means F W l
      (fun a' ha' => (each a' (.tail _ ha')).grow grew₁) hrs
    exact ⟨grew₁.trans grew₂, MeansAll.cons.2 ⟨mr.grow grew₂, mrs⟩⟩

/-! ## Selection by an or -/

theorem foldr_or_init (l : List U256) (z : U256) :
    l.foldr (· ||| ·) z = l.foldr (· ||| ·) 0 ||| z := by
  induction l with
  | nil => exact BitVec.zero_or.symm
  | cons x l ih => simp only [List.foldr_cons, ih, BitVec.or_assoc]

/-- An or of words each kept where its index is `L`: the word at `L`. -/
theorem select_fold (L : Nat) (v : Nat → U256) : (m : Nat) →
    ((List.range m).map fun d => Ir.ofBool (decide (L = d)) * v d).foldr (· ||| ·) 0 =
      if L < m then v L else 0
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.foldr_append, List.map_cons, List.map_nil,
      List.foldr_cons, List.foldr_nil, foldr_or_init, select_fold L v m]
    by_cases lt : L < m
    · have ne : L ≠ m := Nat.ne_of_lt lt
      simp [lt, ne, Ir.ofBool, Nat.lt_succ_of_lt lt]
    · by_cases eq : L = m
      · subst eq
        simp [Ir.ofBool]
      · have : ¬L < m + 1 := by omega
        simp [lt, eq, this, Ir.ofBool]

/-! ## Bits of limbs -/

theorem testBit_word (w : U256) {r : Nat} (h : 256 ≤ r) : w.toNat.testBit r = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) h))

/-- Bit `p` of limbs, the least significant first, is a bit of limb `p / 256`. -/
theorem testBit_low : (l : List U256) → (p : Nat) →
    (low l).testBit p = (l.getD (p / 256) 0).toNat.testBit (p % 256)
  | [], p => by simp [low, Nat.zero_testBit]
  | w :: l, p => by
    rw [low, Nat.add_comm, Nat.testBit_two_pow_mul_add _ w.isLt]
    split
    · next h =>
      rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
      rfl
    · next h =>
      obtain ⟨q, hq⟩ : ∃ q, p / 256 = q + 1 := ⟨p / 256 - 1, by omega⟩
      rw [testBit_low l (p - 256), hq, List.getD_cons_succ,
        show (p - 256) / 256 = q by omega, show (p - 256) % 256 = p % 256 by omega]

/-- Limb `i` after the limbs move by `L`: towards the most significant when
`left`. -/
def moved (left : Bool) (xw : List U256) (L i : Nat) : U256 :=
  if left then (if L ≤ i then xw.getD (i - L) 0 else 0) else xw.getD (i + L) 0

/-- Limb `i` of the shift of limbs `xw`, the least significant first, by `a`. -/
def limb (left : Bool) (xw : List U256) (a : U256) (i : Nat) : U256 :=
  if left then
    moved true xw (a.toNat / 256) i <<< (a.toNat % 256) |||
      (if i = 0 then 0 else moved true xw (a.toNat / 256) (i - 1) >>> (256 - a.toNat % 256))
  else
    moved false xw (a.toNat / 256) i >>> (a.toNat % 256) |||
      (if i + 1 = xw.length then 0
        else if 256 - a.toNat % 256 < 256 then
          moved false xw (a.toNat / 256) (i + 1) <<< (256 - a.toNat % 256)
        else 0)

/-- Bit `r` of a limb below 256 is a bit of the number. -/
theorem testBit_getD (xw : List U256) (q r : Nat) (h : r < 256) :
    (xw.getD q 0).toNat.testBit r = (low xw).testBit (256 * q + r) := by
  rw [testBit_low, show (256 * q + r) / 256 = q by omega, show (256 * q + r) % 256 = r by omega]

/-- The limbs of a left shift make the number shifted, modulo the width. -/
theorem low_shl (xw : List U256) (n : Nat) (a : U256) :
    low ((List.range n).map (limb true xw a)) = (low xw <<< a.toNat) % 2 ^ (256 * n) := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [testBit_low, getD_range_map, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  by_cases hi : p / 256 < n
  · rw [ite_eq_left hi, decide_eq_true (show p < 256 * n by omega), Bool.true_and]
    simp only [limb, moved, ite_true, BitVec.toNat_or, BitVec.toNat_shiftLeft,
      Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    rw [decide_eq_true (Nat.mod_lt p (by decide)), Bool.true_and]
    by_cases hjb : a.toNat % 256 ≤ p % 256
    · have second : (if p / 256 = 0 then (0 : U256) else
          (if a.toNat / 256 ≤ p / 256 - 1 then xw.getD (p / 256 - 1 - a.toNat / 256) 0 else 0) >>>
            (256 - a.toNat % 256)).toNat.testBit (p % 256) = false := by
        split
        · rw [toNat_zero, Nat.zero_testBit]
        · rw [BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]
          exact testBit_word _ (by omega)
      rw [second, Bool.or_false, decide_eq_true hjb, Bool.true_and]
      by_cases hL : a.toNat / 256 ≤ p / 256
      · rw [ite_eq_left hL, testBit_getD xw (p / 256 - a.toNat / 256) (p % 256 - a.toNat % 256)
          (by omega), decide_eq_true (show p ≥ a.toNat by omega), Bool.true_and]
        congr 1
        omega
      · rw [ite_eq_right hL, toNat_zero, Nat.zero_testBit,
          decide_eq_false (show ¬p ≥ a.toNat by omega), Bool.false_and]
    · rw [decide_eq_false hjb, Bool.false_and, Bool.false_or]
      by_cases hp : a.toNat ≤ p
      · rw [ite_eq_right (show ¬p / 256 = 0 by omega),
          ite_eq_left (show a.toNat / 256 ≤ p / 256 - 1 by omega), BitVec.toNat_ushiftRight,
          Nat.testBit_shiftRight, testBit_getD xw (p / 256 - 1 - a.toNat / 256)
            (256 - a.toNat % 256 + p % 256) (by omega), decide_eq_true hp, Bool.true_and]
        congr 1
        omega
      · rw [decide_eq_false hp, Bool.false_and]
        split
        · rw [toNat_zero, Nat.zero_testBit]
        · rw [ite_eq_right (show ¬a.toNat / 256 ≤ p / 256 - 1 by omega),
            BitVec.toNat_ushiftRight, toNat_zero, Nat.zero_shiftRight, Nat.zero_testBit]
  · rw [ite_eq_right hi, decide_eq_false (show ¬p < 256 * n by omega), Bool.false_and,
      toNat_zero, Nat.zero_testBit]

/-- The limbs of a right shift make the number shifted. -/
theorem low_shr {xw : List U256} {n : Nat} (len : xw.length = n) (a : U256) :
    low ((List.range n).map (limb false xw a)) = low xw >>> a.toNat := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [testBit_low, getD_range_map, Nat.testBit_shiftRight]
  by_cases hi : p / 256 < n
  · rw [ite_eq_left hi]
    simp only [limb, moved, Bool.false_eq_true, ite_false, BitVec.toNat_or,
      BitVec.toNat_ushiftRight, Nat.testBit_or, Nat.testBit_shiftRight]
    by_cases low' : a.toNat % 256 + p % 256 < 256
    · have second : (if p / 256 + 1 = xw.length then (0 : U256) else
          if 256 - a.toNat % 256 < 256 then
            xw.getD (p / 256 + 1 + a.toNat / 256) 0 <<< (256 - a.toNat % 256)
          else 0).toNat.testBit (p % 256) = false := by
        split
        · rw [toNat_zero, Nat.zero_testBit]
        · split
          · rw [BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
              decide_eq_false (show ¬p % 256 ≥ 256 - a.toNat % 256 by omega), Bool.false_and,
              Bool.and_false]
          · rw [toNat_zero, Nat.zero_testBit]
      rw [second, Bool.or_false, testBit_getD xw (p / 256 + a.toNat / 256)
        (a.toNat % 256 + p % 256) low']
      congr 1
      omega
    · rw [testBit_word _ (by omega), Bool.false_or]
      by_cases top : p / 256 + 1 = xw.length
      · rw [ite_eq_left top, toNat_zero, Nat.zero_testBit, testBit_low,
          getD_beyond xw 0 (show xw.length ≤ (a.toNat + p) / 256 by omega), toNat_zero,
          Nat.zero_testBit]
      · rw [ite_eq_right top, ite_eq_left (show 256 - a.toNat % 256 < 256 by omega),
          BitVec.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
          decide_eq_true (Nat.mod_lt p (by decide)),
          decide_eq_true (show p % 256 ≥ 256 - a.toNat % 256 by omega), Bool.true_and,
          Bool.true_and, testBit_getD xw (p / 256 + 1 + a.toNat / 256)
            (p % 256 - (256 - a.toNat % 256)) (by omega)]
        congr 1
        omega
  · rw [ite_eq_right hi, toNat_zero, Nat.zero_testBit]
    have lt := low_lt xw
    rw [len] at lt
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt
      (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-! ## The words of `shift` -/

/-- The distance in limbs, the bits, and `256` less the bits. -/
theorem limbs_toNat (a : U256) :
    (Ir.Op2.eval .shr (BitVec.ofNat 256 8) a).toNat = a.toNat / 256 := by
  simp only [Ir.Op2.eval, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem bits_toNat (a : U256) :
    (Ir.Op2.eval .and a (BitVec.ofNat 256 255)).toNat = a.toNat % 256 := by
  simp only [Ir.Op2.eval, BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 8

theorem back_toNat {b : U256} {n : Nat} (hb : b.toNat = n % 256) :
    (Ir.Op2.eval .sub (BitVec.ofNat 256 256) b).toNat = 256 - n % 256 := by
  simp only [Ir.Op2.eval, BitVec.toNat_sub, hb]
  have : n % 256 < 256 := Nat.mod_lt _ (by decide)
  rw [show (BitVec.ofNat 256 256).toNat = 256 from rfl]
  omega

/-- The distance of whole limbs compared with `d`, which `lit d` holds
exactly when `d < 2 ^ 256`. -/
theorem at_value (a : U256) {d : Nat} (hd : d < 2 ^ 256) :
    Ir.Op2.eval .eq (Ir.Op2.eval .shr (BitVec.ofNat 256 8) a) (BitVec.ofNat 256 d) =
      Ir.ofBool (decide (a.toNat / 256 = d)) := by
  simp only [Ir.Op2.eval]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_eq,
    BitVec.toNat_ofNat d 256, Nat.mod_eq_of_lt hd, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show (BitVec.ofNat 256 8).toNat = 8 from rfl]

section
variable {c : Ir.Context} {ρ : Ir.Vars} {bs : Bindings} {g : Lowering}

/-- Leaves of a list of words given by index. -/
theorem MeansAll.at {es : List Ir.Expr} {n : Nat} {W : Nat → U256}
    (h : MeansAll c ρ bs g es ((List.range n).map W)) {i : Nat} (hi : i < n) :
    Means c ρ bs g (es.getD i (lit 0)) (W i) :=
  Means.of_eq (MeansAll.getD h (Means.lit 0) i) (by rw [getD_range_map, ite_eq_left hi])

theorem MeansAll.limb {es : List Ir.Expr} {ws : List U256} (h : MeansAll c ρ bs g es ws)
    (i : Nat) : Means c ρ bs g (es.getD i (lit 0)) (ws.getD i 0) :=
  MeansAll.getD h (Means.lit 0) i

end

/-- Shifts by `bits` and by `back`. -/
theorem shl_bits (a v : U256) :
    Ir.Op2.eval .shl (Ir.Op2.eval .and a (BitVec.ofNat 256 255)) v = v <<< (a.toNat % 256) := by
  show (if (Ir.Op2.eval .and a (BitVec.ofNat 256 255)).toNat < 256 then
    v <<< (Ir.Op2.eval .and a (BitVec.ofNat 256 255)).toNat else 0) = _
  rw [bits_toNat, ite_eq_left (Nat.mod_lt _ (by decide))]

theorem shr_bits (a v : U256) :
    Ir.Op2.eval .shr (Ir.Op2.eval .and a (BitVec.ofNat 256 255)) v = v >>> (a.toNat % 256) := by
  show v >>> (Ir.Op2.eval .and a (BitVec.ofNat 256 255)).toNat = _
  rw [bits_toNat]

theorem shr_back (a v : U256) :
    Ir.Op2.eval .shr
        (Ir.Op2.eval .sub (BitVec.ofNat 256 256) (Ir.Op2.eval .and a (BitVec.ofNat 256 255))) v =
      v >>> (256 - a.toNat % 256) := by
  show v >>> (Ir.Op2.eval .sub (BitVec.ofNat 256 256)
    (Ir.Op2.eval .and a (BitVec.ofNat 256 255))).toNat = _
  rw [back_toNat (bits_toNat a)]

theorem shl_back (a v : U256) :
    Ir.Op2.eval .shl
        (Ir.Op2.eval .sub (BitVec.ofNat 256 256) (Ir.Op2.eval .and a (BitVec.ofNat 256 255))) v =
      if 256 - a.toNat % 256 < 256 then v <<< (256 - a.toNat % 256) else 0 := by
  show (if (Ir.Op2.eval .sub (BitVec.ofNat 256 256)
      (Ir.Op2.eval .and a (BitVec.ofNat 256 255))).toNat < 256 then
    v <<< (Ir.Op2.eval .sub (BitVec.ofNat 256 256)
      (Ir.Op2.eval .and a (BitVec.ofNat 256 255))).toNat else 0) = _
  rw [back_toNat (bits_toNat a)]

section
variable {c : Ir.Context} {ρ : Ir.Vars}

/-- The names `shift` makes are the limbs `limb` gives. -/
theorem shift_means {left : Bool} {xs : List Ir.Expr} {amount : Ir.Expr} {xw : List U256}
    {a : U256} {bs bs' : Bindings} {g g' : Lowering} {rs : List Ir.Expr}
    (ran : Ran (shift left xs amount) bs g rs bs' g') (mx : MeansAll c ρ bs g xs xw)
    (ma : Means c ρ bs g amount a) (count : xs.length ≤ 2 ^ 256) :
    Grew bs g bs' g' ∧ MeansAll c ρ bs' g' rs ((List.range xs.length).map (limb left xw a)) := by
  unfold shift at ran
  obtain ⟨xsN, bs₁, g₁, h₁, ran⟩ := Ran.bind ran
  obtain ⟨grew₁, mx₁⟩ := mapM_name_means xs h₁ mx
  obtain ⟨am, bs₂, g₂, h₂, ran⟩ := Ran.bind ran
  obtain ⟨grew₂, ma₂⟩ := name_means h₂ (ma.grow grew₁)
  obtain ⟨lm, bs₃, g₃, h₃, ran⟩ := Ran.bind ran
  obtain ⟨grew₃, ml₃⟩ := name_means h₃ (Means.bin (Means.lit 8) ma₂)
  obtain ⟨bt, bs₄, g₄, h₄, ran⟩ := Ran.bind ran
  obtain ⟨grew₄, mb₄⟩ := name_means h₄ (Means.bin (ma₂.grow grew₃) (Means.lit 255))
  obtain ⟨bk, bs₅, g₅, h₅, ran⟩ := Ran.bind ran
  obtain ⟨grew₅, mk₅⟩ := name_means h₅ (Means.bin (Means.lit 256) mb₄)
  obtain ⟨at', bs₆, g₆, h₆, ran⟩ := Ran.bind ran
  have len : xs.length = xw.length := MeansAll.length mx
  have grew₂₆ := grew₂.trans (grew₃.trans (grew₄.trans grew₅))
  obtain ⟨grew₆, mat⟩ := mapM_means _ (fun d => Ir.ofBool (decide (a.toNat / 256 = d))) _
    (fun d hd => Means.of_eq (Means.bin (ml₃.grow (grew₄.trans grew₅)) (Means.lit d))
      (at_value a (Nat.lt_of_lt_of_le (List.mem_range.1 hd) count))) h₆
  obtain ⟨mv, bs₇, g₇, h₇, ran⟩ := Ran.bind ran
  have mx₆ := mx₁.grow (grew₂₆.trans grew₆)
  have movedAll : Grew bs₆ g₆ bs₇ g₇ ∧ MeansAll c ρ bs₇ g₇ mv
      ((List.range xs.length).map (moved left xw (a.toNat / 256))) := by
    refine mapM_means _ _ _ ?_ h₇
    intro i hi
    have hi' := List.mem_range.1 hi
    cases left with
    | true =>
      rw [ite_eq_left rfl, List.map_map]
      refine Means.of_eq (MeansAll.anyOf (MeansAll.ofMap
        (W := fun d => Ir.ofBool (decide (a.toNat / 256 = d)) * xw.getD (i - d) 0) ?_)) ?_
      · intro d hd
        exact Means.bin (MeansAll.at mat (by have := List.mem_range.1 hd; omega))
          (MeansAll.limb mx₆ (i - d))
      · refine (select_fold _ (fun d => xw.getD (i - d) 0) (i + 1)).trans ?_
        simp only [moved, ite_true, Nat.lt_succ_iff]
    | false =>
      rw [ite_eq_right Bool.false_ne_true, List.map_map]
      refine Means.of_eq (MeansAll.anyOf (MeansAll.ofMap
        (W := fun d => Ir.ofBool (decide (a.toNat / 256 = d)) * xw.getD (i + d) 0) ?_)) ?_
      · intro d hd
        exact Means.bin (MeansAll.at mat (by have := List.mem_range.1 hd; omega))
          (MeansAll.limb mx₆ (i + d))
      · refine (select_fold _ (fun d => xw.getD (i + d) 0) (xs.length - i)).trans ?_
        simp only [moved, Bool.false_eq_true, ite_false]
        by_cases near : a.toNat / 256 < xs.length - i
        · rw [ite_eq_left near]
        · rw [ite_eq_right near, getD_beyond xw 0 (by omega)]
  obtain ⟨grew₇, mmv⟩ := movedAll
  have mb₇ := mb₄.grow (grew₅.trans (grew₆.trans grew₇))
  have mk₇ := mk₅.grow (grew₆.trans grew₇)
  have limbsAll : Grew bs₇ g₇ bs' g' ∧
      MeansAll c ρ bs' g' rs ((List.range xs.length).map (limb left xw a)) := by
    cases left with
    | true =>
      simp only [ite_true] at ran
      refine mapM_means _ _ _ ?_ ran
      intro i hi
      have hi' := List.mem_range.1 hi
      have below : Means c ρ bs₇ g₇
          (if i = 0 then lit 0 else .bin .shr bk (mv.getD (i - 1) (lit 0)))
          (if i = 0 then 0 else Ir.Op2.eval .shr
            (Ir.Op2.eval .sub (BitVec.ofNat 256 256) (Ir.Op2.eval .and a (BitVec.ofNat 256 255)))
            (moved true xw (a.toNat / 256) (i - 1))) := by
        by_cases h0 : i = 0
        · rw [ite_eq_left h0, ite_eq_left h0]
          exact Means.lit 0
        · rw [ite_eq_right h0, ite_eq_right h0]
          exact Means.bin mk₇ (MeansAll.at mmv (by omega))
      refine Means.of_eq (Means.bin (Means.bin mb₇ (MeansAll.at mmv hi')) below) ?_
      rw [shl_bits, shr_back]
      rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at ran
      refine mapM_means _ _ _ ?_ ran
      intro i hi
      have hi' := List.mem_range.1 hi
      have above : Means c ρ bs₇ g₇
          (if i + 1 = xs.length then lit 0 else .bin .shl bk (mv.getD (i + 1) (lit 0)))
          (if i + 1 = xs.length then 0 else Ir.Op2.eval .shl
            (Ir.Op2.eval .sub (BitVec.ofNat 256 256) (Ir.Op2.eval .and a (BitVec.ofNat 256 255)))
            (moved false xw (a.toNat / 256) (i + 1))) := by
        by_cases top : i + 1 = xs.length
        · rw [ite_eq_left top, ite_eq_left top]
          exact Means.lit 0
        · rw [ite_eq_right top, ite_eq_right top]
          exact Means.bin mk₇ (MeansAll.at mmv (by omega))
      refine Means.of_eq (Means.bin (Means.bin mb₇ (MeansAll.at mmv hi')) above) ?_
      rw [shr_bits, shl_back, len]
      rfl
  obtain ⟨grew₈, mr⟩ := limbsAll
  exact ⟨grew₁.trans (grew₂₆.trans (grew₆.trans (grew₇.trans grew₈))), mr⟩

end

/-- What uses limbs, the least significant first, reversed. -/
theorem continues_reverse {use : Use} {g g' : Lowering} {code : Ir.Code} {c : Ir.Context}
    {s : Ir.Scope} {m : Ir.Machine} {P : List U256 → Prop}
    (h : Continues (fun r : List Ir.Expr => use r.reverse) (fun r => r.reverse) g g' code c s m P) :
    Continues use id g g' code c s m P := by
  obtain ⟨a, g₁, k, g₂, ρ, grows₁, built, grows₂, reads, agree, holds, runs⟩ := h
  exact ⟨a.reverse, g₁, k, g₂, ρ, grows₁, built, grows₂, reads, agree, holds, runs⟩

section
variable {k : Nat} (x : (Ty.wide k).denote) (y : Ty.u256.denote) {xs ys : List Ir.Expr}
  {use : Use} {g g' : Lowering} {code : Ir.Code} (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)

/-- The code of a shift continues with the limbs `limb` gives. -/
theorem shift_continues {left : Bool}
    (built : (do (shift left xs.reverse (← oneWord "a shift" ys)).code fun r => use r.reverse :
      LowerM Ir.Code).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode .u256 y) (count : k + 2 ≤ 2 ^ 256) :
    Continues use id g g' code c s m
      (· = ((List.range (k + 2)).map
        (limb left (xs.map (·.eval c s.vars)).reverse y)).reverse) := by
  rcases ys with _ | ⟨e, _ | ⟨e', ys⟩⟩
  · cases hy
  · have he : e.eval c s.vars = y := (List.cons.inj hy).1.trans (BitVec.setWidth_eq y)
    obtain ⟨a, g₁, ha, built⟩ := bind_ok built
    obtain ⟨hae, hg⟩ := pure_ok (a := e) ha
    rw [hae, hg] at built
    refine continues_reverse (code_continues built ?_)
    intro rs bs g₁ ran
    obtain ⟨mx, lx, -⟩ := wide_means rx hx
    obtain ⟨grew, mr⟩ := shift_means ran mx ⟨ry e (.head _), he⟩ (by rw [lx]; exact count)
    rw [lx] at mr
    exact ⟨grew, _, MeansAll.reverse mr, rfl⟩
  · cases (List.cons.inj hy).2

end

end Omegyu.Compile.Wide.Shift

namespace Omegyu.Compile.Wide

section
variable {k : Nat} (x : (Ty.wide k).denote) (y : Ty.u256.denote) {xs ys : List Ir.Expr}
  {use : Use} {g g' : Lowering} {code : Ir.Code} (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)

/-- Left shift: the limbs of `x <<< y`, zero from the width on. `count` keeps
the distances in limbs that the code compares with `lit d` below `2 ^ 256`. -/
theorem shl_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.shl (k := k)).eval x y = res)
    (built : (binOp (.shl (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode .u256 y) (count : k + 2 ≤ 2 ^ 256) :
    Lands use id g g' code c s m res := by
  rw [binOp] at built
  rw [WideOp.eval] at hres
  refine Lands.of_ok hres (Continues.weaken
    (Shift.shift_continues x y c s m (left := true) built rx ry hx hy count) ?_)
  intro ws hws
  obtain ⟨-, -, vx⟩ := wide_means (ρ := s.vars) rx hx
  refine hws.trans (encode_of_low (by simp) ?_)
  rw [Shift.low_shl, vx]
  split
  · rw [BitVec.toNat_shiftLeft]
  · next far =>
    rw [Nat.shiftLeft_eq, show y.toNat = (y.toNat - 256 * (k + 2)) + 256 * (k + 2) by omega,
      Nat.pow_add, ← Nat.mul_assoc, Nat.mul_mod_left]
    simp

/-- Right shift: the limbs of `x >>> y`. -/
theorem shr_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.shr (k := k)).eval x y = res)
    (built : (binOp (.shr (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode .u256 y) (count : k + 2 ≤ 2 ^ 256) :
    Lands use id g g' code c s m res := by
  rw [binOp] at built
  rw [WideOp.eval] at hres
  refine Lands.of_ok hres (Continues.weaken
    (Shift.shift_continues x y c s m (left := false) built rx ry hx hy count) ?_)
  intro ws hws
  obtain ⟨-, lx, vx⟩ := wide_means (ρ := s.vars) rx hx
  refine hws.trans (encode_of_low (by simp) ?_)
  rw [Shift.low_shr (by simpa using lx), vx, BitVec.toNat_ushiftRight]

end

end Omegyu.Compile.Wide
