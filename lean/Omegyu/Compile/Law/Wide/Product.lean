import Omegyu.Compile.Law.Wide.Add

/-!
# Products of wide integers

The laws of `binOp .mul` and `binOp .wrapMul`: `multiply` on the limbs, the
least significant first, then `ending`.

A product of words gives its low word by `mul` and its high word from the
product modulo `2 ^ 256 - 1` (`high_word`): with `P = 2 ^ 256 * H + L`,
`P ≡ H + L` modulo `2 ^ 256 - 1`, and `H ≤ 2 ^ 256 - 2`.

The first loop of `multiply` keeps `Inv`: after the products of `x_i'`,
`i' < i`, and of `x_i` with `y_j'`, `j' < j`,

  `∑ c, 2 ^ (256 * c) * ∑ terms[c] + 2 ^ (256 * n) * D = fall i j`

where `fall i j` is those products, weighed, and `D` what fell past the
width: products of limbs at or above column `n`, and high words of products
at column `n - 1`.  Checked, the overflow words are all zero exactly when
`D` is.  Column `c` holds at most two terms a row (`bound`).

`column` adds a column's terms to the carry in, counting its carries out:
`word + 2 ^ 256 * carries = carry in + ∑ terms`, exact while the count stays
below `2 ^ 256`; at most `2 * n - 1` terms make the premise
`2 * (k + 2) ≤ 2 ^ 256`.  The second loop then gives limbs `r` with
`low r + 2 ^ (256 * n) * carry = ∑ c, 2 ^ (256 * c) * ∑ terms[c]`, so that
`low r + 2 ^ (256 * n) * (carry + D) = x * y` (`multiply_means`).
-/
namespace Omegyu.Compile.Wide.Product

/-- The high word from the product modulo `2 ^ 256` and modulo `2 ^ 256 - 1`,
which differ by the high word modulo `2 ^ 256 - 1`. -/
theorem high_nat (H Lo : Nat) (hH : H ≤ 2 ^ 256 - 2) (hL : Lo < 2 ^ 256) :
    (2 ^ 256 - (if (H + Lo) % (2 ^ 256 - 1) < Lo then 1 else 0) +
      (2 ^ 256 - Lo + (H + Lo) % (2 ^ 256 - 1)) % 2 ^ 256) % 2 ^ 256 = H := by
  have mm : (H + Lo) % (2 ^ 256 - 1) = H + Lo ∧ H + Lo < 2 ^ 256 - 1 ∨
      (H + Lo) % (2 ^ 256 - 1) = H + Lo - (2 ^ 256 - 1) ∧ 2 ^ 256 - 1 ≤ H + Lo := by
    by_cases lt : H + Lo < 2 ^ 256 - 1
    · exact .inl ⟨Nat.mod_eq_of_lt lt, lt⟩
    · refine .inr ⟨?_, Nat.le_of_not_lt lt⟩
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt lt), Nat.mod_eq_of_lt (by omega)]
  rcases mm with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> split <;> omega

theorem ones_toNat : (~~~(0 : U256)).toNat = 2 ^ 256 - 1 := by
  rw [BitVec.toNat_not]; rfl

/-- The high word of a product of words, as `product` computes it. -/
theorem high_word (u v : U256) :
    (Ir.Op2.eval .sub (Ir.Op2.eval .sub (Ir.Op3.eval .mulmod u v (~~~0)) (u * v))
      (Ir.Op2.eval .lt (Ir.Op3.eval .mulmod u v (~~~0)) (u * v))).toNat =
      u.toNat * v.toNat / 2 ^ 256 := by
  have hP : u.toNat * v.toNat ≤ (2 ^ 256 - 1) * (2 ^ 256 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt u.isLt) (Nat.le_sub_one_of_lt v.isLt)
  have split := Nat.div_add_mod (u.toNat * v.toNat) (2 ^ 256)
  generalize u.toNat * v.toNat / 2 ^ 256 = H at split
  have hL := Nat.mod_lt (u.toNat * v.toNat) (Nat.two_pow_pos 256)
  generalize hLo : u.toNat * v.toNat % 2 ^ 256 = Lo at split hL
  have hH : H ≤ 2 ^ 256 - 2 := by omega
  have mm : (Ir.Op3.eval .mulmod u v (~~~0)).toNat = (H + Lo) % (2 ^ 256 - 1) := by
    have ne : (~~~(0 : U256)) ≠ 0 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [ones_toNat] at this
      exact absurd this (by decide)
    simp only [Ir.Op3.eval, ne, ite_false, BitVec.toNat_ofNat, ones_toNat]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)), ← split,
      show 2 ^ 256 * H + Lo = H + Lo + (2 ^ 256 - 1) * H by omega, Nat.add_mul_mod_self_left]
  have lo : (u * v).toNat = Lo := by rw [BitVec.toNat_mul, hLo]
  simp only [Ir.Op2.eval, BitVec.toNat_sub, ofBool_toNat, decide_eq_true_eq, BitVec.lt_def, mm,
    lo]
  exact high_nat H Lo hH hL

section
variable {c : Ir.Context} {ρ : Ir.Vars}

/-- `product` gives the low word of a product and, when asked, the high. -/
theorem product_means {a b : Ir.Expr} {u v : U256} {high : Bool} {bs bs' : Bindings}
    {g g' : Lowering} {lo hi : Ir.Expr} (h : Ran (product a b high) bs g (lo, hi) bs' g')
    (ha : Means c ρ bs g a u) (hb : Means c ρ bs g b v) :
    Grew bs g bs' g' ∧ ∃ l t, Means c ρ bs' g' lo l ∧ Means c ρ bs' g' hi t ∧
      l.toNat = u.toNat * v.toNat % 2 ^ 256 ∧
      (high = true → t.toNat = u.toNat * v.toNat / 2 ^ 256) := by
  unfold product at h
  obtain ⟨lo', bs₁, g₁, hlo, h⟩ := Ran.bind h
  obtain ⟨grew₁, mlo⟩ := name_means hlo (Means.bin (op := .mul) ha hb)
  have lo_nat : (Ir.Op2.eval .mul u v).toNat = u.toNat * v.toNat % 2 ^ 256 := by
    simp only [Ir.Op2.eval, BitVec.toNat_mul]
  split at h
  · next nh =>
    obtain ⟨heq, rfl, rfl⟩ := Ran.pure h
    cases heq
    refine ⟨grew₁, _, _, mlo, Means.lit 0, lo_nat, fun hh => ?_⟩
    simp [hh] at nh
  · obtain ⟨mm, bs₂, g₂, hmm, h⟩ := Ran.bind h
    obtain ⟨grew₂, mmm⟩ := name_means hmm (Means.tern (op := .mulmod) (ha.grow grew₁)
      (hb.grow grew₁) (Means.word (~~~0)))
    obtain ⟨hi', bs₃, g₃, hhi, h⟩ := Ran.bind h
    obtain ⟨grew₃, mhi⟩ := name_means hhi (Means.bin (op := .sub)
      (Means.bin (op := .sub) mmm (mlo.grow grew₂)) (Means.bin (op := .lt) mmm (mlo.grow grew₂)))
    obtain ⟨heq, rfl, rfl⟩ := Ran.pure h
    cases heq
    refine ⟨grew₁.trans (grew₂.trans grew₃), _, _, (mlo.grow grew₂).grow grew₃, mhi, lo_nat,
      fun _ => ?_⟩
    exact high_word u v

theorem zero_add_word (w : U256) : 0 + w = w := BitVec.eq_of_toNat_eq (by simp)

/-- The sum of the numbers of words. -/
def total (ws : List U256) : Nat := (ws.map BitVec.toNat).sum

theorem total_cons (w : U256) (ws : List U256) : total (w :: ws) = w.toNat + total ws := by
  simp [total]

/-- `column` adds words to a column's word, counting the carries out of it,
while the count stays below `2 ^ 256`. -/
theorem column_means : (ts : List Ir.Expr) → (acc carries : Ir.Expr) → {tv : List U256} →
    {a k : U256} → {bs bs' : Bindings} → {g g' : Lowering} → {out cs : Ir.Expr} →
    Ran (column acc carries ts) bs g (out, cs) bs' g' → Means c ρ bs g acc a →
    Means c ρ bs g carries k → MeansAll c ρ bs g ts tv → k.toNat + ts.length < 2 ^ 256 →
    Grew bs g bs' g' ∧ ∃ o co, Means c ρ bs' g' out o ∧ Means c ρ bs' g' cs co ∧
      o.toNat + 2 ^ 256 * co.toNat = a.toNat + 2 ^ 256 * k.toNat + total tv ∧
      co.toNat ≤ k.toNat + ts.length
  | [], acc, carries, tv, a, k, bs, bs', g, g', out, cs, h, ma, mk, mt, _ => by
    rw [Wide.column] at h
    obtain ⟨heq, rfl, rfl⟩ := Ran.pure h
    cases heq
    cases tv with
    | cons => cases mt.length
    | nil => exact ⟨Grew.refl _ _, a, k, ma, mk, by simp [total], by simp⟩
  | t :: ts, acc, carries, tv, a, k, bs, bs', g, g', out, cs, h, ma, mk, mt, bound => by
    cases tv with
    | nil => cases mt.length
    | cons tw tv =>
    rw [MeansAll.cons] at mt
    rw [Wide.column] at h
    split at h
    · next z =>
      have a0 := Means.isZero z ma
      obtain ⟨grew, o, co, mo, mco, sum', le⟩ :=
        column_means ts t carries h mt.1 mk mt.2 (by simp at bound; omega)
      refine ⟨grew, o, co, mo, mco, ?_, by simp; omega⟩
      rw [sum', total_cons, a0, toNat_zero]
      omega
    · obtain ⟨sv, bs₁, g₁, hs, h⟩ := Ran.bind h
      obtain ⟨grew₁, ms⟩ := name_means hs (Means.bin (op := .add) ma mt.1)
      obtain ⟨nk, bs₂, g₂, hnk, h⟩ := Ran.bind h
      have mcarry := Means.bin (op := .lt) ms (ma.grow grew₁)
      have mnew : Means c ρ bs₁ g₁ (if isZero carries = true then Ir.Expr.bin .lt sv acc
          else .bin .add carries (.bin .lt sv acc))
          (k + Ir.Op2.eval .lt (Ir.Op2.eval .add a tw) a) := by
        split
        · next zk =>
          rw [Means.isZero zk mk, zero_add_word]
          exact mcarry
        · exact Means.bin (op := .add) (mk.grow grew₁) mcarry
      obtain ⟨grew₂, mnk⟩ := name_means hnk mnew
      have bitv : Ir.Op2.eval .lt (Ir.Op2.eval .add a tw) a =
          Ir.ofBool (decide ((a + tw).toNat < a.toNat)) := by
        simp only [Ir.Op2.eval, BitVec.lt_def]
      have bit := carry_first a tw
      have b1 := ofBool_le (decide ((a + tw).toNat < a.toNat))
      rw [bitv] at mnk
      simp only [List.length_cons] at bound
      have knew : (k + Ir.ofBool (decide ((a + tw).toNat < a.toNat))).toNat =
          k.toNat + (Ir.ofBool (decide ((a + tw).toNat < a.toNat))).toNat := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨grew₃, o, co, mo, mco, sum', le⟩ := column_means ts sv nk h (ms.grow grew₂) mnk
        (mt.2.grow (grew₁.trans grew₂)) (by omega)
      refine ⟨grew₁.trans (grew₂.trans grew₃), o, co, mo, mco, ?_, by simp; omega⟩
      rw [sum', total_cons, knew]
      simp only [Ir.Op2.eval] at bit ⊢
      omega

end

/-! ## Numbers of limbs and columns -/

/-- `∑ c < n, 2 ^ (256 * c) * f c`: columns of a product, weighed. -/
def weigh (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => weigh f n + 2 ^ (256 * n) * f n

theorem weigh_congr {f f' : Nat → Nat} : (n : Nat) → (∀ c, c < n → f c = f' c) →
    weigh f n = weigh f' n
  | 0, _ => rfl
  | n + 1, h => by
    rw [weigh, weigh, weigh_congr n fun c hc => h c (Nat.lt_succ_of_lt hc),
      h n (Nat.lt_succ_self n)]

/-- Adding to one column adds to the weighed columns. -/
theorem weigh_bump {f f' : Nat → Nat} {i v : Nat}
    (h : ∀ c, f' c = if c = i then f c + v else f c) :
    (n : Nat) → i < n → weigh f' n = weigh f n + 2 ^ (256 * i) * v
  | 0, lt => absurd lt (Nat.not_lt_zero _)
  | n + 1, lt => by
    rw [weigh, weigh, h n]
    by_cases hn : n = i
    · subst hn
      rw [ite_eq_left rfl, weigh_congr n fun c hc => by rw [h c, ite_eq_right (Nat.ne_of_lt hc)],
        Nat.mul_add]
      omega
    · rw [ite_eq_right hn, weigh_bump h n (by omega)]
      omega

theorem low_take_succ : (l : List U256) → (j : Nat) →
    low (l.take (j + 1)) = low (l.take j) + 2 ^ (256 * j) * (l.getD j 0).toNat
  | [], _ => by simp [low]
  | w :: l, 0 => by simp [low]
  | w :: l, j + 1 => by
    rw [List.take_succ_cons, List.take_succ_cons, low, low, low_take_succ l j, List.getD_cons_succ,
      Nat.mul_add, Nat.add_assoc, pow_succ_width]
    simp only [Nat.mul_assoc, Nat.mul_comm]

theorem low_append_single : (l : List U256) → (w : U256) →
    low (l ++ [w]) = low l + 2 ^ (256 * l.length) * w.toNat
  | [], w => by simp [low]
  | v :: l, w => by
    rw [List.cons_append, low, low, low_append_single l w, List.length_cons, Nat.mul_add,
      pow_succ_width, Nat.add_assoc]
    simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- The products of limbs of `x` below `i`, and of limb `i` with the limbs
of `y` below `j`: what the first loop of `multiply` has added up. -/
def fall (xw yw : List U256) (i j : Nat) : Nat :=
  low (xw.take i) * low yw + (xw.getD i 0).toNat * 2 ^ (256 * i) * low (yw.take j)

theorem fall_succ (xw yw : List U256) (i j : Nat) :
    fall xw yw i (j + 1) =
      fall xw yw i j + 2 ^ (256 * (i + j)) * ((xw.getD i 0).toNat * (yw.getD j 0).toNat) := by
  rw [fall, fall, low_take_succ, Nat.mul_add, Nat.mul_add 256 i j, Nat.pow_add, Nat.add_assoc]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem fall_row (xw yw : List U256) (i : Nat) :
    fall xw yw i yw.length = fall xw yw (i + 1) 0 := by
  rw [fall, fall, low_take_succ, List.take_length, List.take_zero, low, Nat.mul_zero,
    Nat.add_zero, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_comm]

theorem fall_zero (xw yw : List U256) : fall xw yw 0 0 = 0 := by
  simp [fall, low]

theorem fall_all (xw yw : List U256) : fall xw yw xw.length 0 = low xw * low yw := by
  simp [fall, low]

/-! ## Columns of terms -/

/-- A column of terms; none past the end. -/
def col (terms : Array (List Ir.Expr)) (c : Nat) : List Ir.Expr := terms[c]?.getD []

theorem col_get (terms : Array (List Ir.Expr)) (c : Nat) : terms[c]! = col terms c := by
  rw [getElem!_def, col]
  cases terms[c]? <;> rfl

theorem col_modify (terms : Array (List Ir.Expr)) {i : Nat} (lt : i < terms.size)
    (e : Ir.Expr) (c : Nat) :
    col (terms.modify i (· ++ [e])) c = if c = i then col terms c ++ [e] else col terms c := by
  rw [col, col, Array.getElem?_modify]
  by_cases h : c = i
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, Array.getElem?_eq_getElem lt]
    rfl
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h]

theorem col_replicate (n c : Nat) : col (Array.replicate n []) c = [] := by
  rw [col, Array.getElem?_replicate]
  split <;> rfl

/-- The sum of a column's words. -/
def sumv (cx : Ir.Context) (ρ : Ir.Vars) (l : List Ir.Expr) : Nat := total (l.map (·.eval cx ρ))

theorem sumv_append (cx : Ir.Context) (ρ : Ir.Vars) (l : List Ir.Expr) (e : Ir.Expr) :
    sumv cx ρ (l ++ [e]) = sumv cx ρ l + (e.eval cx ρ).toNat := by
  simp [sumv, total]

/-- A bound on the terms of a column after the products of limbs `x_i'`,
`i' < i`, and of `x_i` with `y_j'`, `j' < j`: rows before c each contribute up to two
terms. Row c contributes at most one low word, and later rows none. -/
def bound (i j c : Nat) : Nat :=
  2 * min i c + (if c < i then 1 else 0) +
    (if i ≤ c ∧ c < i + j then 1 else 0) + (if i < c ∧ c ≤ i + j then 1 else 0)

theorem bound_mono (i j c : Nat) : bound i j c ≤ bound i (j + 1) c := by
  unfold bound
  repeat' first | omega | split

theorem bound_lo (i j : Nat) : bound i j (i + j) + 1 ≤ bound i (j + 1) (i + j) := by
  unfold bound
  repeat' first | omega | split

theorem bound_hi (i j : Nat) : bound i j (i + j + 1) + 1 ≤ bound i (j + 1) (i + j + 1) := by
  unfold bound
  repeat' first | omega | split

theorem bound_row (i j c : Nat) : bound i j c ≤ bound (i + 1) 0 c := by
  unfold bound
  repeat' first | omega | split

theorem bound_end (n c : Nat) : bound n 0 c ≤ 2 * c + 1 := by
  unfold bound
  repeat' first | omega | split

/-! ## Arithmetic of a step -/

theorem weigh_zero : (n : Nat) → weigh (fun _ => 0) n = 0
  | 0 => rfl
  | n + 1 => by rw [weigh, weigh_zero n]; rfl

theorem over_pow (n m P : Nat) (h : n ≤ m) :
    2 ^ (256 * n) * (P * 2 ^ (256 * (m - n))) = 2 ^ (256 * m) * P := by
  rw [Nat.mul_left_comm, ← Nat.pow_add, ← Nat.mul_add, Nat.add_sub_cancel' h, Nat.mul_comm]

theorem eq_inside {wn wo W Q D F l t P : Nat} (hw : wn = wo + W * l + W * 2 ^ 256 * t)
    (hinv : wo + Q * D = F) (hlt : l + 2 ^ 256 * t = P) : wn + Q * D = F + W * P := by
  rw [← hlt, Nat.mul_add, ← Nat.mul_assoc, hw]
  omega

theorem eq_boundary {wn wo W Q D F l t P : Nat} (hw : wn = wo + W * l) (hQ : Q = W * 2 ^ 256)
    (hinv : wo + Q * D = F) (hlt : l + 2 ^ 256 * t = P) : wn + Q * (D + t) = F + W * P := by
  rw [← hlt, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, hw, hQ, ← hinv, hQ]
  omega

theorem eq_over {wo W Q D F E P : Nat} (hQE : Q * E = W * P) (hinv : wo + Q * D = F) :
    wo + Q * (D + E) = F + W * P := by
  rw [Nat.mul_add, hQE, ← hinv]
  omega

section
variable {cx : Ir.Context} {ρ : Ir.Vars}

theorem getD_means {bs : Bindings} {g : Lowering} : {es : List Ir.Expr} → {ws : List U256} →
    MeansAll cx ρ bs g es ws → (i : Nat) → Means cx ρ bs g (es.getD i (lit 0)) (ws.getD i 0)
  | [], [], _, _ => Means.lit 0
  | [], _ :: _, h, _ => absurd h.length (by simp)
  | _ :: _, [], h, _ => absurd h.length (by simp)
  | _ :: _, _ :: _, h, 0 => (MeansAll.cons.1 h).1
  | _ :: _, _ :: _, h, i + 1 => getD_means (MeansAll.cons.1 h).2 i

theorem sumv_grow {bs bs' : Bindings} {g g' : Lowering} {l : List Ir.Expr}
    (reads : ∀ e ∈ l, Reads g.nextVar e) (grew : Grew bs g bs' g') :
    sumv cx (after cx ρ bs') l = sumv cx (after cx ρ bs) l := by
  unfold sumv
  congr 1
  exact List.map_congr_left fun e he => (reads e he).eval cx (grew.after cx ρ)

theorem weigh_grow {bs bs' : Bindings} {g g' : Lowering} {terms : Array (List Ir.Expr)}
    (reads : ∀ c, ∀ e ∈ col terms c, Reads g.nextVar e) (grew : Grew bs g bs' g') (n : Nat) :
    weigh (fun c => sumv cx (after cx ρ bs') (col terms c)) n =
      weigh (fun c => sumv cx (after cx ρ bs) (col terms c)) n :=
  weigh_congr n fun c _ => sumv_grow (reads c) grew

theorem zero_grow {bs bs' : Bindings} {g g' : Lowering} {l : List Ir.Expr}
    (reads : ∀ e ∈ l, Reads g.nextVar e) (grew : Grew bs g bs' g') :
    (∀ e ∈ l, e.eval cx (after cx ρ bs') = 0) ↔ (∀ e ∈ l, e.eval cx (after cx ρ bs) = 0) := by
  constructor <;> intro h e he
  · rw [← (reads e he).eval cx (grew.after cx ρ)]
    exact h e he
  · rw [(reads e he).eval cx (grew.after cx ρ)]
    exact h e he

theorem both_zero (u v : U256) :
    Ir.Op1.eval .iszero (Ir.Op2.eval .or (Ir.Op1.eval .iszero u) (Ir.Op1.eval .iszero v)) = 0 ↔
      u.toNat * v.toNat = 0 := by
  have e : Ir.Op1.eval .iszero (Ir.Op2.eval .or (Ir.Op1.eval .iszero u) (Ir.Op1.eval .iszero v)) =
      Ir.ofBool !((u == 0) || (v == 0)) := by
    show Ir.Op1.eval .iszero (Ir.ofBool (u == 0) ||| Ir.ofBool (v == 0)) = _
    rw [ofBool_or, iszero_ofBool]
  rw [e, ofBool_eq_zero]
  simp only [Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq, Nat.mul_eq_zero, zero_iff]

/-- What the first loop of `multiply` keeps after the products of `x_i'`,
`i' < i`, and of `x_i` with `y_j'`, `j' < j`: the columns' terms and the
overflow words, both read where they are; the weighed columns, plus what
fell past the width as `D`, make the products so far; and the overflow words
are all zero exactly when `D` is. -/
def Inv (cx : Ir.Context) (ρ : Ir.Vars) (checked : Bool) (n : Nat) (xs ys : List Ir.Expr)
    (xw yw : List U256) (i j : Nat) (st : Array (List Ir.Expr) × List Ir.Expr) (bs : Bindings)
    (g : Lowering) : Prop :=
  MeansAll cx ρ bs g xs xw ∧ MeansAll cx ρ bs g ys yw ∧ st.1.size = n ∧
    (∀ c, ∀ e ∈ col st.1 c, Reads g.nextVar e) ∧ (∀ e ∈ st.2, Reads g.nextVar e) ∧
    (∀ c, (col st.1 c).length ≤ bound i j c) ∧
    ∃ D, weigh (fun c => sumv cx (after cx ρ bs) (col st.1 c)) n + 2 ^ (256 * n) * D =
        fall xw yw i j ∧
      (checked = true → ((∀ e ∈ st.2, e.eval cx (after cx ρ bs) = 0) ↔ D = 0))

/-! ## Adding a term to a column -/

theorem reads_modify {N i : Nat} {terms : Array (List Ir.Expr)} {e : Ir.Expr}
    (reads : ∀ c, ∀ e ∈ col terms c, Reads N e) (lt : i < terms.size) (he : Reads N e) :
    ∀ c, ∀ e' ∈ col (terms.modify i (· ++ [e])) c, Reads N e' := by
  intro c e' h'
  rw [col_modify terms lt] at h'
  split at h'
  · rcases List.mem_append.1 h' with h' | h'
    · exact reads c e' h'
    · rw [List.mem_singleton.1 h']
      exact he
  · exact reads c e' h'

theorem length_modify {i : Nat} {terms : Array (List Ir.Expr)} (lt : i < terms.size)
    (e : Ir.Expr) (c : Nat) :
    (col (terms.modify i (· ++ [e])) c).length =
      (col terms c).length + if c = i then 1 else 0 := by
  rw [col_modify terms lt]
  split <;> simp

theorem weigh_modify {bs : Bindings} {g : Lowering} {i n : Nat} {terms : Array (List Ir.Expr)}
    {e : Ir.Expr} {w : U256} (lt : i < n) (size : terms.size = n) (me : Means cx ρ bs g e w) :
    weigh (fun c => sumv cx (after cx ρ bs) (col (terms.modify i (· ++ [e])) c)) n =
      weigh (fun c => sumv cx (after cx ρ bs) (col terms c)) n + 2 ^ (256 * i) * w.toNat := by
  refine weigh_bump (fun c => ?_) n lt
  rw [col_modify terms (size ▸ lt)]
  split
  · rw [sumv_append, me.2]
  · rfl

/-! ## The steps of the first loop -/

section
variable {checked : Bool} {n : Nat} {xs ys : List Ir.Expr} {xw yw : List U256} {i j : Nat}
  {st : Array (List Ir.Expr) × List Ir.Expr} {bs : Bindings} {g : Lowering}

/-- A product with a limb that is the constant zero adds nothing. -/
theorem step_skip (inv : Inv cx ρ checked n xs ys xw yw i j st bs g)
    (zero : (xw.getD i 0).toNat * (yw.getD j 0).toNat = 0) :
    Inv cx ρ checked n xs ys xw yw i (j + 1) st bs g := by
  obtain ⟨mx, my, size, rc, ro, bd, D, eq, ov⟩ := inv
  refine ⟨mx, my, size, rc, ro, fun c => Nat.le_trans (bd c) (bound_mono i j c), D, ?_, ov⟩
  rw [fall_succ, zero, Nat.mul_zero, Nat.add_zero]
  exact eq

/-- A product past the width falls into `D`, and when checked, its limbs
both not zero is an overflow word. -/
theorem step_over (inv : Inv cx ρ checked n xs ys xw yw i j st bs g) (ge : n ≤ i + j) :
    Inv cx ρ checked n xs ys xw yw i (j + 1)
      (st.1, bothNonzero (xs.getD i (lit 0)) (ys.getD j (lit 0)) :: st.2) bs g := by
  obtain ⟨mx, my, size, rc, ro, bd, D, eq, ov⟩ := inv
  have mb : Means cx ρ bs g (bothNonzero (xs.getD i (lit 0)) (ys.getD j (lit 0)))
      (Ir.Op1.eval .iszero (Ir.Op2.eval .or (Ir.Op1.eval .iszero (xw.getD i 0))
        (Ir.Op1.eval .iszero (yw.getD j 0)))) :=
    Means.un (Means.bin (Means.un (getD_means mx i)) (Means.un (getD_means my j)))
  refine ⟨mx, my, size, rc, ?_, fun c => Nat.le_trans (bd c) (bound_mono i j c),
    D + (xw.getD i 0).toNat * (yw.getD j 0).toNat * 2 ^ (256 * (i + j - n)), ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact mb.1
    · exact ro e he
  · rw [fall_succ]
    exact eq_over (over_pow n (i + j) _ ge) eq
  · intro hc
    rw [List.forall_mem_cons, mb.2, both_zero, ov hc]
    have := Nat.two_pow_pos (256 * (i + j - n))
    constructor
    · rintro ⟨h1, h2⟩
      rw [h1, h2, Nat.zero_mul]
    · intro h
      constructor
      · rcases Nat.mul_eq_zero.1 (Nat.eq_zero_of_add_eq_zero h).2 with h' | h'
        · exact h'
        · omega
      · exact (Nat.eq_zero_of_add_eq_zero h).1

/-- Unchecked, a product past the width falls into `D` alone. -/
theorem step_over_unchecked (inv : Inv cx ρ checked n xs ys xw yw i j st bs g) (ge : n ≤ i + j)
    (hc : checked = false) : Inv cx ρ checked n xs ys xw yw i (j + 1) st bs g := by
  obtain ⟨mx, my, size, rc, ro, bd, D, eq, _⟩ := inv
  refine ⟨mx, my, size, rc, ro, fun c => Nat.le_trans (bd c) (bound_mono i j c),
    D + (xw.getD i 0).toNat * (yw.getD j 0).toNat * 2 ^ (256 * (i + j - n)), ?_, ?_⟩
  · rw [fall_succ]
    exact eq_over (over_pow n (i + j) _ ge) eq
  · intro h
    rw [hc] at h
    cases h

/-- A product inside the width adds its low word to column `i + j` and its
high word to the next. -/
theorem step_inside {bs₁ : Bindings} {g₁ : Lowering} {lo hi : Ir.Expr} {l t : U256}
    (inv : Inv cx ρ checked n xs ys xw yw i j st bs g) (lt : i + j + 1 < n)
    (grew : Grew bs g bs₁ g₁) (mlo : Means cx ρ bs₁ g₁ lo l) (mhi : Means cx ρ bs₁ g₁ hi t)
    (hlt : l.toNat + 2 ^ 256 * t.toNat = (xw.getD i 0).toNat * (yw.getD j 0).toNat) :
    Inv cx ρ checked n xs ys xw yw i (j + 1)
      ((st.1.modify (i + j) (· ++ [lo])).modify (i + j + 1) (· ++ [hi]), st.2) bs₁ g₁ := by
  obtain ⟨mx, my, size, rc, ro, bd, D, eq, ov⟩ := inv
  have lt₁ : i + j < st.1.size := by omega
  have lt₂ : i + j + 1 < (st.1.modify (i + j) (· ++ [lo])).size := by
    rw [Array.size_modify]; omega
  have rc' : ∀ c, ∀ e ∈ col st.1 c, Reads g₁.nextVar e :=
    fun c e he => (rc c e he).mono grew.1
  refine ⟨mx.grow grew, my.grow grew, by simp only [Array.size_modify]; exact size,
    reads_modify (reads_modify rc' lt₁ mlo.1) lt₂ mhi.1,
    fun e he => (ro e he).mono grew.1, ?_, D, ?_, ?_⟩
  · intro c
    rw [length_modify lt₂, length_modify lt₁]
    have := bd c
    have := bound_mono i j c
    by_cases h₁ : c = i + j
    · subst h₁
      have := bound_lo i j
      simp only [ite_true, Nat.ne_of_lt (Nat.lt_succ_self (i + j)), ite_false]
      omega
    · by_cases h₂ : c = i + j + 1
      · subst h₂
        have := bound_hi i j
        simp only [ite_true, h₁, ite_false]
        omega
      · simp only [h₁, h₂, ite_false]
        omega
  · rw [weigh_modify (by omega) (by simp only [Array.size_modify]; exact size) mhi,
      weigh_modify (by omega) size mlo, weigh_grow rc grew, fall_succ]
    exact eq_inside (by rw [pow_succ_width]) eq hlt
  · intro hc
    rw [zero_grow ro grew]
    exact ov hc

/-- A product at the top column, checked: its high word falls into `D` and
is an overflow word. -/
theorem step_edge {bs₁ : Bindings} {g₁ : Lowering} {lo hi : Ir.Expr} {l t : U256}
    (inv : Inv cx ρ checked n xs ys xw yw i j st bs g) (edge : i + j + 1 = n)
    (grew : Grew bs g bs₁ g₁) (mlo : Means cx ρ bs₁ g₁ lo l) (mhi : Means cx ρ bs₁ g₁ hi t)
    (hlt : l.toNat + 2 ^ 256 * t.toNat = (xw.getD i 0).toNat * (yw.getD j 0).toNat) :
    Inv cx ρ checked n xs ys xw yw i (j + 1)
      (st.1.modify (i + j) (· ++ [lo]), hi :: st.2) bs₁ g₁ := by
  obtain ⟨mx, my, size, rc, ro, bd, D, eq, ov⟩ := inv
  have lt₁ : i + j < st.1.size := by omega
  have rc' : ∀ c, ∀ e ∈ col st.1 c, Reads g₁.nextVar e :=
    fun c e he => (rc c e he).mono grew.1
  refine ⟨mx.grow grew, my.grow grew, by simp only [Array.size_modify]; exact size,
    reads_modify rc' lt₁ mlo.1, ?_, ?_, D + t.toNat, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact mhi.1
    · exact (ro e he).mono grew.1
  · intro c
    rw [length_modify lt₁]
    have := bd c
    have := bound_mono i j c
    by_cases h₁ : c = i + j
    · subst h₁
      have := bound_lo i j
      simp only [ite_true]
      omega
    · simp only [h₁, ite_false]
      omega
  · rw [weigh_modify (by omega) size mlo, weigh_grow rc grew, fall_succ]
    exact eq_boundary rfl (by rw [← edge, pow_succ_width]) eq hlt
  · intro hc
    rw [List.forall_mem_cons, mhi.2, zero_grow ro grew, ov hc, zero_iff]
    omega

/-- A product at the top column, unchecked: its high word, not computed,
falls into `D`. -/
theorem step_edge_unchecked {bs₁ : Bindings} {g₁ : Lowering} {lo : Ir.Expr} {l : U256}
    (inv : Inv cx ρ checked n xs ys xw yw i j st bs g) (edge : i + j + 1 = n)
    (hc : checked = false) (grew : Grew bs g bs₁ g₁) (mlo : Means cx ρ bs₁ g₁ lo l)
    (hl : l.toNat = (xw.getD i 0).toNat * (yw.getD j 0).toNat % 2 ^ 256) :
    Inv cx ρ checked n xs ys xw yw i (j + 1) (st.1.modify (i + j) (· ++ [lo]), st.2) bs₁ g₁ := by
  obtain ⟨mx, my, size, rc, ro, bd, D, eq, _⟩ := inv
  have lt₁ : i + j < st.1.size := by omega
  have rc' : ∀ c, ∀ e ∈ col st.1 c, Reads g₁.nextVar e :=
    fun c e he => (rc c e he).mono grew.1
  refine ⟨mx.grow grew, my.grow grew, by simp only [Array.size_modify]; exact size,
    reads_modify rc' lt₁ mlo.1, fun e he => (ro e he).mono grew.1, ?_,
    D + (xw.getD i 0).toNat * (yw.getD j 0).toNat / 2 ^ 256, ?_, ?_⟩
  · intro c
    rw [length_modify lt₁]
    have := bd c
    have := bound_mono i j c
    by_cases h₁ : c = i + j
    · subst h₁
      have := bound_lo i j
      simp only [ite_true]
      omega
    · simp only [h₁, ite_false]
      omega
  · rw [weigh_modify (by omega) size mlo, weigh_grow rc grew, fall_succ]
    exact eq_boundary rfl (by rw [← edge, pow_succ_width]) eq
      (by rw [hl]; exact Nat.mod_add_div _ _)
  · intro h
    rw [hc] at h
    cases h

end

/-- The end of a row is the start of the next. -/
theorem step_row {checked : Bool} {n : Nat} {xs ys : List Ir.Expr} {xw yw : List U256} {i : Nat}
    {st : Array (List Ir.Expr) × List Ir.Expr} {bs : Bindings} {g : Lowering}
    (inv : Inv cx ρ checked n xs ys xw yw i n st bs g) (ly : yw.length = n) :
    Inv cx ρ checked n xs ys xw yw (i + 1) 0 st bs g := by
  obtain ⟨mx, my, size, rc, ro, bd, D, eq, ov⟩ := inv
  refine ⟨mx, my, size, rc, ro, fun c => Nat.le_trans (bd c) (bound_row i n c), D, ?_, ov⟩
  rw [← fall_row, ly]
  exact eq

/-- Before the first product: no terms, no overflow words. -/
theorem step_start {checked : Bool} {n : Nat} {xs ys : List Ir.Expr} {xw yw : List U256}
    {bs : Bindings} {g : Lowering} (mx : MeansAll cx ρ bs g xs xw)
    (my : MeansAll cx ρ bs g ys yw) :
    Inv cx ρ checked n xs ys xw yw 0 0 (Array.replicate n [], []) bs g := by
  refine ⟨mx, my, Array.size_replicate, ?_, ?_, ?_, 0, ?_, ?_⟩
  · intro c e he
    rw [col_replicate] at he
    exact nomatch he
  · intro e he
    exact nomatch he
  · intro c
    rw [col_replicate]
    exact Nat.zero_le _
  · rw [weigh_congr n (f' := fun _ => 0) fun c _ => by rw [col_replicate]; rfl, weigh_zero,
      fall_zero, Nat.mul_zero]
  · intro _
    exact ⟨fun _ => rfl, fun _ e he => nomatch he⟩

/-- A word that is the constant zero or a limb is zero, and so is the product. -/
theorem skip_zero {bs : Bindings} {g : Lowering} {a b : Ir.Expr} {u v : U256}
    (z : (isZero a || isZero b) = true) (ma : Means cx ρ bs g a u) (mb : Means cx ρ bs g b v) :
    u.toNat * v.toNat = 0 := by
  rcases Bool.or_eq_true_iff.1 z with z | z
  · rw [Means.isZero z ma, toNat_zero, Nat.zero_mul]
  · rw [Means.isZero z mb, toNat_zero, Nat.mul_zero]

end

/-- `multiply` gives the limbs of the product modulo the width and, checked,
a word that is not zero exactly when the product reaches the width.  The
last column has at most `2 * xs.length - 1` terms. Its carry count and
those of earlier columns fit in one word. -/
theorem multiply_means {c : Ir.Context} {ρ : Ir.Vars} {checked : Bool} {xs ys : List Ir.Expr}
    {xw yw : List U256} {bs bs' : Bindings} {g g' : Lowering} {limbs : List Ir.Expr}
    {over : Ir.Expr} (h : Ran (multiply checked xs ys) bs g (limbs, over) bs' g')
    (mx : MeansAll c ρ bs g xs xw) (my : MeansAll c ρ bs g ys yw)
    (len : xs.length = ys.length) (width : 2 * xs.length ≤ 2 ^ 256) :
    Grew bs g bs' g' ∧ ∃ r o, MeansAll c ρ bs' g' limbs r ∧ Means c ρ bs' g' over o ∧
      r.length = xs.length ∧ low r = low xw * low yw % 2 ^ (256 * xs.length) ∧
      (checked = true → (o ≠ 0 ↔ 2 ^ (256 * xs.length) ≤ low xw * low yw)) := by
  have lx : xw.length = xs.length := mx.length.symm
  have ly : yw.length = xs.length := by rw [← my.length, len]
  unfold multiply at h
  obtain ⟨xs', bs₁, g₁, hxs, h⟩ := Ran.bind h
  obtain ⟨grew₁, mx'⟩ := mapM_name_means xs hxs mx
  obtain ⟨ys', bs₂, g₂, hys, h⟩ := Ran.bind h
  obtain ⟨grew₂, my'⟩ := mapM_name_means ys hys (my.grow grew₁)
  obtain ⟨st, bs₃, g₃, hloop, h⟩ := Ran.bind h
  have first := Ran.forIn (List.range xs.length) _
    (fun i st bs g => Grew bs₂ g₂ bs g ∧ Inv c ρ checked xs.length xs' ys' xw yw i 0 st bs g)
    (by
      intro i _ st bs g r bs' g' ⟨grew, inv⟩ h
      rw [List.getElem_range] at h
      obtain ⟨st', bs₄, g₄, hin, h⟩ := Ran.bind h
      obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
      have inner := Ran.forIn (List.range xs.length) _
        (fun j st bs g => Grew bs₂ g₂ bs g ∧ Inv c ρ checked xs.length xs' ys' xw yw i j st bs g)
        (by
          intro j _ st bs g r bs' g' ⟨grew, inv⟩ h
          rw [List.getElem_range] at h
          dsimp only at h
          have ma := getD_means inv.1 i
          have mb := getD_means inv.2.1 j
          split at h
          · next z =>
            obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
            exact ⟨_, rfl, grew, step_skip inv (skip_zero z ma mb)⟩
          · split at h
            · next ge =>
              split at h
              · obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
                exact ⟨_, rfl, grew, step_over inv ge⟩
              · next hc =>
                obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
                exact ⟨_, rfl, grew, step_over_unchecked inv ge (Bool.eq_false_iff.2 hc)⟩
            · next ge =>
              obtain ⟨⟨lo, hi⟩, bs₅, g₅, hp, h⟩ := Ran.bind h
              obtain ⟨grew₅, l, t, mlo, mhi, hl, ht⟩ := product_means hp ma mb
              dsimp only at h
              split at h
              · next lt =>
                obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
                refine ⟨_, rfl, grew.trans grew₅, step_inside inv lt grew₅ mlo mhi ?_⟩
                rw [ht (by simp [lt]), hl]
                exact Nat.mod_add_div _ _
              · next lt =>
                split at h
                · next hc =>
                  obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
                  refine ⟨_, rfl, grew.trans grew₅,
                    step_edge inv (by omega) grew₅ mlo mhi ?_⟩
                  rw [ht (by simp [hc]), hl]
                  exact Nat.mod_add_div _ _
                · next hc =>
                  obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
                  exact ⟨_, rfl, grew.trans grew₅, step_edge_unchecked inv (by omega)
                    (Bool.eq_false_iff.2 hc) grew₅ mlo hl⟩)
        ⟨grew, inv⟩ hin
      rw [List.length_range] at inner
      exact ⟨_, rfl, inner.1, step_row inner.2 ly⟩)
    ⟨Grew.refl bs₂ g₂, step_start (mx'.grow grew₂) my'⟩ hloop
  rw [List.length_range] at first
  obtain ⟨grew₃, inv⟩ := first
  obtain ⟨⟨carry, limbs'⟩, bs₄, g₄, hcols, h⟩ := Ran.bind h
  obtain ⟨heq, rfl, rfl⟩ := Ran.pure h
  cases heq
  have rc := inv.2.2.2.1
  have bd := inv.2.2.2.2.2.1
  have second := Ran.forIn (List.range xs.length) _
    (fun k cs bs g => Grew bs₃ g₃ bs g ∧ ∃ cv lv, Means c ρ bs g cs.1 cv ∧
      MeansAll c ρ bs g cs.2 lv ∧ lv.length = k ∧
      low lv + 2 ^ (256 * k) * cv.toNat = weigh (fun k => sumv c (after c ρ bs₃) (col st.1 k)) k)
    (by
      intro k hk cs bs g r bs' g' ⟨grew, cv, lv, mcv, mlv, llen, eqv⟩ h
      rw [List.getElem_range] at h
      dsimp only at h
      obtain ⟨⟨word, carries⟩, bs₅, g₅, hcol, h⟩ := Ran.bind h
      dsimp only at h
      obtain ⟨rfl, rfl, rfl⟩ := Ran.pure h
      rw [col_get] at hcol
      have mt : MeansAll c ρ bs g (col st.1 k) ((col st.1 k).map (·.eval c (after c ρ bs))) :=
        ⟨fun e he => (rc k e he).mono grew.1, rfl⟩
      have few : (BitVec.ofNat 256 0).toNat + (col st.1 k).length < 2 ^ 256 := by
        have := Nat.le_trans (bd k) (bound_end _ _)
        rw [List.length_range] at hk
        rw [toNat_ofNat_zero]
        omega
      obtain ⟨grew₅, o, co, mo, mco, sum', _⟩ :=
        column_means _ _ _ hcol mcv (Means.lit 0) mt few
      refine ⟨_, rfl, grew.trans grew₅, co, lv ++ [o], mco,
        MeansAll.append (mlv.grow grew₅) (MeansAll.cons.2 ⟨mo, MeansAll.nil _ _ _ _⟩),
        by simp [llen], ?_⟩
      have same : total ((col st.1 k).map (·.eval c (after c ρ bs))) =
          sumv c (after c ρ bs₃) (col st.1 k) := sumv_grow (rc k) grew
      rw [same, toNat_ofNat_zero, Nat.mul_zero, Nat.add_zero] at sum'
      have scaled := congrArg (2 ^ (256 * k) * ·) sum'
      simp only [Nat.mul_add] at scaled
      rw [low_append_single, llen, weigh, pow_succ_width, ← eqv, Nat.mul_assoc]
      omega)
    ⟨Grew.refl bs₃ g₃, 0, [], Means.lit 0, MeansAll.nil _ _ _ _, rfl, by simp [low, weigh]⟩
    hcols
  rw [List.length_range] at second
  obtain ⟨grew₄, cv, lv, mcv, mlv, llen, eqv⟩ := second
  obtain ⟨_, _, _, _, ro, _, D, eq, ov⟩ := inv
  have reads : ∀ e ∈ carry :: st.2, Reads g'.nextVar e := by
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact mcv.1
    · exact (ro e he).mono grew₄.1
  have total_eq : low lv + 2 ^ (256 * xs.length) * (cv.toNat + D) = low xw * low yw := by
    rw [← lx, ← fall_all, lx, ← eq, ← eqv, Nat.mul_add]
    omega
  have lt := low_lt lv
  rw [llen] at lt
  refine ⟨grew₁.trans (grew₂.trans (grew₃.trans grew₄)), lv, _, mlv, ⟨anyOf_reads _ reads, rfl⟩,
    llen, ?_, fun hc => ?_⟩
  · rw [← total_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  · rw [ne_eq, anyOf_eval, List.forall_mem_cons, mcv.2, zero_grow ro grew₄, ov hc, zero_iff]
    generalize 2 ^ (256 * xs.length) = P at total_eq lt
    constructor
    · intro hne
      have pos : 0 < cv.toNat + D := by omega
      have := Nat.le_mul_of_pos_right P pos
      omega
    · intro hle ⟨h1, h2⟩
      rw [h1, h2, Nat.add_zero, Nat.mul_zero, Nat.add_zero] at total_eq
      omega

section
variable {k : Nat} (x y : (Ty.wide k).denote) {xs ys : List Ir.Expr} {use : Use}
  {g g' : Lowering} {code : Ir.Code} (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)

/-- The product of wide integers: the limbs of the product modulo the width,
after a panic where the overflow word is checked and not zero; checked, the
word is not zero exactly when the product reaches the width. -/
theorem multiply_ends {checked : Bool} (width : 2 * (k + 2) ≤ 2 ^ 256)
    (h : (Build.code (multiply checked xs.reverse ys.reverse)
      (fun (p, over) => ending checked p over use)).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    ∃ o : U256, (checked = true → (o ≠ 0 ↔ 2 ^ (256 * (k + 2)) ≤ x.toNat * y.toNat)) ∧
      Ends use id g g' code c s m (if checked = true ∧ o ≠ 0 then some 0x11 else none)
        (· = Ty.encode (.wide k) (x * y)) := by
  obtain ⟨mx, lx, vx⟩ := wide_means rx hx
  obtain ⟨my, ly, vy⟩ := wide_means ry hy
  obtain ⟨r, o, ⟨rlen, rval, flag⟩, ends⟩ := code_ending (R := fun r o =>
      r.length = k + 2 ∧ low r = x.toNat * y.toNat % 2 ^ (256 * (k + 2)) ∧
        (checked = true → (o ≠ 0 ↔ 2 ^ (256 * (k + 2)) ≤ x.toNat * y.toNat)))
    h (fun _ _ => rfl) (by
      intro a b bs g₁ ran
      obtain ⟨grew, r, o, mr, mo, rlen, rval, flag⟩ :=
        multiply_means ran mx my (lx.trans ly.symm) (by rw [lx]; exact width)
      rw [lx, vx, vy] at rval flag
      exact ⟨grew, r, o, mr, mo, rlen.trans lx, rval, flag⟩)
  refine ⟨o, flag, Ends.transport ends rfl ?_⟩
  intro ws hws
  rw [hws]
  exact encode_of_low rlen (by rw [rval, BitVec.toNat_mul])

end

end Omegyu.Compile.Wide.Product

namespace Omegyu.Compile.Wide

section
variable {k : Nat} (x y : (Ty.wide k).denote) {xs ys : List Ir.Expr} {use : Use}
  {g g' : Lowering} {code : Ir.Code} (c : Ir.Context) (s : Ir.Scope) (m : Ir.Machine)

/-- Checked product: the limbs of `x * y`, or panic 0x11 when it reaches
`2 ^ (256 * (k + 2))`.  The column counters need `2 * (k + 2) ≤ 2 ^ 256`. -/
theorem mul_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.mul (k := k)).eval x y = res) (width : 2 * (k + 2) ≤ 2 ^ 256)
    (built : (binOp (.mul (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res := by
  obtain ⟨o, flag, ends⟩ :=
    @Product.multiply_ends k x y xs ys use g g' code c s m true width built rx ry hx hy
  rw [WideOp.eval] at hres
  exact Lands.of_check hres ((flag rfl).trans Nat.not_lt.symm) ends

/-- Product modulo the width. -/
theorem wrapMul_lands {res : Except Failure (Ty.wide k).denote}
    (hres : (WideOp.wrapMul (k := k)).eval x y = res) (width : 2 * (k + 2) ≤ 2 ^ 256)
    (built : (binOp (.wrapMul (k := k)) xs ys use).run g = .ok (code, g'))
    (rx : ∀ e ∈ xs, Reads g.nextVar e) (ry : ∀ e ∈ ys, Reads g.nextVar e)
    (hx : xs.map (·.eval c s.vars) = Ty.encode (.wide k) x)
    (hy : ys.map (·.eval c s.vars) = Ty.encode (.wide k) y) :
    Lands use id g g' code c s m res := by
  obtain ⟨o, -, ends⟩ :=
    @Product.multiply_ends k x y xs ys use g g' code c s m false width built rx ry hx hy
  exact Lands.of_ok hres ends.unchecked

end

end Omegyu.Compile.Wide
