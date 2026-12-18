import Omegyu.Std.Storage.Packing.Product
import Omegyu.Logic.Encoding

/-!
# Overlay for alternatives of a value

Only the selected constructor contributes payload bits. All alternatives
start after the tag and the next field follows the largest alternative.
Changing a value drops its old payload. A storage sum whose inactive
alternatives remain addressable has different semantics.
-/

namespace Omegyu.Std.Packing

variable {V : Ty → Type} {ts : List Ty} {ns : List String} {l : String}
  {n : Fin 257} {c : Context}

def tagWidth (count : Nat) : Nat :=
  if count ≤ 1 then 0 else (count - 1).log2 + 1

theorem tagWidth_le_iff (count width : Nat) : tagWidth count ≤ width ↔ count ≤ 2 ^ width := by
  unfold tagWidth
  split
  · have : 0 < 2 ^ width := Nat.two_pow_pos _
    omega
  · rw [Nat.succ_le_iff, Nat.log2_lt (by omega)]
    omega

theorem index_lt (x : Choice ts) (h : ts ≠ []) : Choice.index ts x < ts.length := by
  induction ts with
  | nil => contradiction
  | cons a as ih =>
    cases as with
    | nil => exact Nat.zero_lt_succ _
    | cons b bs =>
      cases x with
      | inl => exact Nat.zero_lt_succ _
      | inr v => exact Nat.succ_lt_succ (ih v (by simp))

def View.payload (e : Expr V (.sum ts ns l)) : View V ts := fun m => .un (.payload m) e

theorem View.payload_eval {x : Choice ts} {e : Expr Ty.denote (.sum ts ns l)}
    (h : e.eval c = .ok x) : Holds c (payload e) (Choice.spread ts x) := by
  intro t m
  unfold payload
  rw [Expr.eval, h]
  rfl

namespace Fields

def largest : {ts : List Ty} → Fields ts → Nat → Nat
  | _, .nil, p => p
  | _, .cons f rest, p => max (f.stop p) (rest.largest p)

theorem le_largest (fs : Fields ts) (p : Nat) : p ≤ fs.largest p := by
  cases fs with
  | nil => exact Nat.le_refl _
  | cons f _ => exact Nat.le_trans (f.advance _) (Nat.le_max_left _ _)

def insert : {ts : List Ty} → Fields ts → Nat → Nat → Values ts → Words → Words
  | _, .nil, _, _, _, w => w
  | _, .cons f _, p, 0, (x, _), w => f.put p x w
  | _, .cons _ rest, p, i + 1, (_, xs), w => rest.insert p i xs w

def unpack : {ts : List Ty} → (fs : Fields ts) → Nat → Words → Values fs.sides → Values ts
  | _, .nil, _, _, _ => ()
  | _, .cons f rest, p, w, a => (f.read p w a.1, rest.unpack p w a.2)

theorem frame_insert (fs : Fields ts) (p i : Nat) (xs : Values ts) (w : Words) :
    Frame (fs.insert p i xs w) w p (fs.largest p) := by
  induction fs generalizing i with
  | nil => exact fun _ _ => rfl
  | cons f rest ih =>
    cases i with
    | zero => exact (f.frame p xs.1 w).extend (Nat.le_refl _) (Nat.le_max_left _ _)
    | succ j => exact (ih j xs.2).extend (Nat.le_refl _) (Nat.le_max_right _ _)

theorem unpack_congr (fs : Fields ts) {p : Nat} {w z : Words}
    (h : Agree w z p (fs.largest p)) (a : Values fs.sides) :
    fs.unpack p w a = fs.unpack p z a := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    exact Prod.ext (f.congr (h.restrict (Nat.le_refl _) (Nat.le_max_left _ _)) _)
      (ih (h.restrict (Nat.le_refl _) (Nat.le_max_right _ _)) _)

/-- Only the selected component needs to round-trip. Other branches
may interpret the very same bits differently. -/
theorem gather_insert (fs : Fields ts) (p i : Nat) (xs : Values ts)
    (fits : fs.Fits xs) (w : Words) (bound : i < ts.length) :
    Choice.gather ts i (fs.unpack p (fs.insert p i xs w) (fs.save xs)) =
      Choice.gather ts i xs := by
  induction fs generalizing i with
  | nil => cases bound
  | @cons t ts f rest ih =>
    cases ts with
    | nil =>
      have : i = 0 := by simpa using bound
      subst i
      exact f.read_put p xs.1 fits.1 w
    | cons =>
      cases i with
      | zero => exact congrArg Sum.inl (f.read_put p xs.1 fits.1 w)
      | succ j => exact congrArg Sum.inr (ih j xs.2 fits.2 (Nat.lt_of_succ_lt_succ bound))

/-- The code for one slot of a union. Tag and payload use the same
choice, including the final arm where the tag test is redundant. -/
abbrev Flags (V : Ty → Type) (ts : List Ty) :=
  ∀ {t}, Omegyu.Member ts t → Expr V .bool

def flags (e : Expr V (.sum ts ns l)) : Flags V ts := fun m => .un (.is m) e

def Matches (c : Context) (tests : Flags Ty.denote ts) (i : Nat) : Prop :=
  ∀ {t} (m : Omegyu.Member ts t), (tests m).eval c = .ok (decide (i = m.index))

theorem flags_eval {e : Expr Ty.denote (.sum ts ns l)} {x : Choice ts} (h : e.eval c = .ok x) :
    Matches c (flags e) (Choice.index ts x) := by
  intro t m
  unfold flags
  rw [Expr.eval, h]
  rfl

def tagged (n : Fin 257) (p k : Nat) (es : Inputs V) : Inputs V :=
  Range.replace (n := n) p (.const (BitVec.ofNat n.val k)) es

def inject (n : Fin 257) (p : Nat) : {ts : List Ty} → Fields ts → Nat →
    Flags V ts → View V ts → Inputs V → Inputs V
  | _, .nil, _, _, _, es => es
  | _, .cons f .nil, k, _, v, es =>
    f.replace (Range.stop p n) (v .here) (tagged n p k es)
  | _, .cons f (.cons g rest), k, tests, v, es => fun j =>
    .ite (tests .here)
      (f.replace (Range.stop p n) (v .here) (tagged n p k es) j)
      ((Fields.cons g rest).inject n p (k + 1) (fun m => tests (.there m)) (View.tail v) es j)

theorem inject_eval (fs : Fields ts) {v : View Ty.denote ts} {xs : Values ts}
    {es : Inputs Ty.denote} {w : Words} {tests : Flags Ty.denote ts} {i : Nat}
    (fits : fs.Fits xs) (hv : View.Holds c v xs) (words : Represents c es w)
    (selected : Matches c tests i) (bound : i < ts.length) (n : Fin 257) (p k : Nat) :
    Represents c (fs.inject n p k tests v es)
      (fs.insert (Range.stop p n) i xs (Range.put n p (BitVec.ofNat n.val (k + i)) w)) := by
  induction fs generalizing i k with
  | nil => cases bound
  | @cons t ts f rest ih =>
    have taggedOk : Represents c (tagged n p k es) (Range.put n p (BitVec.ofNat n.val k) w) :=
      Range.replace_eval p rfl words
    have first := f.replace_eval fits.1 (hv .here) taggedOk (Range.stop p n)
    cases rest with
    | nil =>
      have : i = 0 := by simpa using bound
      subst i
      exact first
    | cons g tail =>
      intro j
      rw [inject, Expr.eval, selected .here, Except.ok_bind]
      cases i with
      | zero => exact first j
      | succ i =>
        have later : Matches c (ts := _ :: _) (fun m => tests (.there m)) i := by
          intro a m
          simpa only [Omegyu.Member.index, Nat.succ.injEq] using selected (.there m)
        rw [show k + (i + 1) = k + 1 + i by omega]
        exact ih fits.2 hv.tail later (Nat.lt_of_succ_lt_succ bound) (k + 1) j

/-- Decode through positions in the original sum. The final arm also
supplies the deterministic default for an unused tag. -/
abbrev Lift (as ts : List Ty) :=
  ∀ {t}, Omegyu.Member as t → Omegyu.Member ts t

def recover (ns : List String) (l : String) (p : Nat) (es : Inputs V)
    (tag : Expr V (.uint n)) : {as : List Ty} → (fs : Fields as) → Nat → Lift as ts →
      View V fs.sides → Expr V (.sum ts ns l)
  | _, .nil, _, _, _ => .const (Choice.zero ts)
  | _, .cons f .nil, _, place, v =>
    .un (.inj (place .here)) (f.extract p es (v .here))
  | _, .cons f (.cons g rest), k, place, v =>
    .ite (.bin .eq tag (.const (BitVec.ofNat n.val k)))
      (.un (.inj (place .here)) (f.extract p es (v .here)))
      ((Fields.cons g rest).recover ns l p es tag (k + 1)
        (fun m => place (.there m)) (View.tail v))

private theorem recover_head {t : Ty} (m : Omegyu.Member ts t)
    {x : t.denote} {e : Expr Ty.denote t} (h : e.eval c = .ok x) :
    (Expr.un (.inj (ns := ns) (l := l) m) e).eval c = .ok (m.inj x) := by
  rw [Expr.eval, h]
  rfl

private theorem is_tag {tag : Expr Ty.denote (.uint n)} {b : BitVec n.val} {k : Nat}
    (ok : tag.eval c = .ok b) (small : k < 2 ^ n.val) :
    (Expr.bin .eq tag (.const (BitVec.ofNat n.val k))).eval c =
      .ok (decide (b.toNat = k)) := by
  rw [Expr.eval, ok]
  change Except.ok (decide (b = BitVec.ofNat n.val k)) = _
  have iff : b = BitVec.ofNat n.val k ↔ b.toNat = k := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  simp only [iff]

theorem recover_eval {as : List Ty} (fs : Fields as) (ns : List String) (l : String)
    (p : Nat) {v : View Ty.denote fs.sides} {a : Values fs.sides}
    {es : Inputs Ty.denote} {w : Words} {tag : Expr Ty.denote (.uint n)} {b : BitVec n.val}
    (values : View.Holds c v a) (words : Represents c es w) (tagOk : tag.eval c = .ok b)
    (k i : Nat) (index : b.toNat = k + i) (room : k + as.length ≤ 2 ^ n.val)
    (nonempty : as ≠ []) (place : Lift as ts) (embed : Choice as → Choice ts)
    (align : ∀ {t} (m : Omegyu.Member as t) (x : t.denote), (place m).inj x = embed (m.inj x)) :
    (fs.recover ns l p es tag k place v).eval c =
      .ok (embed (Choice.gather as i (fs.unpack p w a))) := by
  induction fs generalizing i k with
  | nil => contradiction
  | cons f rest ih =>
    have first := recover_head (ns := ns) (l := l) (place .here)
      (f.extract_eval (values .here) words p)
    rw [align] at first
    cases rest with
    | nil => exact first
    | cons g tail =>
      have small : k < 2 ^ n.val := by simp only [List.length_cons] at room; omega
      rw [recover, Expr.eval, is_tag tagOk small, Except.ok_bind]
      simp only [decide_eq_true_eq]
      cases i with
      | zero =>
        rw [ite_eq_left (by omega)]
        exact first
      | succ j =>
        rw [ite_eq_right (by omega)]
        exact ih values.tail (k + 1) j (by omega)
          (by simp only [List.length_cons] at room ⊢; omega) (by simp)
          (fun m => place (.there m)) (fun x => embed (.inr x)) (fun m x => align (.there m) x)

/-- Explicit tag sizes and inferred tags satisfy the same bound.
The type retains all names for its public ABI. -/
def choice (fs : Fields ts) (ns : List String) (l : String) (n : Fin 257)
    (nonempty : ts ≠ []) (room : ts.length ≤ 2 ^ n.val) :
    Format (.sum ts ns l) where
  stop p := fs.largest (Range.stop p n)
  advance p := Nat.le_trans (Range.le_stop p n) (fs.le_largest _)
  side := .tuple fs.sides
  Fits x := fs.Fits (Choice.spread ts x)
  check := if h : fs.unconditional then .all (fun _ => fs.total h _) else
    .test (fun e => fs.test (View.payload e)) (fun h => fs.test_eval (View.payload_eval h))
  put p x w :=
    fs.insert (Range.stop p n) (Choice.index ts x) (Choice.spread ts x)
      (Range.put n p (BitVec.ofNat n.val (Choice.index ts x)) w)
  save x := fs.save (Choice.spread ts x)
  read p w a := Choice.gather ts (Range.read n p w).toNat (fs.unpack (Range.stop p n) w a)
  replace p e := fs.inject n p 0 (flags e) (View.payload e)
  keep e := fs.keep (View.payload e)
  extract p es e :=
    fs.recover ns l (Range.stop p n) es (Range.extract n p es) 0 (fun m => m) (View.project e)
  frame p x w := (Range.frame n p _ w).thenWrite
    (fs.frame_insert _ _ _ _) (Range.le_stop p n) (fs.le_largest _)
  congr := by
    intro p w z h a
    rw [Range.congr (n := n) (h.restrict (Nat.le_refl _) (fs.le_largest _)),
      fs.unpack_congr (h.restrict (Range.le_stop p n) (Nat.le_refl _))]
  read_put := by
    intro p x ok w
    have bounded := index_lt x nonempty
    rw [Range.congr (n := n) (fs.frame_insert _ _ _ _).before, Range.read_put,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le bounded room),
      fs.gather_insert _ _ _ ok _ bounded, Choice.gather_spread]
  replace_eval := by
    intro c x e w es ok h words p
    have run := fs.inject_eval ok (View.payload_eval h) words (flags_eval h)
      (index_lt x nonempty) n p 0
    rw [Nat.zero_add] at run
    exact run
  keep_eval ok h := fs.keep_eval (View.payload_eval h) ok
  extract_eval := by
    intro c a e w es h words p
    exact fs.recover_eval ns l _ (View.project_eval h) words (Range.extract_eval n p words)
      0 _ (Nat.zero_add _).symm (by simpa using room) nonempty (fun m => m) id (fun _ _ => rfl)

def sum (fs : Fields ts) (ns : List String := []) (l := "") : Format (.sum ts ns l) :=
  if nonempty : ts ≠ [] then
    if h : tagWidth ts.length < 257 then
      fs.choice ns l ⟨tagWidth ts.length, h⟩ nonempty
        ((tagWidth_le_iff ts.length _).mp (Nat.le_refl _))
    else .direct _
  else .direct _

end Fields
end Omegyu.Std.Packing
