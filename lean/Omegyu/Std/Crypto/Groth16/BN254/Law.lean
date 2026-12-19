import Omegyu.Std.Crypto.Groth16.BN254
import Omegyu.Std.Crypto.Groth16.Correct

/-!
# BN254 refinement

The mathematical model computes a left fold of products, then compares
the two sides in the target group. The EVM calls ECMUL and ECADD once
per coefficient. Its pairing input starts with the checked negative of A.

Swapping coordinates broke `base_ok`. Dropping a scaled point broke `accumulate_ok`. Keeping a nonzero y unchanged
broke `negate_ok`. Admitting y at the modulus broke `reject_coordinate`.
-/

namespace Omegyu.Std.Groth16.BN254

open Precompile Precompile.BN254

structure Arithmetic (GT : Type) where
  scale : Base → U256 → Option Base
  add : Base → Base → Option Base
  product : List (Base × Twist) → Option GT

variable {ι : Operand} {GT : Type} [DecidableEq GT] {ops : Arithmetic GT} {c : Context} {s : State}

def negative (p : Base) : Base := {p with y := (modulus - p.y) % modulus}

def linear (ops : Arithmetic GT) (acc : Base) (terms : List (Base × U256)) : Option Base :=
  terms.foldlM (fun sum (p, x) => do ops.add sum (← ops.scale p x)) acc

def Arithmetic.model (ops : Arithmetic GT) : Groth16.Arithmetic .bn254 GT where
  linear := linear ops
  inverse p := some (negative p)
  product := ops.product

def words (pair : Base × Twist) : List U256 :=
  let (a, b) := pair
  [a.x, a.y, b.x.imaginary, b.x.real, b.y.imaginary, b.y.real]

structure Implements (ops : Arithmetic GT) (c : Context) (s : State) : Prop where
  scale : ∀ {p k q}, ops.scale p k = some q →
    c.oracle.staticCall ⟨c.toEnv, Internal.grant .bn254Mul 1⟩ 7 (Bytes.unpack [p.x, p.y, k]) s =
      (true, Bytes.unpack [q.x, q.y])
  add : ∀ {a b p}, ops.add a b = some p →
    c.oracle.staticCall ⟨c.toEnv, Internal.grant .bn254Add 1⟩ 6 (Bytes.unpack [a.x, a.y, b.x, b.y]) s =
      (true, Bytes.unpack [p.x, p.y])
  pairing : ∀ {a b pairs left right}, ops.product [(a, b)] = some left →
    ops.product pairs = some right →
    c.oracle.staticCall ⟨c.toEnv, Internal.grant .bn254Pairing (pairs.length + 1)⟩ 8
      (Bytes.unpack (((negative a, b) :: pairs).flatMap words)) s =
        (true, Bytes.ofWord (if left = right then 1 else 0))

private theorem word (x : U256) : toVal x = x := rfl

private theorem base_ok {a : Base} {x : Point.Expr U256 Ty.denote} (ha : Reads c x a) :
    IsPoint c a (base x) := by
  have project {z : Point.Expr U256 Ty.denote} (hz : Reads c z a) :
      IsPoint c a ⟨z.x, z.y⟩ := by
    unfold Reads at hz
    simp [IsPoint, Point.Expr.x, Point.Expr.y, evm_simp, hz]
    exact ⟨rfl, rfl⟩
  cases x <;> try exact project ha
  rename_i u ys
  cases ys <;> try exact project ha
  rename_i v tail
  cases tail <;> try exact project ha
  change IsPoint c a ⟨u, v⟩
  simp [Reads, IsPoint, evm_simp] at ha ⊢
  obtain ⟨x, hx, y, hy, same⟩ := ha
  have xy : (x, y) = (a.x, a.y) := congrArg (fun p => (p.1, p.2.1)) same
  cases Prod.mk.inj xy with
  | intro ex ey => exact ⟨ex ▸ hx, ey ▸ hy⟩

private theorem pack_ok {a b : U256} {x y : Expr Ty.denote .u256}
    (hx : x.eval c = .ok a) (hy : y.eval c = .ok b) :
    (Point.Expr.mk (F := U256) x y).eval c = .ok (toVal (⟨a, b⟩ : Base)) := by
  simp [Point.Expr.mk, evm_simp, hx, hy]
  rfl

private theorem scale_ok (oracle : Implements ops c s) {a p : Base} {k : U256}
    {x : G1 Ty.denote} {y : Expr Ty.denote .u256} (hx : IsPoint c a x)
    (hy : y.eval c = .ok k) (computed : ops.scale a k = some p) :
    Returns c s (mul (ι := ι) x y) (IsPoint c p) := by
  refine point_ok ?_ (oracle.scale computed)
  simp [encode, evm_simp, Expr.packBE, Bytes.unpack, hx.1, hx.2, hy]

private theorem sum_ok (oracle : Implements ops c s) {a b p : Base} {x y : G1 Ty.denote}
    (ha : IsPoint c a x) (hb : IsPoint c b y) (computed : ops.add a b = some p) :
    Returns c s (add (ι := ι) x y) (IsPoint c p) := by
  refine point_ok ?_ (oracle.add computed)
  simp [encode, evm_simp, Expr.packBE, Bytes.unpack, ha.1, ha.2, hb.1, hb.2]

private theorem accumulate_ok (oracle : Implements ops c s)
    {xs : List (Point.Expr U256 Ty.denote × Expr Ty.denote .u256)} {ts : List (Base × U256)}
    (pairs : ReadsPairs c xs ts) {p q : Base} {acc : G1 Ty.denote} (start : IsPoint c p acc)
    (result : linear ops p ts = some q) :
    Returns c s (accumulate (ι := ι) acc xs) (fun x => Reads c x q) := by
  induction pairs generalizing p acc with
  | nil =>
    change some p = some q at result
    cases result
    rw [accumulate]
    exact Returns.pure (pack_ok start.1 start.2)
  | cons head _ ih =>
    simp only [linear, List.foldlM_cons] at result
    obtain ⟨sum, add, tail⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨_, scale, plus⟩ := Option.bind_eq_some_iff.mp add
    rw [accumulate]
    refine (scale_ok oracle (base_ok head.1) head.2 scale).bind fun _ hx => ?_
    refine (sum_ok oracle start hx plus).bind fun _ hy => ?_
    exact ih hy tail

theorem negate_ok {x : Expr Ty.denote .u256} {y : U256} (value : x.eval c = .ok y) (valid : y < modulus) :
    (negate x).eval c = .ok ((modulus - y) % modulus) := by
  by_cases h : y = 0
  · subst y
    simp [negate, evm_simp, value, word]
    exact .inl ⟨rfl, rfl⟩
  have le := Nat.le_of_lt (BitVec.lt_def.mp valid)
  have smaller : modulus - y < modulus := by
    rw [BitVec.lt_def, BitVec.toNat_sub_of_le (BitVec.le_def.mpr le)]
    have positive : y.toNat ≠ 0 := fun z => h (BitVec.eq_of_toNat_eq z)
    have := BitVec.lt_def.mp valid
    omega
  rw [BitVec.umod_eq_of_lt smaller]
  simp [negate, evm_simp, word, le, value]
  exact fun z => False.elim (h z)

private theorem encoded {xs : List (Point.Expr U256 Ty.denote × Point.Expr Extension Ty.denote)}
    {ps : List (Base × Twist)} (h : ReadsPairs c xs ps) :
    Encodes c ((xs.map fun (x, y) => (base x, twist y)).map encodePair)
      (Bytes.unpack (ps.flatMap words)) := by
  induction h with
  | nil => exact .nil
  | @cons x a xs as head _ ih =>
    obtain ⟨p, q⟩ := x
    obtain ⟨u, v⟩ := a
    have hx := base_ok head.1
    have hy : q.eval c = .ok (toVal v) := head.2
    simp only [List.map_cons, List.flatMap_cons, Bytes.unpack, List.flatMap_append]
    refine .cons ?_ ih
    simp [words, encodePair, encode, twist, Expr.packBE, hx.1, hx.2,
      Point.Expr.x, Point.Expr.y, Extension.Expr.real, Extension.Expr.imaginary, hy, evm_simp]
    rfl

/-- A noncanonical A.y fails before any native operation. -/
theorem reject_coordinate {n : Nat} (key : KeyFields .bn254 n Ty.denote)
    (p : Proof .bn254) (xs : Vector (Expr Ty.denote .u256) n)
    (large : ¬p.a.y < modulus) :
    (verify (ι := ι) .bn254 key (.var (toVal p)) xs).toStmt.run c s =
      .error (.error Error.InvalidCoordinate.decl []) := by
  let q : Proof.Expr .bn254 Ty.denote := .var (toVal p)
  have y : (base q.a).y.eval c = .ok p.a.y := rfl
  unfold verify Code.toStmt
  simp only [Code.bind_apply]
  have stop (k : Unit → Stmt Ty.denote ι .bool) :
      (validate q.a .bool k).run c s = .error (.error Error.InvalidCoordinate.decl []) := by
    simp [validate, evm_simp, y, word, large]
  have stopped (k : Unit → Stmt Ty.denote ι .bool) :
      (Curve.bn254.validate q.a .bool k).run c s = .error (.error Error.InvalidCoordinate.decl []) :=
    stop k
  exact stopped _

/-- Native multiplication, addition and pairing suffice for the common law. -/
theorem Implements.correct (oracle : Implements ops c s) : Correct ops.model c s where
  validate := by
    intro _ p x valid value ρ k
    have h : p.y < modulus := of_decide_eq_true valid
    refine ⟨(), trivial, ?_⟩
    have y := (base_ok value).2
    simp [Curve.bn254, BN254.validate, evm_simp, y, word, h]
  linear offset pairs result := accumulate_ok oracle pairs (base_ok offset) result
  inverse := by
    intro _ p b x left valid value _
    have h : p.y < modulus := of_decide_eq_true valid
    obtain ⟨hx, hy⟩ := base_ok value
    refine ⟨negative p, rfl, Returns.pure ?_⟩
    exact pack_ok hx (negate_ok hy h)
  pairing := by
    intro _ a b neg ps left right xs ne minus lhs rhs pairs
    cases Option.some.inj (show some (negative a) = some neg from minus)
    have reply := oracle.pairing lhs rhs
    let ps' := xs.map fun (p, q) => (base p, twist q)
    refine truth_ok (terms := ps'.length) ((encoded pairs).combine_ok (ps'.map encodePair).length) ?_
    unfold ps'
    rw [List.length_map]
    erw [pairs.length]
    simp only [List.length_cons, decide_eq_true_eq]
    exact reply

end Omegyu.Std.Groth16.BN254
