import Omegyu.Std.Crypto.Merkle
import Omegyu.Std.Crypto.Merkle.TreeLaw
import Omegyu.Std.Data.Bitmap.Law
import Omegyu.Logic.Effect
import Omegyu.Logic.BigEndian

/-!
# What a Merkle proof establishes

The source computes a root for the supplied path. Authenticity additionally
requires a trusted root, disjoint leaf and node encodings, and collision
resistance on the hashes encountered by the application.
-/

namespace Omegyu.Std.Merkle

def asIndex (i : Nat) := BitVec.ofNat 256 i

theorem asIndex_nat (i : Nat) (fits : i < 2^256) : (asIndex i).toNat = i := by
  rw [asIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

/-- The pure model permits replacing the pair hash in a protocol. -/
def Computes (hash : Hash) (join : Join) : Prop :=
  ∀ {c : Context} {l r : Expr Ty.denote .bytes32} {x y : U256},
    l.eval c = .ok x → r.eval c = .ok y → (hash l r).eval c = .ok (join x y)

variable {ι : Operand} {hash : Hash} {join : Join} {c : Context} {s : State}
  {a b : Expr Ty.denote .bytes32} {x y : U256}

theorem keccak_ok : Computes keccak node := by
  intro c a b x y ax by'
  simp [keccak, Expr.asWord, Expr.packBE, Expr.keccak, evm_simp, ax, by', node, digest]

theorem parent_ok (ok : Computes hash join) {right : Expr Ty.denote .bool} {r : Bool}
    (dir : right.eval c = .ok r) (ax : a.eval c = .ok x) (by' : b.eval c = .ok y) :
    (parent hash right a b).eval c = .ok (ordered join r x y) := by
  cases r <;> simp only [ordered, parent, Bool.false_eq_true, ite_false, ite_true]
  all_goals apply ok <;> simp [evm_simp, dir, ax, by']

theorem sorted_ok (ok : Computes hash join) : Computes (sorted hash) (sortPair join) := by
  intro c a b x y ax by'
  refine parent_ok ok ?_ ax by'
  simp only [evm_simp, Expr.asWord, ax, by']

theorem standardLeaf_ok {data : Expr Ty.denote .bytes} {bs : Bytes}
    (value : data.eval c = .ok bs) :
    (standardLeaf data).eval c = .ok (digest (Bytes.ofWord (digest bs))) := by
  simp only [standardLeaf, Expr.asWord, Expr.packBE, Expr.keccak, evm_simp, value, digest,
    Bytes.bigEndian_word]

theorem bit_ok {bits i : Expr Ty.denote .u256} {w k : U256}
    (hw : bits.eval c = .ok w) (hi : i.eval c = .ok k) :
    (bit bits i).eval c = .ok (w.getLsbD k.toNat) := by
  simp only [bit, evm_simp, hw, hi]
  change Except.ok (decide ((w >>> k.toNat) &&& 1 = 1)) = _
  rw [Bitmap.low_bit, BitVec.getLsbD_ushiftRight, Nat.add_zero]

variable {idx : Expr Ty.denote .u256} {index : U256}
    {siblings : Expr Ty.denote (.array .bytes32)} {xs : List U256}

private theorem path_step (ok : Computes hash join) (key : idx.eval c = .ok index)
    (proof : siblings.eval c = .ok xs) (i : Nat) (width : i < 2^256) (x sibling : U256)
    (atLevel : xs[i]? = some sibling) :
    ((do
      let sib ← val (ι := ι) (siblings.item (.var (BitVec.ofNat 256 i)))
      return parent hash (bit idx (.var (BitVec.ofNat 256 i))) (.var x) sib).toStmt.run c s =
      .ok (ordered join (index.getLsbD i) x sibling, s)) := by
  have side := bit_ok (i := .var (BitVec.ofNat 256 i)) key (by rfl)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt width] at side
  have step := parent_ok (a := .var x) (b := .var sibling) ok side rfl rfl
  simp only [Code.toStmt, Code.bind_apply, val, Code.stmt, Stmt.run, Expr.item, Expr.eval,
    proof, BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width, atLevel, Except.ok_bind,
    Except.pure_eq, Code.pure_apply, step]

private theorem walk {step : Nat → U256 × State → Except Failure (U256 × State)}
    (width : xs.length < 2^256)
    (move : ∀ i acc sibling, i < 2^256 → xs[i]? = some sibling →
      step i (acc, s) = .ok (ordered join (index.getLsbD i) acc sibling, s))
    (rest : List U256) (level : Nat) (current : U256) (pos : xs.drop level = rest) :
    iterate step rest.length level (current, s) =
      .ok (rebuild join index level current rest, s) := by
  induction rest generalizing level current with
  | nil => rfl
  | cons sibling rest ih =>
    have atLevel : xs[level]? = some sibling := by
      rw [← List.head?_drop, pos]
      rfl
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp atLevel
    simp only [List.length_cons, iterate, move level current sibling (by omega) atLevel,
      Except.ok_bind, rebuild]
    apply ih
    rw [← List.drop_drop, pos]
    rfl

theorem path_run (ok : Computes hash join) (key : idx.eval c = .ok index)
    (leaf : a.eval c = .ok x) (proof : siblings.eval c = .ok xs)
    (width : xs.length < 2^256) {ρ : Ty} (k : Expr Ty.denote .bytes32 → Stmt Ty.denote ι ρ) :
    (path hash idx a siblings ρ k).run c s =
      (k (.var (rebuild join index 0 x xs))).run c s := by
  simp only [path, forRange, Expression.exact, Code.stmt, Stmt.run, Expr.count, Expr.eval, proof, leaf,
    UnOp.eval, Except.pure_eq, Except.ok_bind, BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
  erw [walk (s := s) (join := join) (index := index) width
    (fun i acc sib bound atLevel => path_step ok key proof i bound acc sib atLevel)
    xs 0 x (List.drop_zero ..)]
  rfl

theorem binary_run (ok : Computes hash join) (root : b.eval c = .ok y)
    (leaf : a.eval c = .ok x) (proof : siblings.eval c = .ok xs)
    (width : xs.length < 2^256) :
    (binary (ι := ι) hash b a siblings).toStmt.run c s =
      .ok (decide (rebuild (sortPair join) 0 0 x xs = y), s) := by
  unfold binary Code.toStmt
  rw [Code.bind_apply, path_run (sorted_ok ok) (index := 0) rfl leaf proof width]
  simp only [evm_simp, root]

theorem perfect_run (ok : Computes hash join) (root : b.eval c = .ok y)
    (key : idx.eval c = .ok index) (leaf : a.eval c = .ok x)
    (proof : siblings.eval c = .ok xs) (height : Height)
    (width : xs.length < 2^256) :
    (perfect (ι := ι) height hash b idx a siblings).toStmt.run c s =
      if xs.length = height.val ∧ index >>> height.val = 0 then
        .ok (decide (rebuild join index 0 x xs = y), s)
      else .error (.error Error.InvalidProof.decl []) := by
  have guard : ((siblings.count.eq (depth height)).and ((idx >>> depth height).eq 0)).eval c =
      .ok (decide (xs.length = height.val ∧ index >>> height.val = 0)) := by
    have fits : height.val < 2^256 := by omega
    have idx' : (BitVec.ofNat 256 height.val).toNat = height.val := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    have same : BitVec.ofNat 256 xs.length = BitVec.ofNat 256 height.val ↔
        xs.length = height.val := by
      rw [← BitVec.toNat_inj, idx', BitVec.toNat_ofNat, Nat.mod_eq_of_lt width]
    simp only [depth, HShiftRight.hShiftRight, ShiftRight.shiftRight, Expr.count, evm_simp,
      proof, key, idx', same]
    by_cases h : xs.length = height.val <;> simp [h]
  unfold perfect Code.toStmt
  simp only [Code.bind_apply, requireElse, Stmt.run, guard, Except.ok_bind, decide_eq_true_eq]
  split
  · rw [path_run ok key leaf proof width]
    simp only [evm_simp, root]
  · rfl

end Omegyu.Std.Merkle
