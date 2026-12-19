import Omegyu.Std.Crypto.Merkle.PathLaw

/-! # Compressed witnesses recover the same root as the expanded path. -/

namespace Omegyu.Std.Merkle.Sparse

variable {ι : Operand} {hash : Hash} {join : Join} {c : Context} {s : State}

theorem entry_ok (key value : U256) :
    (entry (.var key) (.var value)).eval c = .ok (entryHash key value) := by
  simp [entry, Expr.asWord, Expr.packBE, Expr.keccak, raw, evm_simp, entryHash, digest]

private def step (hash : Hash) (c : Context) (key mask : U256) (xs : List U256)
    (i : Nat) (p : (Ty.of Cursor).denote × State) :=
  (advance (ι := ι) hash (.var key) (.var mask) (.var xs) (.var (asIndex i)) (.var p.1)).toStmt.run
    c p.2

private theorem move (ok : Computes hash join) (key mask digest vacant sibling : U256)
    (xs : List U256) (i used : Nat) (bound : i < 256) (fits : xs.length < 2^256)
    (valid : if mask.getLsbD i then xs[used]? = some sibling ∧ sibling ≠ vacant
      else sibling = vacant) :
    step (ι := ι) hash c key mask xs i ((digest, vacant, asIndex used, ()), s) =
      .ok ((ordered join (key.getLsbD i) digest sibling, join vacant vacant,
        asIndex (if mask.getLsbD i then used+1 else used), ()), s) := by
  let p : Cursor.Expr Ty.denote := .var (digest, vacant, asIndex used, ())
  have bitAt (x : U256) :
      (bit (.var x) (.var (asIndex i))).eval c = .ok (x.getLsbD i) := by
    have result := bit_ok (bits := .var x) (w := x) (i := .var (asIndex i))
      (c := c) (k := asIndex i) rfl rfl
    rwa [asIndex_nat _ (show i < 2^256 by omega)] at result
  have hu : p.used.eval c = .ok (asIndex used) := rfl
  have hv : p.vacant.eval c = .ok vacant := rfl
  have hd : p.digest.eval c = .ok digest := rfl
  have parentHash := parent_ok (b := .var sibling) ok (bitAt key) hd (y := sibling) rfl
  have defaultHash := ok hv hv
  unfold step advance Code.toStmt
  dsimp only [p] at hu hv hd parentHash defaultHash
  dsimp only [Bind.bind, Pure.pure, val, branch, Expression.exact, Code.toStmt, Code.stmt, requireElse]
  simp only [Stmt.run, bitAt, Except.ok_bind, Except.pure_eq]
  cases flag : mask.getLsbD i
  · simp only [flag, Bool.false_eq_true, ite_false] at valid
    subst sibling
    simp [evm_simp, hv, hu, defaultHash, parentHash, Cursor.Expr.mk]
  · simp only [flag, ite_true] at valid
    obtain ⟨inside, atUsed⟩ := List.getElem?_eq_some_iff.mp valid.1
    have count : asIndex used < asIndex xs.length := by
      rw [BitVec.lt_def, asIndex_nat used (by omega), asIndex_nat _ fits]
      exact inside
    change asIndex used < BitVec.ofNat 256 xs.length at count
    have hu' := asIndex_nat used (show used < 2^256 by omega)
    simp [evm_simp, hv, hu, defaultHash, parentHash, Expr.count, count, Expr.item, Cursor.Expr.mk,
      hu', valid.1, valid.2]

    change used + 1 % 2^256 < 2^256 ∧ _
    constructor
    · omega
    · rw [asIndex, asIndex, BitVec.ofNat_add]
      rfl

private def emptyAt (join : Join) (vacant : U256) : Nat → U256
  | 0 => vacant
  | n+1 => emptyAt join (join vacant vacant) n

private theorem expand_loop (ok : Computes hash join) (key mask : U256)
    (xs : List U256) (fits : xs.length < 2^256) (h i used : Nat)
    (bound : i + h ≤ 256) (read : used ≤ xs.length) (vacant current : U256)
    (path : List U256)
    (valid : expand join vacant h (mask.toNat / 2^i) (xs.drop used) = some path) :
    iterate (step (ι := ι) hash c key mask xs) h i ((current, vacant, asIndex used, ()), s) =
      .ok ((rebuild join key i current path, emptyAt join vacant h, asIndex xs.length, ()), s) := by
  induction h generalizing i used vacant current path with
  | zero =>
    simp only [expand] at valid
    split at valid
    · next done =>
      obtain ⟨_, unused⟩ := done
      have len := congrArg List.length unused
      simp only [List.length_drop, List.length_nil] at len
      rw [show used = xs.length by omega]
      cases valid
      rfl
    · contradiction
  | succ h ih =>
    have maskBit : mask.getLsbD i = decide (mask.toNat / 2^i % 2 = 1) :=
      Nat.testBit_eq_decide_div_mod_eq
    rw [expand.eq_def] at valid
    dsimp only at valid
    by_cases empty : mask.toNat / 2^i % 2 = 0
    · have flag : mask.getLsbD i = false := by rw [maskBit, empty]; rfl
      simp only [empty, ite_true] at valid
      cases next : expand join (join vacant vacant) h (mask.toNat / 2^i / 2) (xs.drop used) with
      | none => rw [next] at valid; contradiction
      | some rest =>
        rw [next] at valid
        cases valid
        rw [iterate, move ok key mask current vacant vacant xs i used (by omega) fits
          (by simp [flag]), Except.ok_bind, rebuild, emptyAt]
        simp only [flag, Bool.false_eq_true, ite_false]
        apply ih (i+1) used (by omega) read
        rwa [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    · have flag : mask.getLsbD i = true := by rw [maskBit, decide_eq_true_eq]; omega
      rw [ite_eq_right empty] at valid
      cases drop : xs.drop used with
      | nil => rw [drop] at valid; contradiction
      | cons a tail =>
        rw [drop] at valid
        by_cases diff : a = vacant
        · simp [guard, diff] at valid
          cases valid
        simp only [guard, diff, ne_eq, not_false_eq_true, ite_true, pure_bind] at valid
        cases next : expand join (join vacant vacant) h (mask.toNat / 2^i / 2) tail with
        | none => rw [next] at valid; contradiction
        | some rest =>
          rw [next] at valid
          cases valid
          have atUsed : xs[used]? = some a := by rw [← List.head?_drop, drop]; rfl
          obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp atUsed
          rw [iterate, move ok key mask current vacant a xs i used (by omega) fits
            (by simp [flag, atUsed, diff]), Except.ok_bind, rebuild, emptyAt]
          simp only [flag, ite_true]
          apply ih (i+1) (used+1) (by omega) lt
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← List.drop_drop, drop]
          exact next


theorem verify_run (ok : Computes hash join) (height : Height)
    (root key leaf : U256) (p : Proof) (full : List U256)
    (keyFits : key >>> height.val = 0) (maskFits : p.mask >>> height.val = 0)
    (fits : p.siblings.length < 2^256) (valid : p.decode height join = some full)
    {x : Expr Ty.denote .bytes32} (value : x.eval c = .ok leaf) :
    (verify (ι := ι) height hash (.var root) (.var key) x (.var p.mask) (.var p.siblings)).toStmt.run
      c s =
      .ok (decide (rebuild join key 0 leaf full = root), s) := by
  have count : (BitVec.ofNat 256 height.val).toNat = height.val := asIndex_nat _ (by omega)
  have passed (w : U256) (bound : w >>> height.val = 0) :
      (Expr.eq (Expr.var (V := Ty.denote) (τ := .u256) w >>> depth height) 0).eval c = .ok true := by
    change BitVec.ushiftRight w height.val = 0#256 at bound
    simp only [depth, HShiftRight.hShiftRight, ShiftRight.shiftRight, evm_simp, count, bound]
    rfl
  have ran := expand_loop (ι := ι) (c := c) (s := s) ok key p.mask p.siblings fits height.val 0 0
    (by omega) (by omega) 0 leaf full (by simpa [Proof.decode] using valid)
  unfold verify Code.toStmt
  dsimp only [Bind.bind, Pure.pure, forRange, Expression.exact, requireElse, Code.stmt]
  simp only [Stmt.run, passed key keyFits, passed p.mask maskFits,
    Expr.eval, Except.ok_bind, Except.pure_eq, ite_true, Cursor.Expr.mk, value]

  simp only [depth, Expr.eval, Except.pure_eq, Except.ok_bind, count]
  unfold step asIndex at ran
  erw [ran]
  simp [evm_simp, Cursor.Expr.used, Cursor.Expr.digest, Expr.count, Values.get]

end Omegyu.Std.Merkle.Sparse
