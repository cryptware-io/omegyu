import Omegyu.Std.Crypto.Merkle.PathLaw

/-! # Bagging mountain-range peaks in the compiled handler -/

namespace Omegyu.Std.Merkle.MountainRange

variable {ι : Operand} {hash : Hash} {join : Join} {c : Context} {s : State}

private theorem splitCount (n : Nat) : peakCount n = n%2 + peakCount (n/2) := by
  rw [peakCount.eq_def]
  split
  · next h => subst n; simp [peakCount]
  · rfl

/-- Clearing the least significant set bit consumes exactly one peak. -/
theorem clear_low (n : Nat) (nonzero : n ≠ 0) :
    peakCount n = peakCount (n &&& (n-1)) + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have zero : (n &&& (n-1)) % 2 = 0 := by
      have bits := Nat.testBit_and n (n-1) 0
      rw [Bool.eq_iff_iff] at bits
      simp only [Nat.testBit_zero, Bool.and_eq_true, decide_eq_true_eq] at bits
      omega
    rw [splitCount n, splitCount (n &&& (n-1)), zero, Nat.and_div_two]
    by_cases even : n%2 = 0
    · rw [show (n-1)/2 = n/2 - 1 by omega, ih (n/2) (by omega) (by omega), even]
      omega
    · rw [show (n-1)/2 = n/2 by omega, Nat.and_self]
      omega

private theorem xor_peak (a b : Nat) (same : a + 1 = b) (odd : b % 2 = 1) :
    a ^^^ b = 1 := by
  have low := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero, show a % 2 = 0 by omega, odd] at low
  have high : (a ^^^ b) / 2 = 0 := by
    rw [Nat.xor_div_two, show a/2 = b/2 by omega, Nat.xor_self]
  have : (a ^^^ b) % 2 = 1 := of_decide_eq_true low
  omega

private def step (hash : Hash) (c : Context) (xs : List U256)
    (i : Nat) (p : (Ty.of Peaks).denote × State) :=
  (addLeft (ι := ι) hash (.var xs) (.var (asIndex i)) (.var p.1)).toStmt.run c p.2

private theorem move (ok : Computes hash join) (xs : List U256) (i : Nat)
    (left acc n : U256) (fits : i < 2^256) (atIndex : xs[i]? = some left) (live : n ≠ 0) :
    step (ι := ι) hash c xs i ((n, acc, ()), s) =
      .ok ((n &&& (n-1), join left acc, ()), s) := by
  let p : Peaks.Expr Ty.denote := .var (n, acc, ())
  have seen : p.remaining.eval c = .ok n := rfl
  have value : p.digest.eval c = .ok acc := rfl
  have entry : (Expr.item (τ := .bytes32) (.var xs) (.var (asIndex i))).eval c = .ok left := by
    simp [evm_simp, Expr.item, asIndex_nat _ fits, atIndex]
  have pair := ok entry value
  dsimp only [p] at seen pair
  unfold step addLeft Code.toStmt
  dsimp only [Bind.bind, Pure.pure, val, Code.stmt, requireElse]
  simp [evm_simp, seen, pair, Peaks.Expr.mk]

  refine ⟨live, (n-1 : U256), ⟨?_, rfl⟩, rfl⟩
  change 1 ≤ n.toNat
  exact Nat.pos_of_ne_zero fun e => live (BitVec.eq_of_toNat_eq e)

private theorem bag_loop (ok : Computes hash join) (xs : List U256) (fits : xs.length < 2^256)
    (rest : List U256) (i : Nat) (acc n : U256)
    (size : rest.length = peakCount n.toNat) (below : xs.drop i = rest) :
    iterate (step (ι := ι) hash c xs) rest.length i ((n, acc, ()), s) =
      .ok ((0, rest.foldl (fun r l => join l r) acc, ()), s) := by
  induction rest generalizing i acc n with
  | nil =>
    have empty : n = 0 := by
      by_cases zero : n.toNat = 0
      · exact BitVec.eq_of_toNat_eq zero
      have h := clear_low n.toNat zero
      simp only [List.length_nil] at size
      omega
    rw [empty]
    rfl
  | cons x rest ih =>
    have live : n.toNat ≠ 0 := by
      intro empty
      simp [empty, peakCount] at size
    have here : xs[i]? = some x := by rw [← List.head?_drop, below]; rfl
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp here
    rw [List.length_cons, iterate, move ok xs i x acc n (by omega) here (fun eq => live (congrArg BitVec.toNat eq)),
      Except.ok_bind, List.foldl_cons]
    apply ih
    · rw [BitVec.toNat_and, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ n.toNat; omega)]
      rw [List.length_cons, clear_low n.toNat live] at size
      exact Nat.succ.inj size
    · rw [← List.drop_drop, below]
      rfl


private theorem alignment (p : Proof) (index leaves : U256) (valid : p.valid leaves.toNat index) :
    let h := p.siblings.length
    let above := leaves >>> h
    h < 256 ∧ ((index >>> h) ^^^ above) = 1 ∧
    decide ((above <<< h) ≠ leaves) = p.right.isSome ∧
    p.left.length = peakCount (above >>> 1).toNat := by
  obtain ⟨_, fits, adjacent, odd, bagged, left⟩ := valid
  dsimp only
  have height : p.siblings.length < 256 := by
    apply Nat.lt_of_not_ge
    intro far
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) far
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le fits le)] at adjacent
    exact Nat.succ_ne_zero _ adjacent
  refine ⟨height, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    exact xor_peak _ _ adjacent odd
  · rw [bagged]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, ne_eq]
    rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm]
    have bounded := Nat.mul_div_le leaves.toNat (2^p.siblings.length)
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bounded fits), Nat.mod_eq_sub_mul_div]
    omega
  · rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    exact left


/-- On a well-shaped opening, the handler accepts exactly the root
recovered from the leaf, its peak, the other peaks and the leaf count. -/
theorem verify_run (ok : Computes hash join) (root leaves index : U256) (p : Proof)
    (valid : p.valid leaves.toNat index) (width : p.left.length < 2^256) :
    (verify (ι := ι) hash (.var root) (.var leaves) (.var index) (.var p.leaf) (.var p.siblings)
      (.var (p.right.getD 0)) (.var p.left)).toStmt.run c s =
        .ok (decide (p.recover leaves.toNat index join = root), s) := by
  obtain ⟨height, peak, bagged, left⟩ := alignment p index leaves valid
  have shorter : p.siblings.length < 2^256 := by omega
  have inside : index < leaves := BitVec.lt_def.mpr valid.1
  have h : (BitVec.ofNat 256 p.siblings.length).toNat = p.siblings.length := asIndex_nat _ shorter
  unfold verify Code.toStmt
  simp only [Code.bind_apply, val, Code.stmt, Stmt.run, Except.ok_bind, Except.pure_eq,
    Expr.count, Expr.eval, UnOp.eval, requireElse, BinOp.eval, Expr.shr_def, h, Expr.lt,
    Expr.xor_def, Expr.eq, peak, inside, decide_true, show (1 : U256) = 1#256 from rfl, ite_true]
  rw [path_run (c := c) ok (index := index) rfl (x := p.leaf) rfl (xs := p.siblings)
    rfl shorter]

  have right : ((!decide ((leaves >>> p.siblings.length) <<< p.siblings.length = leaves))) =
      p.right.isSome := by simpa only [decide_not, ne_eq] using bagged
  let leaf := rebuild join index 0 p.leaf p.siblings
  let top := leaves >>> p.siblings.length
  have ran := bag_loop (ι := ι) (s := s) (c := c) ok p.left width p.left 0
    (addPeak join p.right leaf) (top >>> 1) left (List.drop_zero ..)
  have pair := ok (c := c) (l := .var leaf) (r := .var (p.right.getD 0))
    (x := leaf) (y := p.right.getD 0) rfl rfl
  simp only [Stmt.run, Expr.ne, Expr.not, Expr.eq, Expr.eval, Expr.shl_def, BinOp.eval, UnOp.eval,
    Except.pure_eq, Except.ok_bind, h, ite_eq_left height, right]

  have canonical : (if p.right.isSome = true then .ok true
      else (do
        let a ← (Expr.asWord (V := Ty.denote) (.var (p.right.getD 0))).eval c
        pure (decide (a = 0#256)))) = Except.ok true := by
    cases p.right <;> rfl
  have includeRight (k : Expr Ty.denote .bytes32 → Stmt Ty.denote ι .bool) :
      (branch (.var p.right.isSome)
        (val (hash (.var leaf) (.var (p.right.getD 0)))) (val (.var leaf)) .bool k).run c s =
      (k (.var (addPeak join p.right leaf))).run c s := by
    cases side : p.right with
    | none => rfl
    | some b =>
      rw [side] at pair
      simp only [branch, Expression.exact, Code.stmt, val, Code.toStmt, Stmt.run, Expr.eval, Except.pure_eq,
        Except.ok_bind, Option.isSome_some, ite_true, pair]
      rfl
  simp only [Except.pure_eq] at canonical
  simp only [canonical, Except.ok_bind, ite_true]
  erw [includeRight]
  dsimp only [Bind.bind, Pure.pure, forRange, Expression.exact, requireElse, Code.stmt]
  simp only [Stmt.run, Expr.eval, Except.pure_eq, Except.ok_bind, Peaks.Expr.mk, UnOp.eval,
    BinOp.eval]

  have leftSize : (BitVec.ofNat 256 p.left.length).toNat = p.left.length := asIndex_nat _ width
  rw [leftSize]
  unfold step asIndex top at ran
  erw [ran]
  simp [evm_simp, Peaks.Expr.remaining, Peaks.Expr.digest, Values.get, commit, raw,
    Expr.asWord, Expr.packBE, Expr.keccak, Proof.recover, commitment, digest, leaf]
  refine ⟨rfl, ?_⟩
  simp only [Ty.denote]

end Omegyu.Std.Merkle.MountainRange
