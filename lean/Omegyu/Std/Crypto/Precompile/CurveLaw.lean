import Omegyu.Std.Crypto.Precompile.Curves
import Omegyu.Std.Crypto.Precompile.CoreLaw
import Omegyu.Logic.AbiEncode
import Omegyu.Logic.Abi

/-!
# Curve encodings and results at their native addresses

The oracle implements the specified native operation. In particular,
curve membership, field bounds and subgroup checks are native obligations.

Isolated well-typed mutations, with passing controls

* Reversing a pair, dropping the linear accumulator, reversing a merge or
  reversing the input failed `pairUp_ok`, `combine_ok` or `join_map`.
* Requesting the one-pair price for every BLS pairing broke `pairing_ok`.
* Reversing truth and accepting two failed `truth_ok` and `truth_reject`.
* Repeating a BN254 coordinate, redirecting addition, moving the scalar
  or swapping real and imaginary failed `point_ok`, `add_ok`, `mul_ok`
  or `pairing_ok`.
* Discarding the high limb failed `field_ok`. Allowing dirty padding
  failed `field_reject`. Repeating a coordinate failed both point
  decoders in their respective mutations.
* Replacing a pair's first argument with zero broke `PairWords.cons`.
  Reversing the input pairs broke `PairWords.encoded`. Replacing either
  MSM scalar with zero broke `g1Msm_ok` or `g2Msm_ok`. Reversing the
  pairing list broke BLS `pairing_ok`.
* Redirecting each BLS mapping or addition broke its success law.
-/

namespace Omegyu.Std.Precompile

open Internal

variable {ι : Operand}

/-- A continuation receives a result satisfying the postcondition with
the same state. This also covers records with several DSL expressions. -/
def Returns {α : Type} (c : Context) (st : State) (act : Code Ty.denote ι α) (post : α → Prop) :=
  ∀ ρ (k : α → Stmt Ty.denote ι ρ), ∃ a, post a ∧ (act ρ k).run c st = (k a).run c st

variable {c : Context} {st : State} {t : Target} {data : Expr Ty.denote .bytes} {bs : Bytes}

theorem Returns.bind {α β : Type} {act : Code Ty.denote ι α} {post : α → Prop}
    {next : α → Code Ty.denote ι β} {result : β → Prop} (first : Returns c st act post)
    (thenRun : ∀ a, post a → Returns c st (next a) result) :
    Returns c st (act >>= next) result := by
  intro ρ k
  obtain ⟨a, ha, run⟩ := first ρ (fun a => next a ρ k)
  obtain ⟨b, hb, done⟩ := thenRun a ha ρ k
  exact ⟨b, hb, run.trans done⟩

theorem Returns.pure {α : Type} {a : α} {post : α → Prop} (h : post a) :
    Returns (ι := ι) c st (pure a) post := fun _ _ => ⟨a, h, rfl⟩

theorem Returns.run {s : State} {α : Type} {act : Code Ty.denote ι α} {post : α → Prop}
    {ρ : Ty} {k : α → Stmt Ty.denote ι ρ} {result : Except Failure (ρ.denote × State)}
    (first : Returns c s act post) (rest : ∀ a, post a → (k a).run c s = result) :
    (act ρ k).run c s = result := by
  obtain ⟨a, h, next⟩ := first ρ k
  exact next.trans (rest a h)

theorem unpack_pack_inverse (ws : List U256) : Bytes.pack (Bytes.unpack ws) = ws := by
  unfold Bytes.pack
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, Bytes.length_unpack]; omega)
  intro i _ hi
  rw [List.getElem_map, List.getElem_range, Bytes.drop_unpack,
    List.drop_eq_getElem_cons hi, Bytes.unpack, List.flatMap_cons, Bytes.toWord_ofWord_append]

theorem chunk_at {ws : List U256} (value : data.eval c = .ok (Bytes.unpack ws))
    {i : Nat} (hi : i < ws.length) (small : i < 2 ^ 256) :
    (data.chunk (.const (BitVec.ofNat 256 i))).eval c = .ok ws[i] := by
  simp [Expr.chunk, evm_simp, value, unpack_pack_inverse]
  have eq : (BitVec.ofNat 256 i).toNat = i := Nat.mod_eq_of_lt small
  rw [eq, List.getElem?_eq_getElem hi]

theorem exactWords {terms : Nat} {ws : List U256} {size : Expr Ty.denote .u256}
    (arg : data.eval c = .ok bs) (reply : c.oracle.staticCall ⟨c.toEnv, grant t terms⟩ t.address bs st =
      (true, Bytes.unpack ws)) (len : size.eval c = .ok (BitVec.ofNat 256 (32 * ws.length))) :
    Returns c st (exactBytes (ι := ι) t data size terms)
      (fun out => out.eval c = .ok (Bytes.unpack ws)) :=
  fun _ k => exactBytes_ok (terms := terms) k arg reply (by rwa [Bytes.length_unpack])

theorem truth_ok {terms : Nat} {yes : Bool} (arg : data.eval c = .ok bs)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant t terms⟩ t.address bs st =
      (true, Bytes.ofWord (if yes then 1 else 0))) :
    (truth (ι := ι) t data terms).toStmt.run c st = .ok (yes, st) := by
  unfold truth Code.toStmt
  rw [Code.bind_apply, readWord_ok (terms := terms) _ arg reply]
  cases yes <;> rfl

theorem truth_reject {terms : Nat} {w : U256} (arg : data.eval c = .ok bs)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant t terms⟩ t.address bs st = (true, Bytes.ofWord w))
    (invalid : 1 < w.toNat) :
    (truth (ι := ι) t data terms).toStmt.run c st = .error (malformedAt t.address) := by
  unfold truth Code.toStmt
  rw [Code.bind_apply, readWord_ok (terms := terms) _ arg reply]
  simp [evm_simp, malformed]
  rw [ite_eq_right (by rw [BitVec.le_def]; exact Nat.not_le.mpr invalid)]
  rfl

inductive Encodes (c : Context) : List (Expr Ty.denote .bytes) → Bytes → Prop where
  | nil : Encodes c [] []
  | cons {x xs b bs} : x.eval c = .ok b → Encodes c xs bs → Encodes c (x :: xs) (b ++ bs)

theorem append_ok {x y : Expr Ty.denote .bytes} {a b : Bytes}
    (hx : x.eval c = .ok a) (hy : y.eval c = .ok b) :
    (x ++ y).eval c = .ok (a ++ b) := by simp [evm_simp, hx, hy]

theorem pairUp_ok {bs : Bytes} {xs : List (Expr Ty.denote .bytes)}
    (h : Encodes c xs bs) : Encodes c (pairUp xs) bs := by
  match xs with
  | [] => exact h
  | [_] => exact h
  | a :: b :: rest =>
    cases h with
    | cons ha h =>
      cases h with
      | cons hb tail =>
        rw [pairUp, ← List.append_assoc]
        exact .cons (append_ok ha hb) (pairUp_ok tail)
termination_by xs.length

theorem Encodes.linear {xs} (h : Encodes c xs bs) {a : Expr Ty.denote .bytes} {b : Bytes}
    (init : a.eval c = .ok b) :
    (xs.foldl (· ++ ·) a).eval c = .ok (b ++ bs) := by
  induction h generalizing a b with
  | nil => simpa using init
  | cons hx _ ih =>
    rw [List.foldl_cons, ← List.append_assoc]
    exact ih (append_ok init hx)

theorem Encodes.combine_ok {xs} (h : Encodes c xs bs) (fuel : Nat) :
    (combine fuel xs).eval c = .ok bs := by
  induction fuel generalizing xs bs with
  | zero =>
    cases h with
    | nil => rfl
    | cons ha h =>
      cases h with
      | nil => simpa [combine] using ha
      | cons hb tail => exact (Encodes.cons hb tail).linear ha
  | succ n ih =>
    cases h with
    | nil => rfl
    | cons ha h =>
      cases h with
      | nil => simpa [combine] using ha
      | cons hb tail =>
        rw [combine, ← List.append_assoc]
        exact ih (.cons (append_ok ha hb) (pairUp_ok tail))

theorem join_map {α : Type} (xs : List α) (f : α → Expr Ty.denote .bytes) (spec : α → List U256)
    (ok : ∀ a, (f a).eval c = .ok (Bytes.unpack (spec a))) :
    (join (xs.map f)).eval c = .ok (Bytes.unpack (xs.flatMap spec)) := by
  suffices h : Encodes c (xs.map f) (Bytes.unpack (xs.flatMap spec)) from h.combine_ok _
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, Bytes.unpack, List.flatMap_append]
    exact .cons (ok x) ih

namespace BN254

def g1 (p : Base) : G1 Ty.denote := ⟨.var p.x, .var p.y⟩
def g2 (p : Twist) : G2 Ty.denote :=
  ⟨⟨.var p.x.real, .var p.x.imaginary⟩, ⟨.var p.y.real, .var p.y.imaginary⟩⟩

def IsPoint (c : Context) (p : Base) (q : G1 Ty.denote) : Prop :=
  q.x.eval c = .ok p.x ∧ q.y.eval c = .ok p.y

theorem point_ok {p : Base} (arg : data.eval c = .ok bs)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant t 1⟩ t.address bs st = (true, Bytes.unpack [p.x, p.y])) :
    Returns c st (readPoint (ι := ι) t data) (IsPoint c p) := by
  refine (exactWords (size := 64) (terms := 1) arg reply rfl).bind fun out value => Returns.pure ?_
  exact ⟨chunk_at value (i := 0) (by simp) (by decide),
    chunk_at value (i := 1) (by simp) (by decide)⟩

theorem add_ok (a b p : Base) (reply : c.oracle.staticCall ⟨c.toEnv, grant .bn254Add 1⟩ 6
    (Bytes.unpack [a.x, a.y, b.x, b.y]) st = (true, Bytes.unpack [p.x, p.y])) :
    Returns c st (add (ι := ι) (g1 a) (g1 b)) (IsPoint c p) := by
  refine point_ok ?_ reply
  simp [encode, g1, evm_simp, Expr.packBE, Bytes.unpack]

theorem mul_ok (a p : Base) (k : U256) (reply : c.oracle.staticCall ⟨c.toEnv, grant .bn254Mul 1⟩ 7
    (Bytes.unpack [a.x, a.y, k]) st = (true, Bytes.unpack [p.x, p.y])) :
    Returns c st (mul (ι := ι) (g1 a) (.var k)) (IsPoint c p) := by
  refine point_ok ?_ reply
  simp [encode, g1, evm_simp, Expr.packBE, Bytes.unpack]

/-- EIP-197 transmits the imaginary coefficient first. -/
theorem pairing_ok (xs : List (Base × Twist)) (yes : Bool)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant .bn254Pairing xs.length⟩ 8
      (Bytes.unpack (xs.flatMap fun (a, b) =>
        [a.x, a.y, b.x.imaginary, b.x.real, b.y.imaginary, b.y.real])) st =
      (true, Bytes.ofWord (if yes then 1 else 0))) :
    (pairing (ι := ι) (xs.map fun (a, b) => (g1 a, g2 b))).toStmt.run c st = .ok (yes, st) := by
  refine truth_ok ?_ (by simpa only [List.length_map, Target.address] using reply)
  rw [List.map_map]
  apply join_map
  intro pair
  simp [encodePair, encode, g1, g2, evm_simp, Expr.packBE, Bytes.unpack]

end BN254

namespace BLS12381

def Field.words (a : Field) : List U256 := [a.high.setWidth 256, a.low]
def Extension.words (a : Extension) := a.c0.words ++ a.c1.words
def baseWords (p : Base) := p.x.words ++ p.y.words
def twistWords (p : Twist) := p.x.words ++ p.y.words

def IsField (c : Context) (a : Field) (b : Fp Ty.denote) : Prop := b.eval c = .ok (toVal a)
def IsG1 (c : Context) (p : Base) (q : G1 Ty.denote) : Prop := q.eval c = .ok (toVal p)
def IsG2 (c : Context) (p : Twist) (q : G2 Ty.denote) : Prop := q.eval c = .ok (toVal p)

theorem field_ok {i : Fin 7} {a : Field}
    (hi : (data.chunk (.const (BitVec.ofNat 256 i.val))).eval c = .ok (a.high.setWidth 256))
    (lo : (data.chunk (.const (BitVec.ofNat 256 (i.val + 1)))).eval c = .ok a.low) :
    Returns c st (readFp (ι := ι) t data i) (IsField c a) := by
  intro ρ k
  refine ⟨Field.Expr.mk ((.var (a.high.setWidth 256) : Expr Ty.denote .u256).resize)
      (data.chunk (.const (BitVec.ofNat 256 (i.val + 1)))), ?_, ?_⟩
  · have eq : ((a.high.setWidth 256).setWidth 128) = a.high := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth_of_le (by decide),
        Nat.mod_eq_of_lt a.high.isLt]
    simp [IsField, Field.Expr.mk, evm_simp, lo]
    change ((a.high.setWidth 256).setWidth 128, a.low, ()) = toVal a
    rw [eq]
    rfl
  · simp [readFp, evm_simp, hi]
    intro bad
    change 2 ^ 128 ≤ (a.high.setWidth 256).toNat at bad
    rw [BitVec.toNat_setWidth_of_le (by decide)] at bad
    exact absurd bad (Nat.not_le_of_lt a.high.isLt)

theorem field_reject {i : Fin 7} {w : U256} {ρ : Ty} (k : Fp Ty.denote → Stmt Ty.denote ι ρ)
    (hi : (data.chunk (.const (BitVec.ofNat 256 i.val))).eval c = .ok w)
    (dirty : 2 ^ 128 ≤ w.toNat) :
    (readFp t data i ρ k).run c st = .error (malformedAt t.address) := by
  simp [readFp, evm_simp, hi, malformed]
  rw [ite_eq_right (by rw [BitVec.lt_def]; exact Nat.not_lt.mpr dirty)]
  rfl

theorem point1_ok {terms : Nat} {p : Base} (arg : data.eval c = .ok bs)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant t terms⟩ t.address bs st =
      (true, Bytes.unpack (baseWords p))) :
    Returns c st (readPoint1 (ι := ι) t data terms) (IsG1 c p) := by
  refine (exactWords (size := 128) (terms := terms) arg reply rfl).bind fun out value => ?_
  have get := fun (i : Fin 4) => chunk_at value (i := i.val)
    (show i.val < (baseWords p).length from i.isLt) (by omega)
  refine (field_ok (a := p.x) (i := 0) (get 0) (get 1)).bind fun x hx => ?_
  refine (field_ok (a := p.y) (i := 2) (get 2) (get 3)).bind fun y hy => ?_
  refine Returns.pure ?_
  unfold IsField at hx hy
  simp [IsG1, Point.Expr.mk, evm_simp, hx, hy]
  rfl

theorem point2_ok {terms : Nat} {p : Twist} (arg : data.eval c = .ok bs)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant t terms⟩ t.address bs st =
      (true, Bytes.unpack (twistWords p))) :
    Returns c st (readPoint2 (ι := ι) t data terms) (IsG2 c p) := by
  refine (exactWords (size := 256) (terms := terms) arg reply rfl).bind fun out value => ?_
  have get := fun (i : Fin 8) => chunk_at value (i := i.val)
    (show i.val < (twistWords p).length from i.isLt) (by omega)
  refine (field_ok (a := p.x.c0) (i := 0) (get 0) (get 1)).bind fun x0 hx0 => ?_
  refine (field_ok (a := p.x.c1) (i := 2) (get 2) (get 3)).bind fun x1 hx1 => ?_
  refine (field_ok (a := p.y.c0) (i := 4) (get 4) (get 5)).bind fun y0 hy0 => ?_
  refine (field_ok (a := p.y.c1) (i := 6) (get 6) (get 7)).bind fun y1 hy1 => ?_
  refine Returns.pure ?_
  unfold IsField at hx0 hx1 hy0 hy1
  simp [IsG2, Point.Expr.mk, Extension.Expr.mk, evm_simp, hx0, hx1, hy0, hy1]
  rfl

section

variable {α β : Ty} {xs : List (Expr Ty.denote α × Expr Ty.denote β)} {ws : List U256}

/-- Each pair contributes the words of its first member followed by the
words of its second member. -/
def PairWords (c : Context) (xs : List (Expr Ty.denote α × Expr Ty.denote β))
    (ws : List U256) : Prop := (pairArgs xs).eval c = .ok ws

theorem PairWords.nil : PairWords (α := α) (β := β) c [] [] := rfl

theorem PairWords.cons {x : Expr Ty.denote α} {y : Expr Ty.denote β}
    {a : α.denote} {b : β.denote} (first : x.eval c = .ok a) (second : y.eval c = .ok b)
    (tail : PairWords c xs ws) :
    PairWords c ((x, y) :: xs) ((α.encode a ++ β.encode b) ++ ws) := by
  unfold PairWords at *
  simp only [pairArgs, List.length_cons, List.replicate_succ, List.flatten_cons,
    List.cons_append, List.nil_append, Args.eval, first, second, tail, List.append_assoc]
  rfl

theorem PairWords.map {ι : Type} (is : List ι) (x : ι → Expr Ty.denote α)
    (y : ι → Expr Ty.denote β) (a : ι → α.denote) (b : ι → β.denote)
    (first : ∀ i, (x i).eval c = .ok (a i)) (second : ∀ i, (y i).eval c = .ok (b i)) :
    PairWords c (is.map fun i => (x i, y i))
      (is.flatMap fun i => α.encode (a i) ++ β.encode (b i)) := by
  induction is with
  | nil => exact .nil
  | cons i is ih => exact .cons (first i) (second i) ih

theorem PairWords.literals {ι : Type} (is : List ι)
    (a : ι → α.denote) (b : ι → β.denote) :
    PairWords (α := α) (β := β) c (is.map fun i => (.var (a i), .var (b i)))
      (is.flatMap fun i => α.encode (a i) ++ β.encode (b i)) :=
  .map is _ _ a b (fun _ => rfl) (fun _ => rfl)

/-- For two static types, the ABI adds no offsets or lengths. -/
theorem PairWords.encoded (h : PairWords c xs ws) (ha : α.dynamic = false)
    (hb : β.dynamic = false) : (encodePairs xs).eval c = .ok (Bytes.unpack ws) := by
  have static (n : Nat) : Values.dynamic (List.replicate n [α, β]).flatten = false := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Values.dynamic, ha, hb, ih]
  unfold PairWords at h
  rw [← Args.encoded_static _ c (static _), Args.encoded_eq_encode] at h
  rw [encodePairs, abiEncode_ok]
  simp only [toList_wordBytes]
  cases value : (pairArgs xs).values c <;> simp [value, Except.map] at h ⊢
  exact congrArg Bytes.unpack h

end

theorem mapFp_ok (a : Field) (p : Base) (reply : c.oracle.staticCall ⟨c.toEnv, grant .mapFp 1⟩ 16
    (Bytes.unpack a.words) st = (true, Bytes.unpack (baseWords p))) :
    Returns c st (mapFp (ι := ι) (.var (toVal a))) (IsG1 c p) :=
  point1_ok rfl reply

theorem mapFp2_ok (a : Extension) (p : Twist) (reply : c.oracle.staticCall ⟨c.toEnv, grant .mapFp2 1⟩ 17
    (Bytes.unpack a.words) st = (true, Bytes.unpack (twistWords p))) :
    Returns c st (mapFp2 (ι := ι) (.var (toVal a))) (IsG2 c p) :=
  point2_ok rfl reply

theorem g1Add_ok (a b p : Base) (reply : c.oracle.staticCall ⟨c.toEnv, grant .g1Add 1⟩ 11
    (Bytes.unpack (baseWords a ++ baseWords b)) st = (true, Bytes.unpack (baseWords p))) :
    Returns c st (g1Add (ι := ι) (.var (toVal a)) (.var (toVal b))) (IsG1 c p) :=
  point1_ok rfl reply

theorem g1Msm_ok (xs : List (Base × U256)) (ne : xs ≠ []) (p : Base)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant .g1Msm xs.length⟩ 12
      (Bytes.unpack (xs.flatMap fun (a, k) => baseWords a ++ [k])) st =
        (true, Bytes.unpack (baseWords p))) :
    Returns c st (g1Msm (ι := ι) (xs.map fun (a, k) => (.var (toVal a), .var k)) (by simpa using ne))
      (IsG1 c p) := by
  refine point1_ok ?_ (by simpa only [List.length_map, Target.address] using reply)
  apply PairWords.encoded _ rfl rfl
  exact .literals xs (fun i => toVal i.1) (fun i => toVal i.2)

theorem g2Add_ok (a b p : Twist) (reply : c.oracle.staticCall ⟨c.toEnv, grant .g2Add 1⟩ 13
    (Bytes.unpack (twistWords a ++ twistWords b)) st = (true, Bytes.unpack (twistWords p))) :
    Returns c st (g2Add (ι := ι) (.var (toVal a)) (.var (toVal b))) (IsG2 c p) :=
  point2_ok rfl reply

theorem g2Msm_ok (xs : List (Twist × U256)) (ne : xs ≠ []) (p : Twist)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant .g2Msm xs.length⟩ 14
      (Bytes.unpack (xs.flatMap fun (a, k) => twistWords a ++ [k])) st =
        (true, Bytes.unpack (twistWords p))) :
    Returns c st (g2Msm (ι := ι) (xs.map fun (a, k) => (.var (toVal a), .var k)) (by simpa using ne))
      (IsG2 c p) := by
  refine point2_ok ?_ (by simpa only [List.length_map, Target.address] using reply)
  apply PairWords.encoded _ rfl rfl
  exact .literals xs (fun i => toVal i.1) (fun i => toVal i.2)

theorem pairing_ok (xs : List (Base × Twist)) (ne : xs ≠ []) (yes : Bool)
    (reply : c.oracle.staticCall ⟨c.toEnv, grant .blsPairing xs.length⟩ 15
      (Bytes.unpack (xs.flatMap fun (a, b) =>
      baseWords a ++ twistWords b)) st = (true, Bytes.ofWord (if yes then 1 else 0))) :
    (pairing (ι := ι) (xs.map fun (a, b) => (.var (toVal a), .var (toVal b)))
      (by simpa using ne)).toStmt.run c st = .ok (yes, st) := by
  refine truth_ok ?_ (by simpa only [List.length_map, Target.address] using reply)
  apply PairWords.encoded _ rfl rfl
  exact .literals xs (fun i => toVal i.1) (fun i => toVal i.2)

end BLS12381

end Omegyu.Std.Precompile
