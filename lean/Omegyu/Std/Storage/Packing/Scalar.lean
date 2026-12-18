import Omegyu.Std.Storage.Packing.Format
import Omegyu.Std.Storage.Packing.Range.Law
import Omegyu.Logic.Result

/-!
# Scalar formats

A scalar is stored in its own width even when the public ABI represents
it in a complete word. Checked indices keep their full ABI width on both
sides of a storage round trip.
-/

namespace Omegyu.Std.Packing

variable {τ : Ty} {n : Fin 257}

def Scalar.format (s : Scalar τ n) : Format τ where
  stop p := Range.stop p n
  advance p := Range.le_stop p n
  side := .unit
  Fits := s.Fits
  check := s.check
  put p x := Range.put n p (s.bits x)
  save _ := ()
  read p w _ := s.value (Range.read n p w)
  replace p e := Range.replace p (s.encode e)
  keep _ := .const ()
  extract p es _ := s.decode (Range.extract n p es)
  frame p x w := Range.frame _ p _ w
  congr same _ := congrArg s.value (Range.congr same)
  read_put p x ok w := by rw [Range.read_put, s.roundtrip _ ok]
  replace_eval ok value words p := Range.replace_eval p (s.encode_eval ok value) words
  keep_eval _ _ := rfl
  extract_eval _ words p := s.decode_eval (Range.extract_eval n p words)

namespace Format

/-- Keep a typed value in the side component, for example a byte string.
It consumes none of the bits used by its neighbors. -/
def direct (τ : Ty) : Format τ where
  stop := id
  advance p := Nat.le_refl p
  side := τ
  Fits _ := True
  check := .all fun _ => trivial
  put _ _ w := w
  save x := x
  read _ _ x := x
  replace _ _ es := es
  keep e := e
  extract _ _ e := e
  frame _ _ _ _ _ := rfl
  congr _ _ := rfl
  read_put _ _ _ _ := rfl
  replace_eval _ _ words _ := words
  keep_eval _ value := value
  extract_eval value _ _ := value

def uint (n : Fin 257) : Format (.uint n) := Scalar.format (n := n) {
  Fits := fun _ => True
  check := .all fun _ => trivial
  bits := id
  value := id
  encode := id
  decode := id
  roundtrip := fun _ _ => rfl
  encode_eval := fun _ h => h
  decode_eval := fun h => h }

def int (n : Fin 257) : Format (.int n) := Scalar.format (n := n) {
  Fits := fun _ => True
  check := .all fun _ => trivial
  bits := id
  value := id
  encode := fun e => .un (.cast (.int n) (.uint n)) e
  decode := fun e => .un (.cast (.uint n) (.int n)) e
  roundtrip := fun _ _ => rfl
  encode_eval := by
    intro c x e _ h
    simp only [Expr.eval, h, Except.ok_bind, UnOp.eval, Integer.ofInt, Integer.toInt,
      BitVec.ofInt_toInt]
    rfl
  decode_eval := by
    intro c x e h
    simp only [Expr.eval, h, Except.ok_bind, UnOp.eval, Integer.ofInt, Integer.toInt,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl }

def fixed (n : Fin 33) : Format (.fixed n) := Scalar.format (n := Ty.fixedBits n) {
  Fits := fun _ => True
  check := .all fun _ => trivial
  bits := id
  value := id
  encode := fun e => .un (.fixedToUint n rfl) e
  decode := fun e => .un (.uintToFixed n rfl) e
  roundtrip := fun _ _ => rfl
  encode_eval := by intro c x e _ h; rw [Expr.eval, h]; rfl
  decode_eval := by intro c x e h; rw [Expr.eval, h]; rfl }

def address : Format .address := Scalar.format (n := 160) {
  Fits := fun _ => True
  check := .all fun _ => trivial
  bits := id
  value := id
  encode := fun e => .un .addressToUint e
  decode := fun e => .un .uintToAddress e
  roundtrip := fun _ _ => rfl
  encode_eval := by intro c x e _ h; rw [Expr.eval, h]; rfl
  decode_eval := by intro c x e h; rw [Expr.eval, h]; rfl }

def bool : Format .bool := Scalar.format (n := 1) {
  Fits := fun _ => True
  check := .all fun _ => trivial
  bits := fun b => if b then 1 else 0
  value := fun w => decide (w = 1)
  encode := fun e => .un .boolToUint e
  decode := fun e => .bin .eq e (.const 1)
  roundtrip := by intro x _; cases x <;> rfl
  encode_eval := by intro c x e _ h; rw [Expr.eval, h]; rfl
  decode_eval := by intro c x e h; rw [Expr.eval, h]; rfl }

/-- Recursion uses a backward index into a single arena. Its storage
representation is checked before narrowing, independently of the check
that the edge lies in the earlier prefix. -/
def child : Format .u256 := Scalar.format (n := 64) {
  Fits := fun x => x.toNat < 2 ^ 64
  check := .test (fun e => .bin .lt e (.const (BitVec.ofNat 256 (2 ^ 64)))) (by
    intro c x e h
    exact ⟨decide (x.toNat < 2 ^ 64), by rw [Expr.eval, h]; rfl, decide_eq_true_iff⟩)
  bits := fun x => x.setWidth 64
  value := fun x => x.setWidth 256
  encode := fun e => .un (.cast (.uint 256) (.uint 64)) e
  decode := fun e => .un (.cast (.uint 64) (.uint 256)) e
  roundtrip := by
    intro x ok
    apply BitVec.eq_of_toNat_eq
    change ((x.setWidth 64).setWidth 256).toNat = x.toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt ok,
      Nat.mod_eq_of_lt x.isLt]
  encode_eval := by
    intro c x e _ h
    simp only [Expr.eval, h, Except.ok_bind, UnOp.eval, Integer.ofInt, Integer.toInt,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat]
    rfl
  decode_eval := by
    intro c x e h
    simp only [Expr.eval, h, Except.ok_bind, UnOp.eval, Integer.ofInt, Integer.toInt,
      BitVec.ofInt_natCast, BitVec.ofNat_toNat]
    rfl }

end Format
end Omegyu.Std.Packing
