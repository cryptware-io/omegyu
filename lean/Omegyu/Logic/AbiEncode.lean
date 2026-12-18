import Omegyu.Dsl.Notation
import Omegyu.Logic.Wire

/-! # Constructor arguments and calldata for a typed signature

In isolated runs with a passing control, encoding the empty string for
all arguments broke `abiEncode_ok`. Taking a fifth byte in the selector
broke `Sig.calldata_ok`.
-/

namespace Omegyu

theorem Expr.eval_tupleOf (c : Context) {ts : List Ty} (args : Args Ty.denote ts) :
    (Expr.tupleOf args).eval c = args.values c := by
  induction ts with
  | nil => cases args; rfl
  | cons t ts ih =>
    obtain ⟨x, xs⟩ := args
    simp only [Expr.tupleOf, Expr.eval, ih, Args.values]

theorem abiEncode_ok (c : Context) {ts : List Ty} (args : Args Ty.denote ts) :
    (abiEncode args).eval c =
      (args.values c).map fun xs => (wordBytes (Values.encode ts xs)).data.toList := by
  simp only [abiEncode, Expr.eval, Expr.eval_tupleOf, toList_wordBytes]
  cases args.values c <;> rfl

theorem Sig.calldata_ok (sig : Sig) (c : Context) (args : Args Ty.denote sig.params) :
    (sig.calldata args).eval c = (args.values c).map fun xs =>
      (Request.method sig (Values.encode sig.params xs)).data.data.toList := by
  simp only [Sig.calldata, Expr.eval, abiEncode_ok, Request.data, ByteArray.data_append,
    Array.toList_append]
  cases args.values c <;> rfl

end Omegyu
