import Omegyu.Dsl.Arguments
import Omegyu.Logic.AbiEncode

/-! # Preservation of argument order and ABI encoding -/

namespace Omegyu

variable {V : Ty → Type} {ι : Operand} {α : Type} {ts : List Ty}

theorem Curried.apply_ofArgs (f : Args V ts → Code V ι α) (args : Args V ts) :
    Curried.apply (Handler.ofArgs f) args = f args := by
  induction ts with
  | nil => cases args; rfl
  | cons t ts ih =>
    obtain ⟨x, xs⟩ := args
    exact ih (fun rest => f (x, rest)) xs

theorem Args.group_collect (args : Input V ts) : group (collect args) = args := by
  induction ts with
  | nil => cases args; rfl
  | cons _ ts ih =>
    cases ts with
    | nil => rfl
    | cons => exact congrArg (Prod.mk args.1) (ih args.2)

theorem Args.collect_group (args : Args V ts) : collect (group args) = args := by
  induction ts with
  | nil => cases args; rfl
  | cons _ ts ih =>
    cases ts with
    | nil => rfl
    | cons => exact congrArg (Prod.mk args.1) (ih args.2)

theorem ABI.encode_ok (c : Context) [h : Args.Signature α Ty.denote ts] (xs : α) :
    (ABI.encode xs).eval c =
      ((Args.collect (cast h.eq xs)).values c).map fun args =>
        (wordBytes (Values.encode ts args)).data.toList :=
  abiEncode_ok c _

theorem ABI.calldata_ok (c : Context) (sig : Sig) (xs : Args.Input Ty.denote sig.params) :
    (ABI.calldata sig xs).eval c =
      ((Args.collect xs).values c).map fun args =>
        (Request.method sig (Values.encode sig.params args)).data.data.toList :=
  sig.calldata_ok c _

end Omegyu
