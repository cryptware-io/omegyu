import Omegyu.Dsl.Notation

/-!
# Supplying arguments

An empty argument list is unit. One argument stands alone. Several form
an ordinary Lean tuple. A tuple-valued EVM expression stays one argument.
The wire order and types are fixed before the compiler sees the program.
-/

namespace Omegyu

variable {V : Ty → Type} {ts : List Ty} {α : Type}

/-- Apply a curried operation to its wire arguments, in order. -/
@[evm_simp] def Curried.apply : {ts : List Ty} → Curried V α ts → Args V ts → α
  | [], f, _ => f
  | _ :: _, f, (x, xs) => Curried.apply (f x) xs

namespace Args

def Input (V : Ty → Type) : List Ty → Type
  | [] => Unit
  | [t] => Expr V t
  | t :: u :: us => Expr V t × Input V (u :: us)

@[evm_simp] def collect : {ts : List Ty} → Input V ts → Args V ts
  | [], _ => ()
  | [_], x => (x, ())
  | _ :: _ :: _, (x, xs) => (x, collect xs)

def group : {ts : List Ty} → Args V ts → Input V ts
  | [], _ => ()
  | [_], (x, _) => x
  | _ :: _ :: _, (x, xs) => (x, group xs)

/-- Type inference can recover the wire signature, but cannot choose a
different order or encoding for the supplied expressions. -/
class Signature (α : Type) (V : Ty → Type) (ts : outParam (List Ty)) : Prop where
  eq : α = Input V ts

@[default_instance] instance : Signature Unit V [] := ⟨rfl⟩
@[default_instance] instance : Signature (Expr V t) V [t] := ⟨rfl⟩
@[default_instance] instance [tail : Signature α V (u :: us)] : Signature (Expr V t × α) V (t :: u :: us) :=
  ⟨congrArg (Prod (Expr V t)) tail.eq⟩

end Args

/-- Encode one expression or a tuple of arguments without a selector. -/
def ABI.encode [h : Args.Signature α V ts] (args : α) : Expr V .bytes :=
  abiEncode (Args.collect (ts := ts) (cast h.eq args))

/-- The interface supplies the types of the arguments and the selector. -/
def ABI.calldata (sig : Sig) (args : Args.Input V sig.params) : Expr V .bytes :=
  sig.calldata (Args.collect args)

end Omegyu
