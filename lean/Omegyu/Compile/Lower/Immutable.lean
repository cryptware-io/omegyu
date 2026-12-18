import Omegyu.Compile.Lower.Basic

/-!
# Constructor values in deployed code

Append one word per immutable after the assembled runtime. The constructor
copies only the executable prefix, then writes the values in declaration
order. A reader takes a single word from the code of the current frame,
including when an implementation runs in a different account.
-/

namespace Omegyu.Compile.Immutable

/-- The constructor sees the end of the executable runtime at `codeEnd`.
The entire result must fit in scratch memory. -/
def install (size : Nat) (values : List Ir.Expr) : Ir.Code :=
  .codecopy (lit 0) (.bin .sub (.env .codeEnd) (lit size)) (lit size) <|
    storeWords size values (.ret (lit 0) (lit (size + 32 * values.length)))

/-- At runtime `codeEnd` points to the first immutable. Reading one
clobbers just the first scratch word. -/
def read (index : Nat) (v : Ir.Var) (rest : Ir.Code) : Ir.Code :=
  .codecopy (lit 0) (plus (.env .codeEnd) (32 * index)) (lit 32) <|
    .mload v (lit 0) rest

end Omegyu.Compile.Immutable
