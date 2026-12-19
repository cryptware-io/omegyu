import Omegyu
import Omegyu.Check
import Tests.Unit

/-!
# Numerals that fit their type

A numeral is a constant of the type it is written at, and Lean refuses one
that does not fit, as Solidity refuses a literal: below `2 ^ n` for
`uint n`, below `2 ^ (n - 1)` for `int n`, and `-k` at least
`-2 ^ (n - 1)`.  `-(-k)` is `k`, so `-(-128)` is refused at `int8` as
`128` is.  A constant negated at run time overflows at the least value as
Solidity's `-x` does.
-/

namespace Tests.Literals

open Omegyu Omegyu.Dsl Omegyu.Check

variable {V : Ty → Type}

example : Expr V Ty.u8 := 255
example : Expr V Ty.u256 :=
  115792089237316195423570985008687907853269984665640564039457584007913129639935
example : Expr V Ty.i8 := 127
example : Expr V Ty.i8 := -128
example : Expr V Ty.i8 := -(-127)
example : Expr V .address := 0xffffffffffffffffffffffffffffffffffffffff
example (x : Expr V Ty.i8) : Expr V Ty.i8 := x + -5
example : Int := -(-5)

/--
error: failed to synthesize instance of type class
  OfNat (Expr V Ty.u8) 256
numerals are polymorphic in Lean, but the numeral `256` cannot be used in a
context where the expected type is
  Expr V Ty.u8
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
example : Expr V Ty.u8 := 256

/--
error: failed to synthesize instance of type class
  OfNat (Expr V Ty.i8) 128
numerals are polymorphic in Lean, but the numeral `128` cannot be used in a
context where the expected type is
  Expr V Ty.i8
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
example : Expr V Ty.i8 := 128

/--
error: failed to synthesize instance of type class
  Positive (2 ^ (8 - 1) + 1 - 129)

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
example : Expr V Ty.i8 := -129

/--
error: failed to synthesize instance of type class
  OfNat (Expr V Ty.i8) 128
numerals are polymorphic in Lean, but the numeral `128` cannot be used in a
context where the expected type is
  Expr V Ty.i8
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
example : Expr V Ty.i8 := -(-128)

/--
error: failed to synthesize instance of type class
  OfNat (Expr V Ty.address) 1461501637330902918203684832716283019655932542976
numerals are polymorphic in Lean, but the numeral
`1461501637330902918203684832716283019655932542976` cannot be used in a
context where the expected type is
  Expr V Ty.address
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
example : Expr V .address := 0x10000000000000000000000000000000000000000

/--
error: failed to synthesize instance of type class
  OfNat (Expr V Ty.u8) 256
numerals are polymorphic in Lean, but the numeral `256` cannot be used in a
context where the expected type is
  Expr V Ty.u8
due to the absence of the instance above

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
example (x : Expr V Ty.u8) : Expr V Ty.u8 := x + 256

/-- The least `int8` negated: a constant, so not folded, but an overflow. -/
def negLeast : Method .unit :=
  .returning "negLeast" [] Ty.i8 do
    let least : Expr _ Ty.i8 := -128
    pure (-least)

/-- The greatest negated twice, folded. -/
def twice : Method .unit := .returning "twice" [] Ty.i8 (pure (-(-127)))

def contract : Contract := (Module.ofMethods [negLeast, twice]).deployed "Literals"

def negated : Test :=
  { name := "literals: the least constant negated overflows, as the meaning"
    check := do
      let net ← Net.new.deploy contract 0xa11ce 0x11 ()
      let (net, ended) ← net.send 0xa11ce 0x11 negLeast.sig []
      expect "the least negated" ended (.reverted (Failure.panic 0x11).data)
      let (_, ended) ← net.send 0xa11ce 0x11 twice.sig []
      expect "127 negated twice" ended (.returned (wordBytes [127])) }

def tests : List Test := [negated]

end Tests.Literals
