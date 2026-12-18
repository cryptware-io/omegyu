import Omegyu
import Tests.Unit

/-!
# Values too large to address are not compiled

The codec computes where encoded values end with word arithmetic.  For a
head of `2 ^ 251` words that end wraps to the start, the size check passes
on any data, and reads past the end give zeros, which are valid booleans:
the code would accept data the meaning refuses.  `Codec.addressable`
refuses such types when the code is generated, for decoding from call
data, decoding from memory and encoding.

A fixed array of values of no words takes no memory at any count, but its
count is a word where the code compares or stores it: at an index known
only when the code runs, and as an array's count.  A count of `2 ^ 256`
would wrap to zero, so `counted` refuses it.
-/

namespace Tests.Addressable

open Omegyu Omegyu.Compile

/-- Whether generating the code failed with a message about `2 ^ 64`. -/
def refused (code : LowerM Ir.Code) : Except String Unit :=
  match code.run {} with
  | .ok _ => throw "the code was generated"
  | .error why => unless (why.splitOn "2 ^ 64").length > 1 do throw s!"another error: {why}"

/-- Whether generating the code succeeded. -/
def compiled (code : LowerM Ir.Code) : Except String Unit :=
  match code.run {} with
  | .ok _ => pure ()
  | .error why => throw why

/-- Whether generating the code failed with a message about `2 ^ 256`. -/
def uncounted (code : LowerM Ir.Code) : Except String Unit :=
  match code.run {} with
  | .ok _ => throw "the code was generated"
  | .error why => unless (why.splitOn "2 ^ 256").length > 1 do throw s!"another error: {why}"

/-- A continuation that ends the code. -/
def stop (_ : List (List Ir.Expr)) : LowerM Ir.Code := pure .stop

/-- A continuation of leaves that ends the code. -/
def stopLeaves : Use := fun _ => pure .stop

/-- The largest count a word holds and the first it does not. -/
def largest : Nat := 2 ^ 256 - 1
def wrapped : Nat := 2 ^ 256

def wrapping : List Ty := [.vector .bool (2 ^ 251)]
def ending : List Ty := [.vector Ty.u256 (2 ^ 59)]
def fitting : List Ty := [.vector .bool (2 ^ 59 - 1)]

def tests : List Test :=
  [ ⟨"addressable: a head whose end wraps is not decoded from call data",
      refused (Codec.decode Codec.calldata wrapping (lit 4) stop)⟩,
    ⟨"addressable: words ending at 2 ^ 64 bytes are not decoded",
      refused (Codec.decode Codec.calldata ending (lit 4) stop)⟩,
    ⟨"addressable: a head whose end wraps is not decoded from memory",
      refused (Codec.decode (Codec.memory (lit 0) (lit 32)) wrapping (lit 0) stop)⟩,
    ⟨"addressable: a head whose end wraps is not encoded",
      refused (Codec.encode [(wrapping.head!, [lit 0])] (lit 0) fun _ => pure .stop)⟩,
    ⟨"addressable: a static result whose end wraps is not returned",
      refused (encoded wrapping [[lit 0]] fun _ _ => pure .stop)⟩,
    ⟨"addressable: static error or call arguments whose end wraps are not encoded",
      refused (message 0 wrapping [[lit 0]] fun _ _ => pure .stop)⟩,
    ⟨"addressable: an indexed event argument whose end wraps is not hashed",
      refused (topics [(true, wrapping.head!, [lit 0])] fun _ _ => pure .stop)⟩,
    ⟨"addressable: a static result of one word is returned",
      compiled (encoded [Ty.u256] [[lit 0]] fun _ _ => pure .stop)⟩,
    ⟨"addressable: the largest head is taken",
      compiled (Codec.addressable fitting 0 *> pure .stop)⟩,
    ⟨"addressable: ordinary parameters are decoded",
      compiled (Codec.decode Codec.calldata [Ty.u256, .bool, .address] (lit 4) stop)⟩,
    ⟨"addressable: a fixed array of 2 ^ 256 values is not read at an index known later",
      uncounted (index 0 wrapped [] (.var 0) stopLeaves)⟩,
    ⟨"addressable: a fixed array of 2 ^ 256 values is not updated at an index known later",
      uncounted (update 0 wrapped [] (.var 0) [] stopLeaves)⟩,
    ⟨"addressable: a fixed array of 2 ^ 256 values is not made an array",
      uncounted (unOp (UnOp.toArray (a := .unit) (n := wrapped) (p := by decide)) [] stopLeaves)⟩,
    ⟨"addressable: an array is not made a fixed array of 2 ^ 256 values",
      uncounted
        (unOp (UnOp.ofArray (a := .unit) (n := wrapped) (p := by decide)) [.var 0] stopLeaves)⟩,
    ⟨"addressable: a fixed array of 2 ^ 256 values is read at an index known now",
      compiled (index 0 wrapped [] (lit 3) stopLeaves)⟩,
    ⟨"addressable: a fixed array of 2 ^ 256 - 1 values is read at an index known later",
      compiled (index 0 largest [] (.var 0) stopLeaves)⟩,
    ⟨"addressable: a fixed array of 2 ^ 256 - 1 values is made an array",
      compiled (unOp (UnOp.toArray (a := .unit) (n := largest) (p := by decide)) [] stopLeaves)⟩ ]

end Tests.Addressable
