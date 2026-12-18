import Omegyu.Lang.Ty

/-!
# Lean types as values of the language

`Value α τ` says that the Lean type `α` stands for the type `τ` of the
language, with the conversions between `α` and `τ.denote`.  Instance search
finds `τ` from `α`, so a signature, an event or a shape is written with
Lean types and gets the language's types from them.

A Lean type has one type of the language, so each type of the language
whose values another one's share has a Lean type of its own: `Address` is
`address` and `U256` is `uint256`, while `uint160`, a signed integer, a
fixed byte string, a wide integer or any other type `τ` is `Val τ`, a
type whose values are `τ.denote` and which instance search does not look
through.  `List UInt8` is `bytes`, `String` is `string` (its UTF-8 bytes;
bytes that are no UTF-8 read back as the empty string), a list or an array
of values is an array, `Vector α n` a fixed array, a pair a tuple of two
members and `Unit` the empty tuple.  A structure derives `Value` member by
member, an inductive alternative by alternative, a sum
(`Omegyu/Dsl/Deriving.lean`); `Option`, `Except` and `Sum` derive it in
`Omegyu/Dsl/Sums.lean`.  A function or a `Prop` has no instance: a mapping
is never a value, so it cannot be an argument, a result, an event or a key.
-/

namespace Omegyu

/-- The Lean type `α` stands for the type `τ` of the language. -/
class Value (α : Type) (τ : outParam Ty) where
  toVal : α → τ.denote
  ofVal : τ.denote → α

export Value (toVal ofVal)

/-- The type of the language a Lean type stands for: `Ty.of Address` is
`.address`. -/
abbrev Ty.of (α : Type) {τ : Ty} [Value α τ] : Ty := τ

/-- A Lean type with values stands for its type of the language where a
type is expected: `[Order, U256]` is a list of two. -/
instance Ty.coe {α : Type} {τ : Ty} [Value α τ] : CoeDep Type α Ty := ⟨τ⟩

/-- The values of a type of the language as a Lean type of their own. -/
def Val (τ : Ty) : Type := τ.denote

/- Common contract types. These widths already have an unambiguous
`BitVec` instance, just like `U256`. -/
abbrev U128 := BitVec 128
abbrev U64 := BitVec 64
abbrev U32 := BitVec 32
abbrev U16 := BitVec 16
abbrev U8 := BitVec 8
abbrev Bytes := List UInt8

/- Use `Val` when the same Lean representation has another ABI type.
In particular, a plain `BitVec 160` denotes an address. -/
abbrev U160 := Val .u160
abbrev I256 := Val .i256
abbrev I128 := Val .i128
abbrev I64 := Val .i64
abbrev I32 := Val .i32
abbrev I8 := Val .i8
abbrev Bytes32 := Val .bytes32
abbrev Bytes4 := Val .bytes4
abbrev U512 := Val .u512
abbrev U768 := Val .u768
abbrev U1024 := Val .u1024

/-- A parameter of an event that is indexed: its value is in a topic. -/
def Indexed (α : Type) : Type := α

namespace Value

instance val (τ : Ty) : Value (Val τ) τ := ⟨fun x => x, fun x => x⟩
instance bool : Value Bool .bool := ⟨id, id⟩
instance address : Value Address .address := ⟨id, id⟩
instance u256 : Value U256 .u256 := ⟨id, id⟩
instance u128 : Value U128 .u128 := ⟨id, id⟩
instance u64 : Value U64 .u64 := ⟨id, id⟩
instance u32 : Value U32 .u32 := ⟨id, id⟩
instance u16 : Value U16 .u16 := ⟨id, id⟩
instance u8 : Value U8 .u8 := ⟨id, id⟩
instance bytes : Value Bytes .bytes := ⟨id, id⟩
instance string : Value String .string :=
  ⟨fun s => s.toUTF8.toList, fun bs => (String.fromUTF8? ⟨bs.toArray⟩).getD ""⟩
instance unit : Value Unit .unit := ⟨fun _ => (), fun _ => ()⟩
instance indexed {α : Type} {τ : Ty} [Value α τ] : Value (Indexed α) τ :=
  ⟨toVal (α := α), ofVal (α := α)⟩

instance list {α : Type} {τ : Ty} [Value α τ] : Value (List α) (.array τ) :=
  ⟨List.map toVal, List.map ofVal⟩

instance array {α : Type} {τ : Ty} [Value α τ] : Value (Array α) (.array τ) :=
  ⟨fun xs => xs.toList.map toVal, fun xs => (xs.map ofVal).toArray⟩

instance vector {α : Type} {τ : Ty} {n : Nat} [Value α τ] [NeZero n] :
    Value (Vector α n) (.vector τ n (Nat.pos_of_neZero n)) where
  toVal xs := ⟨xs.toList.map toVal, by simp⟩
  ofVal xs := ⟨(xs.1.map ofVal).toArray, by simp [xs.2]⟩

instance pair {α β : Type} {τ σ : Ty} [Value α τ] [Value β σ] : Value (α × β) (.tuple [τ, σ]) :=
  ⟨fun x => (toVal x.1, toVal x.2, ()), fun x => (ofVal x.1, ofVal x.2.1)⟩

end Value
end Omegyu
