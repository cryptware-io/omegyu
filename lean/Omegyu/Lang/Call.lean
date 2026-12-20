import Omegyu.Lang.Contract

/-!
# A contract on the wire

What a deployed contract does with the bytes of a call: the specification
the compiler implements.  `Contract.call` selects a method by the first four
bytes, reads its arguments as the ABI lays out static values, refuses what
is malformed, runs the method and encodes what it returns.  `Failure.data`
and `Emitted.topics` are the bytes a caller and an indexer see.

`Compile.call_sound` and `Compile.deploy_sound` relate these definitions
to the execution of compiled code.
-/

namespace Omegyu

/-- The bytes of some words. -/
def wordBytes (ws : List U256) : ByteArray :=
  ws.foldl (fun out w => out ++ w.toBytes) .empty

/-- `count` words of a byte string from `offset`. -/
def bytesWords (bytes : ByteArray) (offset count : Nat) : List U256 :=
  (List.range count).map fun i => U256.ofBytes (ByteArray.slicePadded bytes (offset + 32 * i) 32)

/-- The four bytes of a selector. -/
def selectorBytes (name : String) (params : List Ty) : ByteArray :=
  (selector name params).toBytes.extract 28 32

/-- The call data of a request: a method's selector and the words of its
arguments, raw calldata unchanged, or nothing for ether sent alone. -/
def Request.data : Request → ByteArray
  | .method sig args => selectorBytes sig.name sig.params ++ wordBytes args
  | .ether => .empty
  | .raw data => ⟨data.toArray⟩

namespace Values

/-- The values that call data or constructor arguments encode from an
offset on: those of the whole words there, by `Values.decode`.  Bytes after
the encoding are ignored. -/
def read (τs : List Ty) (bytes : ByteArray) (offset : Nat) : Option (Values τs) :=
  if bytes.size < offset then none
  else decode τs (bytesWords bytes offset ((bytes.size - offset) / 32))

end Values

namespace Failure

/-- The data of the revert a failure is. -/
def data : Failure → ByteArray
  | error e args => selectorBytes e.name e.params ++ wordBytes args
  | panic code => selectorBytes "Panic" [.u256] ++ wordBytes [BitVec.ofNat 256 code]
  | refused => .empty

end Failure

mutual
/-- The words of a value where an indexed argument holds it, which its
topic hashes: a word its word, a byte string its bytes up to a whole word
without its length, a tuple and an array the words of each member in turn,
an array without its count. -/
def Ty.inPlace : (τ : Ty) → τ.denote → List U256
  | .bytes, v => Bytes.pack v
  | .string, v => Bytes.pack v
  | .tuple τs _, vs => Values.inPlace τs vs
  | .array a, vs => vs.flatMap a.inPlace
  | .vector a _ _, vs => vs.1.flatMap a.inPlace
  | .sum τs _ _, v =>
    Limbs.ofNat (Ty.tagWords τs.length) (Choice.index τs v)
      ++ Values.inPlace τs (Choice.spread τs v)
  | τ, v => τ.encode v
def Values.inPlace : (τs : List Ty) → Values τs → List U256
  | [], _ => []
  | τ :: τs, (x, xs) => τ.inPlace x ++ Values.inPlace τs xs
end

/-- The words of an indexed argument in a log's topics: a one-word value's
word, an enum's among them; of a byte string, the hash of its bytes; of a
tuple, an array, a wide integer or another sum, the hash of its words in
place, as the ABI has it. -/
def Ty.topic : (τ : Ty) → τ.denote → List U256
  | .bytes, v => [U256.ofBytes (Keccak.hash ⟨v.toArray⟩)]
  | .string, v => [U256.ofBytes (Keccak.hash ⟨v.toArray⟩)]
  | .wide k, v => [U256.ofBytes (Keccak.hash (wordBytes ((Ty.wide k).inPlace v)))]
  | .tuple τs ns, v => [U256.ofBytes (Keccak.hash (wordBytes ((Ty.tuple τs ns).inPlace v)))]
  | .array a, v => [U256.ofBytes (Keccak.hash (wordBytes ((Ty.array a).inPlace v)))]
  | .vector a n p, v =>
    [U256.ofBytes (Keccak.hash (wordBytes ((Ty.vector a n p).inPlace v)))]
  -- An enum is its word; any other sum a struct, hashed.
  | .sum τs ns l, v =>
    if Values.size τs = 0 then (Ty.sum τs ns l).encode v
    else [U256.ofBytes (Keccak.hash (wordBytes ((Ty.sum τs ns l).inPlace v)))]
  | τ, v => τ.encode v

namespace Emitted

/-- The topics of the indexed arguments, in order. -/
def indexed : (τs : List Ty) → List Bool → Values τs → List U256
  | [], _, _ => []
  | τ :: τs, flags, (x, xs) =>
    (if flags.headD false then τ.topic x else []) ++ indexed τs flags.tail xs

/-- The arguments that are not indexed, with their types. -/
def unindexed : (τs : List Ty) → List Bool → Values τs → (rest : List Ty) × Values rest
  | [], _, _ => ⟨[], ()⟩
  | τ :: τs, flags, (x, xs) =>
    let rest := unindexed τs flags.tail xs
    if flags.headD false then rest else ⟨τ :: rest.1, (x, rest.2)⟩

/-- The topics of the log: the hash of the signature, then the indexed
arguments. -/
def topics (e : Emitted) : List U256 :=
  signatureHash e.event.name e.event.params
    :: indexed e.event.params e.event.indexed e.values

/-- The data of the log: the encoding of the arguments that are not
indexed. -/
def data (e : Emitted) : ByteArray :=
  let rest := unindexed e.event.params e.event.indexed e.values
  wordBytes (Values.encode rest.1 rest.2)

end Emitted

namespace Contract

/-- The method a selector names. -/
def route (c : Contract) (sel : U256) : Option (Method c.immutables) :=
  c.methods.find? (·.selector == sel)

/-- What ether sent alone does: the receiver runs, or the contract refuses
it. -/
def accept (c : Contract) (ctx : Context) (s : State) (static : Bool := false) (schedule : Schedule := .plain) :
    Except Failure State :=
  match c.receive with
  | none => .error .refused
  | some r => (r.method.call () {ctx with input := .empty} s static schedule).map (·.2)

/-- Route the exact input bytes to the receiver or a method. A DSL
contract always answers with a whole number of ABI words. -/
def dispatch (c : Contract) (ctx : Context) (data : ByteArray) (s : State)
    (static : Bool := false) (schedule : Schedule := .plain) :
    Except Failure (List U256 × State) := do
  if data.size = 0 then return ([], ← c.accept ctx s static schedule)
  if data.size < 4 then throw .refused
  let some m := c.route (U256.ofBytes (data.extract 0 4)) | throw .refused
  if !m.payable && ctx.callvalue ≠ 0 then throw .refused
  let some args := Values.read m.params data 4 | throw .refused
  let (result, s) ← m.call args {ctx with input := data} s static schedule
  return (Values.encode [m.result] (result, ()), s)

/-- A call on the wire returns the encoded words or reverts with the
failure. Empty input invokes the receiver. -/
def call (c : Contract) (ctx : Context) (data : ByteArray) (s : State)
    (static : Bool := false) (schedule : Schedule := .plain) :
    Except Failure (ByteArray × State) :=
  (c.dispatch ctx data s static schedule).map fun (out, after) => (wordBytes out, after)

/-- Installation binds the constructor result once, after its effects. -/
def finish (c : Contract) (value : c.ctorResult.denote) (s : State) : State :=
  { s with immutables := c.ctorResult.encode value }

/-- What deployment with the given constructor arguments does to the state. -/
def deploy (c : Contract) (ctx : Context) (args : ByteArray) (s : State)
    (schedule : Schedule := .plain) :
    Except Failure State := do
  if !c.ctorPayable && ctx.callvalue ≠ 0 then throw .refused
  let some values := Values.read c.ctorParams args 0 | throw .refused
  let (result, s) ← (Fn.apply c.ctor values).indexed.run {ctx with input := .empty} s false schedule.resume
  return c.finish result s

end Contract
end Omegyu
