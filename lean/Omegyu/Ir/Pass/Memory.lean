import Omegyu.Ir.Free

/-!
# Memory and storage already known

Knows, along each path, what memory and storage hold where the code wrote
or read them, which variables copy which words, and which words were
hashed: a read of a word known is the word, a write of what is already
there is dropped, and a hash of the words of an earlier hash is that hash.
So a mapping's slot computed twice, as a load and then a store of
`balances[a]` compute it, is hashed once.

A fact that reads a variable is forgotten where the variable is bound
again; a fact of memory where a write may overlap its word, or the call's
output may; a fact of storage where a write to a slot that may be its slot
or a call happens.  Keys are the same slot when they are the same
expression, and different slots when they are different literals.  Loop
turns keep facts for each area the body leaves unchanged. A join
point's body and the code after a procedure invocation keep facts
about variables only.  A procedure's body starts knowing
nothing.  A write of what storage holds is dropped only after the path
wrote storage or logged, where a static call has failed already.

`Omegyu/Ir/Law/Memory.lean` proves that the code does what it did.
-/

namespace Omegyu.Ir.Remember

/-- What is known at a point of a path. -/
inductive Fact where
  /-- A variable holds the word of an expression that reads nothing but
  the call and a variable. -/
  | copy (v : Var) (e : Expr)
  /-- Memory holds the word of an expression at an offset. -/
  | word (offset value : Expr)
  /-- A slot of storage holds the word of an expression. -/
  | slot (region : Region) (key value : Expr)
  /-- A variable is the hash of these words at any offset. -/
  | hash (v : Var) (words : List Expr)
  deriving DecidableEq

/-- Whether a fact reads a variable. -/
def Fact.reads (v : Var) : Fact → Bool
  | .copy u e => u == v || e.free.contains v
  | .word offset e => offset.free.contains v || e.free.contains v
  | .slot _ key e => key.free.contains v || e.free.contains v
  | .hash u es => u == v || (frees es).contains v

/-- Whether a fact holds whatever the machine. -/
def Fact.pure : Fact → Bool
  | .copy .. | .hash .. => true
  | _ => false

/-- Whether a fact holds whatever storage holds. -/
def Fact.unstored : Fact → Bool
  | .slot .. => false
  | _ => true

/-- Whether a fact survives a write of at most `size` bytes from `offset`. -/
def Fact.apart (offset size : Nat) : Fact → Bool
  | .word (.lit o) _ => o.toNat + 32 ≤ offset || offset + size ≤ o.toNat
  | .word .. => false
  | _ => true

/-- An expression that a copy can stand for. -/
def atom : Expr → Bool
  | .var _ | .lit _ | .env _ => true
  | _ => false

/-- An expression cheaper to compute than a read of memory or storage. -/
def cheap : Expr → Bool
  | .var _ | .env _ => true
  | .lit w => w.toNat < 2 ^ 24
  | _ => false

/-- Whether two keys are different words: different literals. -/
def differ : Expr → Expr → Bool
  | .lit a, .lit b => a != b
  | _, _ => false

/-- Whether a fact survives a write to a slot: it is not of a slot that may
be that slot. -/
def Fact.elsewhere (region : Region) (key : Expr) : Fact → Bool
  | .slot r k _ => r != region || differ k key
  | _ => true

/-- What is known along a path: the facts, and whether the path wrote
storage or logged. -/
structure Known where
  facts : List Fact := []
  written : Bool := false

namespace Known

/-- What a variable copies. -/
def copied (k : Known) (v : Var) : Option Expr :=
  k.facts.findSome? fun
    | .copy u e => if u = v then some e else none
    | _ => none

/-- An expression with each copy replaced by what it copies. -/
def canon (k : Known) : Expr → Expr
  | .lit w => .lit w
  | .var v => (k.copied v).getD (.var v)
  | .env e => .env e
  | .input op x => .input op (k.canon x)
  | .un op x => .un op (k.canon x)
  | .bin op x y => .bin op (k.canon x) (k.canon y)
  | .tern op x y z => .tern op (k.canon x) (k.canon y) (k.canon z)

/-- How many facts are known at most: the latest learned. -/
def capacity : Nat := 64

/-- The facts with one more. -/
def learn (k : Known) (f : Fact) : Known := { k with facts := (f :: k.facts).take capacity }

/-- The facts that satisfy a test. -/
def keep (k : Known) (p : Fact → Bool) : Known := { k with facts := k.facts.filter p }

/-- What is known after a variable is bound to an unknown word. -/
def forget (k : Known) (v : Var) : Known := k.keep (!·.reads v)

/-- What is known after variables are bound to unknown words. -/
def forgetAll (k : Known) (vs : List Var) : Known := k.keep fun f => !vs.any f.reads

/-- What is known after a variable is bound to an expression's word. -/
def bind (k : Known) (v : Var) (e : Expr) : Known :=
  let e := k.canon e
  if atom e && !e.free.contains v then (k.forget v).learn (.copy v e) else k.forget v

/-- The offset an expression is known to be. -/
def at? (k : Known) (e : Expr) : Option Nat :=
  match k.canon e with
  | .lit w => some w.toNat
  | _ => none

/-- What is known after memory is written from an offset, at most a size. -/
def wrote (k : Known) (offset size : Expr) : Known :=
  match k.at? offset, k.at? size with
  | some o, some n => k.keep (·.apart o n)
  | _, _ => k.keep fun | .word .. => false | _ => true

/-- The word memory holds at an offset. -/
def word? (k : Known) (offset : Nat) : Option Expr :=
  k.facts.findSome? fun
    | .word (.lit o) e => if o.toNat = offset then some e else none
    | _ => none

/-- The words memory holds from an offset, as many as a count. -/
def words? (k : Known) (offset : Nat) : Nat → Option (List Expr)
  | 0 => some []
  | n + 1 => do
    let e ← k.word? offset
    let es ← k.words? (offset + 32) n
    return e :: es

/-- A complete sequence of known words for a hash or copy. -/
def span? (k : Known) (offset size : Expr) : Option (Nat × List Expr) := do
  let o ← k.at? offset
  let n ← k.at? size
  if n % 32 = 0 then return (o, ← k.words? o (n / 32)) else none

/-- Hashes depend on the bytes, independently of the scratch address. -/
def hashOf? (k : Known) (words : List Expr) : Option Var :=
  k.facts.findSome? fun
    | .hash v es => if es = words then some v else none
    | _ => none

/-- What a slot holds, when it is cheap. -/
def slot? (k : Known) (region : Region) (key : Expr) : Option Expr :=
  k.facts.findSome? fun
    | .slot r key' e => if r = region ∧ key' = key ∧ cheap e then some e else none
    | _ => none

/-- Both reads and writes establish facts at symbolic offsets. -/
def loaded? (k : Known) (offset : Expr) : Option Expr :=
  let addr := k.canon offset
  k.facts.findSome? fun
    | .word o e => if o = addr ∧ cheap e then some e else none
    | _ => none

/-- The proof needs equality of bytes, including for overlapping regions. -/
def sameBytes (k : Known) (a b size : Expr) : Bool :=
  if k.canon a = k.canon b then true
  else match k.span? a size, k.span? b size with
    | some (_, xs), some (_, ys) => decide (xs = ys)
    | _, _ => false

end Known

/-- The new word is unobservable if every arm overwrites it or rolls
back before a possible read, call, or transfer of control. A binding
may change the meaning of the key, so stop if it shadows an operand. -/
def overwritten (r : Region) (key : Expr) : Code → Bool
  | .sstore other addr _ _ => decide (r = other ∧ key = addr)
  | .branch _ left right => overwritten r key left && overwritten r key right
  | .let_ v _ tail => !key.free.contains v && overwritten r key tail
  | .panic .. | .revert .. | .bubble | .limit .. => true
  | _ => false

def commit (r : Region) (key value : Expr) (rest : Code) : Code :=
  if overwritten r key rest then rest else .sstore r key value rest

/-- Forward a word directly from a write to the next read, even if
recomputing it would be expensive. The read's variable names the word
before the write, so it must not shadow anything in the key. -/
def store (r : Region) (key value : Expr) (rest : Code) : Code :=
  match rest with
  | .sload v other addr tail =>
    if r = other ∧ key = addr ∧ key.free.contains v = false then
      .let_ v value (commit r key (.var v) tail)
    else .sstore r key value rest
  | _ => commit r key value rest

/-- Memory (`none`) and the two storage regions are independent.
A write invalidates its whole area on a back edge. Without a summary of
a callee or another control-flow region, assume it can change all three. -/
def spares (area : Option Region) : Code → Bool
  | .let_ _ _ rest | .sload _ _ _ rest | .mload _ _ rest | .alloc _ _ rest
  | .keccak _ _ _ rest | .log _ _ _ rest | .returndatasize _ rest
  | .extcodesize _ _ rest | .balance _ _ rest => spares area rest
  | .sstore r _ _ rest => area != some r && spares area rest
  | .mstore _ _ rest | .mstore8 _ _ rest | .mcopy _ _ _ rest
  | .codecopy _ _ _ rest | .calldatacopy _ _ _ rest | .returndatacopy _ _ _ rest =>
    area.isSome && spares area rest
  | .branch _ left right => spares area left && spares area right
  | .continue_ .. | .stop | .ret .. | .revert .. | .panic .. | .limit .. | .bubble
  | .deploy | .jump .. | .yield .. => true
  | .call .. | .create .. | .join .. | .proc .. | .invoke .. | .loop .. => false

/-- Compute the three summaries once per loop, outside the fact filter. -/
def Known.invariant (k : Known) (body : Code) : Known :=
  let memory := spares none body
  let persistent := spares (some .persistent) body
  let transient := spares (some .transient) body
  k.keep fun
    | .word .. => memory
    | .slot .persistent .. => persistent
    | .slot .transient .. => transient
    | _ => true

/-- The code with the reads, writes and hashes that what `k` knows at its
start makes redundant removed. -/
def walk (k : Known) : Code → Code
  | .let_ v e rest => .let_ v e (walk (k.bind v e) rest)
  | .sload v region key rest =>
    let key' := k.canon key
    match k.slot? region key' with
    | some e => .let_ v e (walk (k.bind v e) rest)
    | none =>
      let k' := k.forget v
      .sload v region key
        (walk (if key'.free.contains v then k' else k'.learn (.slot region key' (.var v))) rest)
  | .sstore region key value rest =>
    let key' := k.canon key
    let value' := k.canon value
    if k.written && k.facts.contains (.slot region key' value') then walk k rest
    else
      let k' := (k.keep (·.elsewhere region key')).learn (.slot region key' value')
      store region key value (walk { k' with written := true } rest)
  | .mload v offset rest =>
    match k.loaded? offset with
    | some e => .let_ v e (walk (k.bind v e) rest)
    | none =>
      let addr := k.canon offset
      let k' := k.forget v
      .mload v offset
        (walk (if addr.free.contains v then k' else k'.learn (.word addr (.var v))) rest)
  | .mstore offset value rest =>
    let fact := Fact.word (k.canon offset) (k.canon value)
    if k.facts.contains fact then walk k rest
    else .mstore offset value (walk ((k.wrote offset (.lit 32)).learn fact) rest)
  | .mstore8 offset value rest => .mstore8 offset value (walk (k.wrote offset (.lit 1)) rest)
  | .mcopy target source size rest =>
    if k.sameBytes target source size then walk k rest
    else .mcopy target source size (walk (k.wrote target size) rest)
  | .calldatacopy target source size rest =>
    .calldatacopy target source size (walk (k.wrote target size) rest)
  | .codecopy target source size rest =>
    .codecopy target source size (walk (k.wrote target size) rest)
  | .returndatacopy target source size rest =>
    .returndatacopy target source size (walk (k.wrote target size) rest)
  | .returndatasize v rest => .returndatasize v (walk (k.forget v) rest)
  | .alloc v size rest => .alloc v size (walk (k.forget v) rest)
  | .keccak v offset size rest =>
    match k.span? offset size with
    | some (_, es) =>
      match k.hashOf? es with
      | some u => .let_ v (.var u) (walk (k.bind v (.var u)) rest)
      | none =>
        let k' := k.forget v
        .keccak v offset size
          (walk (if (frees es).contains v then k' else k'.learn (.hash v es)) rest)
    | none => .keccak v offset size (walk (k.forget v) rest)
  | .log topics offset size rest => .log topics offset size (walk { k with written := true } rest)
  | .call ok kind target value offset size out outSize rest =>
    .call ok kind target value offset size out outSize
      (walk (((k.wrote out outSize).keep (·.unstored)).forget ok) rest)
  | .create v value offset size salt rest =>
    .create v value offset size salt (walk ((k.keep (·.unstored)).forget v) rest)
  | .extcodesize v account rest => .extcodesize v account (walk (k.forget v) rest)
  | .balance v account rest => .balance v account (walk (k.forget v) rest)
  | .branch condition nonzero zero => .branch condition (walk k nonzero) (walk k zero)
  | .join j params body scope =>
    .join j params (walk ((k.keep (·.pure)).forgetAll params) body) (walk k scope)
  | .loop count index state init body after =>
    let k' := k.invariant body
    .loop count index state init (walk (k'.forgetAll (index :: state)) body)
      (walk (k'.forgetAll state) after)
  | .proc p params body scope => .proc p params (walk {} body) (walk k scope)
  | .invoke p args results rest =>
    .invoke p args results (walk ((k.keep (·.pure)).forgetAll results) rest)
  | code => code

end Remember

namespace Code

/-- The code with reads, writes and hashes that the path makes redundant
removed. -/
def remember (code : Code) : Code := Remember.walk {} code

end Code
end Omegyu.Ir
