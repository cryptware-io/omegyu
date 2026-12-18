import Omegyu.Ir.Free
import Omegyu.Lang.Contract

/-!
# What the translation to intermediate code is built from

The state of the translation, fresh names, and the pieces every part of it
uses: naming an expression, joining paths, words in memory, and the check
that a word encodes a value of its type.

A value is its leaves: the words of its static parts and, for each byte
string in it, one word, the address of the string in memory.  A string in
memory is its length, then its bytes, then zeros up to a whole word, which
is also how the ABI lays one out.

Memory from 0 is scratch: hashing mapping keys, and the data of reverts,
events, calls and returns of static values, none of which outlives a
statement.  `scratch` is how far that goes.  Byte strings and the
encodings that hold one are in allocated memory, beyond it, which ends
below `2 ^ 64` as Solidity's does (`allocate`).
-/

namespace Omegyu.Compile

/-- A variable of a statement: the expressions of its leaves. -/
abbrev Words (_ : Ty) : Type := List Ir.Expr

/-- The state of the translation. -/
structure Lowering where
  nextVar : Ir.Var := 0
  nextJoin : Ir.Join := 0
  /-- The slot of each root of storage. -/
  slots : List ((Region × String) × Nat) := []
  /-- How far memory is used as scratch. -/
  scratch : Nat := 0x40

abbrev LowerM := StateT Lowering (Except String)

/-- What uses a value: from its leaves, the code that follows. -/
abbrev Use := List Ir.Expr → LowerM Ir.Code

def freshVar : LowerM Ir.Var :=
  modifyGet fun g => (g.nextVar, { g with nextVar := g.nextVar + 1 })

def freshVars : Nat → LowerM (List Ir.Var)
  | 0 => pure []
  | n + 1 => do
    let v ← freshVar
    return v :: (← freshVars n)

def freshJoin : LowerM Ir.Join :=
  modifyGet fun g => (g.nextJoin, { g with nextJoin := g.nextJoin + 1 })

/-- Records that memory is used as scratch up to an offset. -/
def reserve (extent : Nat) : LowerM Unit :=
  modify fun g => { g with scratch := max g.scratch extent }

def lit (n : Nat) : Ir.Expr := .lit (BitVec.ofNat 256 n)

/-- An expression plus a number known now. -/
def plus (e : Ir.Expr) (n : Nat) : Ir.Expr :=
  if n = 0 then e
  else match e with
    | .lit w => .lit (w + BitVec.ofNat 256 n)
    | .bin .add e (.lit w) => .bin .add e (.lit (w + BitVec.ofNat 256 n))
    | e => .bin .add e (lit n)

/-- The sum of two expressions, computed now as far as it is known. -/
def sum (x y : Ir.Expr) : Ir.Expr :=
  match y with
  | .lit w => plus x w.toNat
  | y => .bin .add x y

/-- The code that reverts without data. -/
def revertEmpty : Ir.Code := .revert (lit 0) (lit 0)

/-- The one word of a value. -/
def oneWord (what : String) : List Ir.Expr → LowerM Ir.Expr
  | [w] => pure w
  | _ => throw s!"{what} of a type that is not one word"

/-- Whether repeating an expression costs no more than naming it. -/
def atomic : Ir.Expr → Bool
  | .lit _ | .var _ | .env _ => true
  | _ => false

/-- Names an expression that is used more than once, unless it is atomic. -/
def named (e : Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code :=
  if atomic e then use e
  else do
    let v ← freshVar
    return .let_ v e (← use (.var v))

def namedAll : List Ir.Expr → Use → LowerM Ir.Code
  | [], use => use []
  | e :: es, use => named e fun a => namedAll es fun as => use (a :: as)

/-- The furthest allocated memory may end, the address after its last
byte: Solidity's bound on its free memory pointer. -/
def heapLimit : Nat := 2 ^ 64 - 1

/-- A word that is not zero unless `size` bytes from `p` end by `heapLimit`
without wrapping around: unless `p`, `size` and their sum are all below
`2 ^ 64`, or for a size known now, unless `p` is at most the limit less
the size. -/
def overruns (p size : Ir.Expr) : Ir.Expr :=
  match size with
  | .lit k =>
    if k = 0 then .bin .shr (lit 64) p
    else if k.toNat ≤ heapLimit then .bin .gt p (lit (heapLimit - k.toNat))
    else lit 1
  | size => .bin .shr (lit 64) (.bin .or (.bin .or p size) (.bin .add p size))

/-- Allocates `size` bytes and gives their address to the code that uses
it, which runs only when they end by `heapLimit` (`overruns`); otherwise
the call fails with `Panic(0x41)`, as Solidity's does.  Every allocation of
lowered code is one.  So from a heap below `2 ^ 256`, where an allocated
address is the heap, code goes on after an allocation only with the bytes
allocated below `2 ^ 64`, where no address wraps around, and the heap
below `2 ^ 64 + 32`. -/
def allocate (size : Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code :=
  named size fun size => do
    let p ← freshVar
    return .alloc p size (.branch (overruns (.var p) size)
      (.limit .allocation (.var p) size) (← use (.var p)))

/-- How many jumps code makes to a join point; one in the body of a loop
counts twice, since code moved there would end another loop's turn. -/
def jumpsTo (j : Ir.Join) : Ir.Code → Nat
  | .let_ _ _ rest | .sload _ _ _ rest | .sstore _ _ _ rest | .mload _ _ rest
  | .mstore _ _ rest | .mstore8 _ _ rest | .mcopy _ _ _ rest | .calldatacopy _ _ _ rest
  | .codecopy _ _ _ rest | .returndatacopy _ _ _ rest | .returndatasize _ rest
  | .alloc _ _ rest | .keccak _ _ _ rest | .log _ _ _ rest
  | .call _ _ _ _ _ _ _ _ rest | .create _ _ _ _ _ rest
  | .extcodesize _ _ rest | .balance _ _ rest => jumpsTo j rest
  | .branch _ nonzero zero => jumpsTo j nonzero + jumpsTo j zero
  | .join _ _ body scope => jumpsTo j body + jumpsTo j scope
  | .jump k _ => if k = j then 1 else 0
  | .loop _ _ _ _ body after => 2 * jumpsTo j body + jumpsTo j after
  | _ => 0

/-- Code with the jumps to a join point replaced by its body, the
parameters named as the arguments.  The translation names every variable
once, so the body means at the jump what it means at the join point. -/
def inlined (j : Ir.Join) (params : List Ir.Var) (body : Ir.Code) : Ir.Code → Ir.Code
  | .let_ v e rest => .let_ v e (inlined j params body rest)
  | .sload v region key rest => .sload v region key (inlined j params body rest)
  | .sstore region key value rest => .sstore region key value (inlined j params body rest)
  | .mload v offset rest => .mload v offset (inlined j params body rest)
  | .mstore offset value rest => .mstore offset value (inlined j params body rest)
  | .mstore8 offset value rest => .mstore8 offset value (inlined j params body rest)
  | .mcopy target source size rest => .mcopy target source size (inlined j params body rest)
  | .calldatacopy target source size rest =>
    .calldatacopy target source size (inlined j params body rest)
  | .codecopy target source size rest => .codecopy target source size (inlined j params body rest)
  | .returndatacopy target source size rest =>
    .returndatacopy target source size (inlined j params body rest)
  | .returndatasize v rest => .returndatasize v (inlined j params body rest)
  | .alloc v size rest => .alloc v size (inlined j params body rest)
  | .keccak v offset size rest => .keccak v offset size (inlined j params body rest)
  | .log topics offset size rest => .log topics offset size (inlined j params body rest)
  | .create v value offset size salt rest =>
    .create v value offset size salt (inlined j params body rest)
  | .call ok kind target value offset size out outSize rest =>
    .call ok kind target value offset size out outSize (inlined j params body rest)
  | .extcodesize v account rest => .extcodesize v account (inlined j params body rest)
  | .balance v account rest => .balance v account (inlined j params body rest)
  | .branch condition nonzero zero =>
    .branch condition (inlined j params body nonzero) (inlined j params body zero)
  | .join k ps inner scope =>
    .join k ps (inlined j params body inner) (inlined j params body scope)
  | .jump k args =>
    if k = j then (params.zip args).foldr (fun (p, a) rest => .let_ p a rest) body
    else .jump k args
  | .loop count index state init turn after =>
    .loop count index state init turn (inlined j params body after)
  | code => code

namespace Inline

/-- The variables code sets: those it names and the parameters of its join
points, loops and procedures. -/
def assigns : Ir.Code → List Ir.Var
  | .let_ v _ rest | .sload v _ _ rest | .mload v _ rest | .returndatasize v rest
  | .alloc v _ rest | .keccak v _ _ rest
  | .call v _ _ _ _ _ _ _ rest | .create v _ _ _ _ rest
  | .extcodesize v _ rest | .balance v _ rest => v :: assigns rest
  | .sstore _ _ _ rest | .mstore _ _ rest | .mstore8 _ _ rest | .mcopy _ _ _ rest
  | .calldatacopy _ _ _ rest | .codecopy _ _ _ rest | .returndatacopy _ _ _ rest
  | .log _ _ _ rest => assigns rest
  | .branch _ nonzero zero => assigns nonzero ++ assigns zero
  | .join _ params body scope | .proc _ params body scope =>
    params ++ assigns body ++ assigns scope
  | .loop _ index state _ body after => index :: state ++ assigns body ++ assigns after
  | .invoke _ _ results rest => results ++ assigns rest
  | _ => []

/-- The join points code declares. -/
def declares : Ir.Code → List Ir.Join
  | .let_ _ _ rest | .sload _ _ _ rest | .sstore _ _ _ rest | .mload _ _ rest
  | .mstore _ _ rest | .mstore8 _ _ rest | .mcopy _ _ _ rest | .calldatacopy _ _ _ rest
  | .codecopy _ _ _ rest | .returndatacopy _ _ _ rest | .returndatasize _ rest
  | .alloc _ _ rest | .keccak _ _ _ rest | .log _ _ _ rest
  | .call _ _ _ _ _ _ _ _ rest | .create _ _ _ _ _ rest
  | .extcodesize _ _ rest | .balance _ _ rest | .invoke _ _ _ rest => declares rest
  | .branch _ nonzero zero => declares nonzero ++ declares zero
  | .join k _ body scope => k :: declares body ++ declares scope
  | .loop _ _ _ _ body after | .proc _ _ body after => declares body ++ declares after
  | _ => []

/-- The join points code jumps to. -/
def targets : Ir.Code → List Ir.Join
  | .let_ _ _ rest | .sload _ _ _ rest | .sstore _ _ _ rest | .mload _ _ rest
  | .mstore _ _ rest | .mstore8 _ _ rest | .mcopy _ _ _ rest | .calldatacopy _ _ _ rest
  | .codecopy _ _ _ rest | .returndatacopy _ _ _ rest | .returndatasize _ rest
  | .alloc _ _ rest | .keccak _ _ _ rest | .log _ _ _ rest
  | .call _ _ _ _ _ _ _ _ rest | .create _ _ _ _ _ rest
  | .extcodesize _ _ rest | .balance _ _ rest | .invoke _ _ _ rest => targets rest
  | .branch _ nonzero zero => targets nonzero ++ targets zero
  | .join _ _ body scope | .loop _ _ _ _ body scope | .proc _ _ body scope =>
    targets body ++ targets scope
  | .jump k _ => [k]
  | _ => []

/-- The arguments of each jump of code to a join point. -/
def jumpArgs (j : Ir.Join) : Ir.Code → List (List Ir.Expr)
  | .let_ _ _ rest | .sload _ _ _ rest | .sstore _ _ _ rest | .mload _ _ rest
  | .mstore _ _ rest | .mstore8 _ _ rest | .mcopy _ _ _ rest | .calldatacopy _ _ _ rest
  | .codecopy _ _ _ rest | .returndatacopy _ _ _ rest | .returndatasize _ rest
  | .alloc _ _ rest | .keccak _ _ _ rest | .log _ _ _ rest
  | .call _ _ _ _ _ _ _ _ rest | .create _ _ _ _ _ rest
  | .extcodesize _ _ rest | .balance _ _ rest => jumpArgs j rest
  | .branch _ nonzero zero => jumpArgs j nonzero ++ jumpArgs j zero
  | .join _ _ body scope | .loop _ _ _ _ body scope => jumpArgs j body ++ jumpArgs j scope
  | .jump k args => if k = j then [args] else []
  | _ => []

/-- Code without procedures, which `inlined` does not look into. -/
def plain : Ir.Code → Bool
  | .let_ _ _ rest | .sload _ _ _ rest | .sstore _ _ _ rest | .mload _ _ rest
  | .mstore _ _ rest | .mstore8 _ _ rest | .mcopy _ _ _ rest | .calldatacopy _ _ _ rest
  | .codecopy _ _ _ rest | .returndatacopy _ _ _ rest | .returndatasize _ rest
  | .alloc _ _ rest | .keccak _ _ _ rest | .log _ _ _ rest
  | .call _ _ _ _ _ _ _ _ rest | .create _ _ _ _ _ rest
  | .extcodesize _ _ rest | .balance _ _ rest => plain rest
  | .branch _ nonzero zero => plain nonzero && plain zero
  | .join _ _ body scope | .loop _ _ _ _ body scope => plain body && plain scope
  | .proc .. | .invoke .. | .yield _ => false
  | _ => true

end Inline

/-- Whether the body of a join point means at the one jump to it what it
means where it is declared, so that `inlined` keeps what the code does:
the code before the jump sets no variable the body reads and declares no
join point it jumps to, and the jump's arguments read no parameter. -/
def inlinable (j : Ir.Join) (params : List Ir.Var) (body scope : Ir.Code) : Bool :=
  let free := body.free
  let targets := Inline.targets body
  Inline.plain scope && (Inline.assigns scope).all (fun v => !free.contains v) &&
    (Inline.declares scope).all (fun k => k != j && !targets.contains k) &&
    (Inline.jumpArgs j scope).all fun args =>
      args.length == params.length && (Ir.frees args).all fun v => !params.contains v

/-- A join point's body at the jumps to it, when `inlinable` says it means
the same there; otherwise the join point. -/
def inlinedChecked (j : Ir.Join) (params : List Ir.Var) (body scope : Ir.Code) : Ir.Code :=
  if inlinable j params body scope then inlined j params body scope
  else .join j params body scope

/-- Gives a value to code two paths lead to.  A continuation that ends the
method at once is repeated on each path; any other is the body of a join
point the paths jump to, unless a single path reaches it: the others end
the call, and the continuation follows that one. -/
def merge (words : Nat) (use : Use) (tail : Bool) (paths : Use → Bool → LowerM Ir.Code) :
    LowerM Ir.Code := do
  if tail then paths use true
  else
    let params ← freshVars words
    let body ← use (params.map .var)
    let j ← freshJoin
    let scope ← paths (fun ws => pure (.jump j ws)) true
    return if jumpsTo j scope ≤ 1 then inlinedChecked j params body scope
      else .join j params body scope

/-- The low `n` bits of a word. -/
def mask (n : Nat) (e : Ir.Expr) : Ir.Expr :=
  if n < 256 then .bin .and e (lit (2 ^ n - 1)) else e

/-- Stores words in memory from an offset, a word apart. -/
def storeWords (offset : Nat) : List Ir.Expr → Ir.Code → Ir.Code
  | [], rest => rest
  | w :: ws, rest => .mstore (lit offset) w (storeWords (offset + 32) ws rest)

/-- Runs a turn for each index below a count, threading words through the
turns, and gives the words after the last. -/
def repeated (count : Ir.Expr) (init : List Ir.Expr)
    (turn : Ir.Expr → List Ir.Expr → Use → LowerM Ir.Code) (use : Use) : LowerM Ir.Code := do
  let index ← freshVar
  let state ← freshVars init.length
  let body ← turn (.var index) (state.map .var) fun next => pure (.continue_ next)
  return .loop count index state init body (← use (state.map .var))

/-- An expression times a number known now. -/
def times (e : Ir.Expr) (k : Nat) : Ir.Expr :=
  if k = 0 then lit 0
  else if k = 1 then e
  else if 2 ^ k.log2 = k then .bin .shl (lit k.log2) e
  else .bin .mul (lit k) e

/-- Where an array in memory keeps its value `i`: after its length word,
the leaves of its values in turn, `size` words each. -/
def itemAt (p i : Ir.Expr) (size : Nat) : Ir.Expr :=
  match i with
  | .lit w => plus p (32 + 32 * size * w.toNat)
  | i => .bin .add (plus p 32) (times i (32 * size))

/-- Stores words in memory a word apart from an address. -/
def storeAt (address : Ir.Expr) : List Ir.Expr → Ir.Code → Ir.Code
  | [], rest => rest
  | w :: ws, rest => .mstore address w (storeAt (plus address 32) ws rest)

/-- Reads `count` words of memory a word apart from an address. -/
def loadAt (address : Ir.Expr) : (count : Nat) → Use → LowerM Ir.Code
  | 0, use => use []
  | count + 1, use => do
    let v ← freshVar
    return .mload v address (← loadAt (plus address 32) count fun ws => use (.var v :: ws))

mutual
/-- The types of a type's leaves, in order: a tuple's are its members',
a fixed array's its values', a wide integer's its limbs, and a sum's its
tag, then every alternative's.  There are `τ.size` of them. -/
def leaves : Ty → List Ty
  | .tuple τs _ => leavesAll τs
  | .vector a n _ => (List.replicate n (leaves a)).flatten
  | .wide k => List.replicate (k + 2) .u256
  | .sum τs _ _ => .u256 :: leavesAll τs
  | τ => [τ]
/-- The leaves of members in turn. -/
def leavesAll : List Ty → List Ty
  | [] => []
  | τ :: τs => leaves τ ++ leavesAll τs
end

/-- The leaves of a member of a tuple, given the tuple's: from the sizes of
the members before it on. -/
def memberLeaves {τs : List Ty} {τ : Ty} : Member τs τ → List Ir.Expr → List Ir.Expr
  | .here, ws => ws.take τ.size
  | .there (σ := σ) m, ws => memberLeaves m (ws.drop σ.size)

/-- The leaves of a tuple with a member's replaced. -/
def replaceMember {τs : List Ty} {τ : Ty} :
    Member τs τ → List Ir.Expr → List Ir.Expr → List Ir.Expr
  | .here, ws, xs => xs ++ ws.drop τ.size
  | .there (σ := σ) m, ws, xs => ws.take σ.size ++ replaceMember m (ws.drop σ.size) xs

/-- A word sign-extended from its low `n` bits: how a signed integer of `n`
bits is kept, its value in two's complement over the whole word.  A width
of whole bytes is one `signextend`; another is shifted up and back. -/
def signExtended (n : Nat) (e : Ir.Expr) : Ir.Expr :=
  if n = 0 then lit 0
  else if 256 ≤ n then e
  else if n % 8 = 0 then .bin .signextend (lit (n / 8 - 1)) e
  else .bin .sar (lit (256 - n)) (.bin .shl (lit (256 - n)) e)

/-- An expression that is not zero when a word encodes no value of a
one-word type.  A signed integer's word must be the sign extension of its
low bits, as Solidity's decoder requires. -/
def invalid : Ty → Ir.Expr → Option Ir.Expr
  | .uint n, w => if n.val < 256 then some (.bin .shr (lit n.val) w) else none
  | .int n, w => if n.val < 256 then some (.bin .xor w (signExtended n.val w)) else none
  | .address, w => some (.bin .shr (lit 160) w)
  | .bool, w => some (.bin .shr (lit 1) w)
  | .fixed n, w => if n.val < 32 then some (.bin .shl (lit (8 * n.val)) w) else none
  | _, _ => none

/-- Reverts unless each word encodes a value of its type. -/
def validated : List Ty → List Ir.Expr → Ir.Code → Ir.Code
  | τ :: τs, w :: ws, rest =>
    match invalid τ w with
    | some bad => .branch bad revertEmpty (validated τs ws rest)
    | none => validated τs ws rest
  | _, _, rest => rest

mutual
/-- Whether a type has a sum in it, outside arrays. -/
def hasSum : Ty → Bool
  | .tuple τs _ => hasSumAll τs
  | .vector a _ _ => hasSum a
  | .sum _ _ _ => true
  | _ => false
def hasSumAll : List Ty → Bool
  | [] => false
  | τ :: τs => hasSum τ || hasSumAll τs
end


/-- A sum the compiler takes: its tag one word (`Ty.tagWords`), as that of
every sum of fewer than `2 ^ 256` alternatives is. -/
def sumOnly (τs : List Ty) : LowerM Unit := do
  if Ty.tagWords τs.length ≠ 1 then throw "a sum of 2 ^ 256 alternatives or more is not compiled"

/-- An expression that is not zero when one of the leaves of a value is:
a byte string or an array by its length, read here. -/
def nonzero : List Ty → List Ir.Expr → (Option Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code
  | [], _, use => use none
  | τ :: τs, w :: ws, use => do
    let joined (x : Ir.Expr) (rest : Option Ir.Expr) : Option Ir.Expr :=
      some (match rest with | some r => .bin .or x r | none => x)
    match τ with
    | .bytes | .string | .array _ => do
      let length ← freshVar
      return .mload length w (← nonzero τs ws fun rest => use (joined (.var length) rest))
    | _ => nonzero τs ws fun rest => use (joined w rest)
  | _ :: _, [], use => use none

/-- Reverts unless a sum, given by its tag and its alternatives' leaves, is
as its encoding must be: its tag an alternative's index, and every other
alternative at its zero, its words zeros and its byte strings empty. -/
def ownCheck (tag : Ir.Expr) (τs : List Ty) (ws : List Ir.Expr) (rest : LowerM Ir.Code) :
    LowerM Ir.Code := do
  let zeros ← alternatives 0 τs ws
  return .branch (.bin .gt tag (lit (τs.length - 1))) revertEmpty zeros
where
  alternatives : Nat → List Ty → List Ir.Expr → LowerM Ir.Code
    | _, [], _ => rest
    | j, τ :: τs, ws =>
      nonzero (leaves τ) (ws.take τ.size) fun
        | none => alternatives (j + 1) τs (ws.drop τ.size)
        | some x => do
          let held : Ir.Expr := .bin .eq tag (lit j)
          return .branch (.un .iszero (.bin .or held (.un .iszero x))) revertEmpty
            (← alternatives (j + 1) τs (ws.drop τ.size))

/-- Applies a check to each of `n` values of `size` leaves. -/
def eachChunk (check : List Ir.Expr → LowerM Ir.Code → LowerM Ir.Code) (size : Nat) :
    Nat → List Ir.Expr → LowerM Ir.Code → LowerM Ir.Code
  | 0, _, rest => rest
  | n + 1, ws, rest => check (ws.take size) (eachChunk check size n (ws.drop size) rest)

mutual
/-- Reverts unless each sum in a value, given by its leaves, is as its
encoding must be (`ownCheck`); the sums of an array are its values'
matter.  Nothing for a type without sums. -/
def canonical : Ty → List Ir.Expr → LowerM Ir.Code → LowerM Ir.Code
  | .tuple τs _, ws, rest => canonicalAll τs ws rest
  | .vector a n _, ws, rest =>
    if hasSum a then eachChunk (canonical a) a.size n ws rest else rest
  | .sum τs _ _, tag :: ws, rest => do
    sumOnly τs
    ownCheck tag τs ws (canonicalAll τs ws rest)
  | _, _, rest => rest
/-- `canonical` for the members of a tuple, given their leaves. -/
def canonicalAll : List Ty → List Ir.Expr → LowerM Ir.Code → LowerM Ir.Code
  | [], _, rest => rest
  | τ :: τs, ws, rest => canonical τ (ws.take τ.size) (canonicalAll τs (ws.drop τ.size) rest)
end

end Omegyu.Compile
