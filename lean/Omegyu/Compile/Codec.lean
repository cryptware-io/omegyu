import Omegyu.Compile.Lower.Basic
import Omegyu.Lang.Abi

/-!
# The ABI in intermediate code

Reading and writing the ABI's encoding of values (`Omegyu/Lang/Abi.lean`),
as intermediate code on their leaves.

Reading is strict, as `Values.decode` is: the offset of a dynamic component
must be where the tails before it end, a byte string must lie within the
data and be followed by zeros up to a whole word, and a static word must
encode a value of its type.  Anything else reverts without data.  Data is
read from the call data, where a byte string is copied to memory, or from
memory, where it is used in place: the ABI lays a string out as memory
holds one.

An array in memory is its count, then the leaves of its values, as many
words each as their type has leaves.  For static values that is the ABI's
layout, so an array of them is copied whole and its words checked after;
an array of dynamic values is read and written a value at a time, each
where the one before ended.

Writing copies each byte string, its length word and padding included, in
one move.
-/

namespace Omegyu.Compile.Codec

/-- A number of bytes rounded up to whole words. -/
def ceil32 : Ir.Expr → Ir.Expr
  | .lit w => lit ((w.toNat + 31) / 32 * 32)
  | e => .bin .and (.bin .add e (lit 31)) (.un .not (lit 31))

/-- The bytes a byte string of a length takes: its length word, and its
bytes up to a whole word. -/
def span (length : Ir.Expr) : Ir.Expr := plus (ceil32 length) 32

mutual
/-- Whether the codec takes a type: every sum in it has fewer than `2 ^ 256`
alternatives, so one tag word, and every tuple, sum, fixed array and wide
integer in it fewer than `2 ^ 64` words, so that no offset computed from a
size known now wraps around. -/
def _root_.Omegyu.Ty.small : Ty → Bool
  | .tuple τs _ => decide (Values.size τs < 2 ^ 64) && Values.small τs
  | .sum τs _ _ =>
    decide (τs.length < 2 ^ 256) && decide (Values.size τs < 2 ^ 64) && Values.small τs
  | .array a => a.small
  | .vector a n _ => decide (n * a.size < 2 ^ 64) && a.small
  | .wide k => decide (k + 2 < 2 ^ 64)
  | .uint _ | .int _ | .address | .bool | .fixed _ | .bytes | .string => true
/-- Whether the codec takes each of some types. -/
def _root_.Omegyu.Values.small : List Ty → Bool
  | [] => true
  | τ :: τs => τ.small && Values.small τs
end

/-- Refuses to compile values of types the codec does not take
(`Ty.small`), or whose words from `head` bytes into a tuple end `2 ^ 64`
bytes or more into it. -/
def addressable (τs : List Ty) (head : Nat) : LowerM Unit := do
  unless Values.small τs && decide (head + 32 * Values.size τs < 2 ^ 64) do
    throw ("values encoded in 2 ^ 64 bytes or more, with a tuple, sum, fixed array or " ++
      "wide integer of 2 ^ 64 words or more, or a sum of 2 ^ 256 alternatives or more " ++
      "are not compiled")

/-- Where encoded values are read from. -/
structure Source where
  /-- The word at a byte offset. -/
  word : Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code
  /-- The offset the data ends at. -/
  stop : Ir.Expr
  /-- The number of whole words of the data from the start of the encoding:
  the most values of no words an array there can have (`Ty.abiAt`). -/
  words : Ir.Expr
  /-- The byte string at an offset, which takes `span` bytes there, as a
  value: its address in memory. -/
  string : (start span : Ir.Expr) → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code

/-- The call data, whose encoding starts after the selector. -/
def calldata : Source where
  word offset use := use (.input .calldata offset)
  stop := .env .calldatasize
  words := .bin .shr (lit 5) (.bin .sub (.env .calldatasize) (lit 4))
  string start span use :=
    allocate span fun p => do return .calldatacopy p start span (← use p)

/-- Memory from the start of an encoding up to an offset. -/
def memory (start stop : Ir.Expr) : Source where
  word offset use := do
    let v ← freshVar
    return .mload v offset (← use (.var v))
  stop := stop
  words := .bin .shr (lit 5) (.bin .sub stop start)
  string start _ use := use start

/-- Reads static leaves a word apart from an offset, each checked to encode
a value of its type as it is read. -/
def words (src : Source) : List Ty → Ir.Expr → Use → LowerM Ir.Code
  | [], _, use => use []
  | τ :: τs, offset, use =>
    src.word offset fun w => named w fun v => do
      return validated [τ] [v] (← words src τs (plus offset 32) fun vs => use (v :: vs))

/-- Reads the byte string whose offset is the word at `head` in the head of
a tuple at `base`, and which must start at `tail`; gives it and where it
ends. -/
def string (src : Source) (base head tail : Ir.Expr)
    (use : List Ir.Expr → Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code :=
  src.word head fun offset => do
    let found ← named (sum base tail) fun start => do
      let read ← src.word start fun length => named length fun length => do
        let sized ← named (span length) fun size => do
          -- The bytes from the string's last to a whole word are zeros:
          -- the high bytes of the word that follows it.
          let padding : Ir.Expr := .bin .and (.bin .sub (lit 0) length) (lit 31)
          let checked ← src.word (.bin .add (plus start 32) length) fun after => do
            let rest ← src.string start size fun p => named (sum tail size) fun tail => use [p] tail
            return .branch (.bin .shr (.bin .sub (lit 256) (.bin .shl (lit 3) padding)) after)
              revertEmpty rest
          return .branch (.bin .gt (.bin .add start size) src.stop) revertEmpty checked
        -- A length within the data, so that nothing computed from it wraps.
        return .branch (.bin .gt length src.stop) revertEmpty sized
      return .branch (.bin .gt (plus start 32) src.stop) revertEmpty read
    return .branch (.bin .xor offset tail) revertEmpty found

/-- Reverts unless each value of an array in memory, of `count` static
values of a type, encodes a value of the type, its sums included.  Nothing
when every word does. -/
def checked (a : Ty) (p count : Ir.Expr) (rest : LowerM Ir.Code) : LowerM Ir.Code :=
  let types := leaves a
  if types.all (fun τ => (invalid τ (lit 0)).isNone) && !hasSum a then rest
  else
    repeated count []
      (fun i _ continue_ =>
        named (itemAt p i types.length) fun item =>
          loadAt item types.length fun ws => do
            return validated types ws (← canonical a ws (continue_ [])))
      fun _ => rest

/-- Reads a dynamic tuple whose offset is the word at `head` in the head of
a tuple at `base`, and which must start at `tail`.  Its own head, of
`heads` words, must lie within the data; `body` reads its members from
where it starts, and gives their leaves and where its tails end. -/
def nested (src : Source) (heads : Nat) (base head tail : Ir.Expr)
    (body : Ir.Expr → (List Ir.Expr → Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code)
    (use : List Ir.Expr → Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code :=
  src.word head fun offset => do
    let found ← named (sum base tail) fun inner => do
      let rest ← body inner fun ws ended => named (sum tail ended) fun tail => use ws tail
      return .branch (.bin .gt (plus inner (32 * heads)) src.stop) revertEmpty rest
    return .branch (.bin .xor offset tail) revertEmpty found

/-- Reads values `k` to `k + n - 1` in turn with `step`, each given where
the tails so far end, and gives the leaves of all and where the tails then
end. -/
def each (step : Nat → Ir.Expr → (List Ir.Expr → Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code) :
    (k n : Nat) → Ir.Expr → (List Ir.Expr → Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code
  | _, 0, tail, use => use [] tail
  | k, n + 1, tail, use =>
    step k tail fun ws tail => each step (k + 1) n tail fun rest tail => use (ws ++ rest) tail

mutual
/-- Reads the component whose head is the word at `head` in the head of a
tuple at `base`, whose next tail must start at `tail`; gives its leaves and
where the tails then end.  A dynamic fixed array is a tuple of its values. -/
def component (src : Source) : Ty → (base head tail : Ir.Expr) →
    (List Ir.Expr → Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code
  | .bytes, base, head, tail, use => string src base head tail use
  | .string, base, head, tail, use => string src base head tail use
  | .array a, base, head, tail, use =>
    src.word head fun offset => do
      let found ← named (sum base tail) fun start => do
        let read ← src.word start fun count => named count fun count => do
          let values ←
            if a.dynamic then
              -- A tuple after the length word: an offset for each value,
              -- then the values where the offsets say, in order.
              named (plus start 32) fun inner => do
                let filled ← allocate (plus (times count (32 * a.size)) 32) fun p => do
                  let read ← repeated count [times count 32]
                    (fun i state continue_ => do
                      let cursor ← oneWord "a cursor" state
                      component src a inner (.bin .add inner (times i 32)) cursor
                        fun ws ended => do
                          return storeAt (itemAt p i a.size) ws (← continue_ [ended]))
                    fun state => do
                      let ended ← oneWord "a cursor" state
                      named (.bin .add (plus tail 32) ended) fun tail => use [p] tail
                  return .mstore p count read
                return .branch (.bin .gt (.bin .add inner (times count 32)) src.stop)
                  revertEmpty filled
            else
              -- Static values are their words: the array is laid out
              -- as memory holds one.
              named (plus (times count (32 * a.size)) 32) fun size => do
                let rest ← src.string start size fun p =>
                  checked a p count
                    (named (.bin .add tail size) fun tail => use [p] tail)
                return .branch (.bin .gt (.bin .add start size) src.stop) revertEmpty rest
          -- A count within the data, so that nothing computed from it
          -- wraps; of values of no words, at most the words of the data,
          -- as `Ty.abiAt` reads them.
          let most := if a.size = 0 then src.words else src.stop
          return .branch (.bin .gt count most) revertEmpty values
        return .branch (.bin .gt (plus start 32) src.stop) revertEmpty read
      return .branch (.bin .xor offset tail) revertEmpty found
  | .tuple τs ns, base, head, tail, use =>
    if Values.dynamic τs then
      nested src (Values.headSize τs) base head tail
        (fun inner => members src inner τs 0 (lit (32 * Values.headSize τs))) use
    else
      words src (leavesAll τs) head fun ws => canonical (.tuple τs ns) ws (use ws tail)
  | .vector a n p, base, head, tail, use =>
    if a.dynamic then
      nested src n base head tail
        (fun inner => each (fun k => component src a inner (plus inner (32 * k))) 0 n
          (lit (32 * n)))
        use
    else
      words src (List.replicate n (leaves a)).flatten head fun ws =>
        canonical (.vector a n p) ws (use ws tail)
  -- A dynamic sum is the tuple of its tag and its alternatives, each read
  -- as a member; a static one its words.
  | .sum τs ns l, base, head, tail, use =>
    if Values.dynamic τs then do
      sumOnly τs
      nested src (1 + Values.headSize τs) base head tail
        (fun inner use => src.word inner fun tag => named tag fun tag =>
          members src inner τs 32 (lit (32 * (1 + Values.headSize τs))) fun ws ended =>
            ownCheck tag τs ws (use (tag :: ws) ended))
        use
    else words src (leaves (.sum τs ns l)) head fun ws => canonical (.sum τs ns l) ws (use ws tail)
  | τ, _, head, tail, use => words src (leaves τ) head fun ws => use ws tail
/-- Reads the members of a tuple at `base` from the byte `head` of its head
on, the tails starting at `tail`; gives their leaves and where the tails
then end. -/
def members (src : Source) (base : Ir.Expr) : List Ty → (head : Nat) → (tail : Ir.Expr) →
    (List Ir.Expr → Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code
  | [], _, tail, use => use [] tail
  | τ :: τs, head, tail, use =>
    component src τ base (plus base head) tail fun ws tail =>
      members src base τs (head + 32 * τ.headSize) tail fun rest tail => use (ws ++ rest) tail
end

/-- Reads the values of a tuple at `base` from the word `head` of its head
on, the tails starting at `tail`, and gives the leaves of each. -/
def components (src : Source) (base : Ir.Expr) : List Ty → (head : Nat) → (tail : Ir.Expr) →
    (List (List Ir.Expr) → LowerM Ir.Code) → LowerM Ir.Code
  | [], _, _, use => use []
  | τ :: τs, head, tail, use => do
    addressable (τ :: τs) head
    component src τ base (plus base head) tail fun ws tail =>
      components src base τs (head + 32 * τ.headSize) tail fun rest => use (ws :: rest)

/-- Reads the values of a tuple at `base`, and gives the leaves of each.
Reverts unless the data starts with the encoding of values of the types. -/
def decode (src : Source) (τs : List Ty) (base : Ir.Expr)
    (use : List (List Ir.Expr) → LowerM Ir.Code) : LowerM Ir.Code := do
  let heads := Values.headSize τs
  let rest ← components src base τs 0 (lit (32 * heads)) use
  return if heads = 0 then rest
    else .branch (.bin .lt src.stop (plus base (32 * heads))) revertEmpty rest

/-- Writes a dynamic tuple as a component of a tuple at `base`: its offset
at `head`, and the tuple at `tail`, its members written by `body` from
where it starts; gives where the tails then end. -/
def nestedOut (base head tail : Ir.Expr)
    (body : Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code)
    (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code := do
  let inner ← named (sum base tail) fun inner =>
    body inner fun ended => named (sum tail ended) use
  return .mstore head tail inner

/-- Writes values `k` to `k + n - 1` in turn with `step`, each given its
leaves, `size` of the leaves left, and where the tails so far end; gives
where the tails then end. -/
def eachOut (step : Nat → List Ir.Expr → Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code)
    (size : Nat) : (k n : Nat) → List Ir.Expr → Ir.Expr → (Ir.Expr → LowerM Ir.Code) →
    LowerM Ir.Code
  | _, 0, _, tail, use => use tail
  | k, n + 1, ws, tail, use =>
    step k (ws.take size) tail fun tail => eachOut step size (k + 1) n (ws.drop size) tail use

/-- Writes a byte string as a component of a tuple at `base`: its offset at
`head`, and at `tail` the string as memory holds it. -/
def putString (ws : List Ir.Expr) (base head tail : Ir.Expr)
    (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code := do
  let p ← oneWord "a byte string" ws
  let length ← freshVar
  let copied ← named (span (.var length)) fun size => do
    return .mcopy (sum base tail) p size (← named (sum tail size) use)
  return .mstore head tail (.mload length p copied)

mutual
/-- Writes a component of a tuple at `base`: its head at `head`, and what
it has of a tail at `tail`; gives where the tails then end. -/
def put : Ty → List Ir.Expr → (base head tail : Ir.Expr) →
    (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code
  | .bytes, ws, base, head, tail, use => putString ws base head tail use
  | .string, ws, base, head, tail, use => putString ws base head tail use
  | .array a, ws, base, head, tail, use => do
    let p ← oneWord "an array" ws
    let count ← freshVar
    let n : Ir.Expr := .var count
    let written ← named (sum base tail) fun start =>
      if a.dynamic then
        named (plus start 32) fun inner => do
          let values ← repeated n [times n 32]
            (fun i state continue_ => do
              let cursor ← oneWord "a cursor" state
              loadAt (itemAt p i a.size) a.size fun ws =>
                put a ws inner (.bin .add inner (times i 32)) cursor fun ended =>
                  continue_ [ended])
            fun state => do
              named (.bin .add (plus tail 32) (← oneWord "a cursor" state)) use
          return .mstore start n values
      else
        -- Static values in memory are their encoding: one move.
        named (plus (times n (32 * a.size)) 32) fun size => do
          return .mcopy start p size (← named (.bin .add tail size) use)
    return .mstore head tail (.mload count p written)
  | .tuple τs _, ws, base, head, tail, use =>
    if Values.dynamic τs then
      nestedOut base head tail
        (fun inner => putMembers τs ws inner 0 (lit (32 * Values.headSize τs))) use
    else return storeAt head ws (← use tail)
  | .vector a n _, ws, base, head, tail, use =>
    if a.dynamic then
      nestedOut base head tail
        (fun inner => eachOut (fun k ws => put a ws inner (plus inner (32 * k))) a.size 0 n ws
          (lit (32 * n)))
        use
    else return storeAt head ws (← use tail)
  | .sum τs _ _, ws, base, head, tail, use =>
    if Values.dynamic τs then
      nestedOut base head tail
        (fun inner use => do
          let rest ← putMembers τs (ws.drop 1) inner 32 (lit (32 * (1 + Values.headSize τs))) use
          return storeAt inner (ws.take 1) rest)
        use
    else return storeAt head ws (← use tail)
  | _, ws, _, head, tail, use => return storeAt head ws (← use tail)
/-- Writes the members of a tuple at `base`, given their leaves, from the
byte `head` of its head on, the tails from `tail`; gives where the tails
then end. -/
def putMembers : List Ty → List Ir.Expr → (base : Ir.Expr) → (head : Nat) → (tail : Ir.Expr) →
    (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code
  | [], _, _, _, tail, use => use tail
  | τ :: τs, ws, base, head, tail, use =>
    put τ (ws.take τ.size) base (plus base head) tail fun tail =>
      putMembers τs (ws.drop τ.size) base (head + 32 * τ.headSize) tail use
end

/-- The top-level tuple has the same head and tails as any nested tuple. -/
def encode (τs : List Ty) (ws : List Ir.Expr) (base : Ir.Expr)
    (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code := do
  addressable τs 0
  putMembers τs ws base 0 (lit (32 * Values.headSize τs)) use

end Omegyu.Compile.Codec
