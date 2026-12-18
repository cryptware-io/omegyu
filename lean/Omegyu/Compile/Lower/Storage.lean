import Omegyu.Compile.Lower.Measure

/-!
# Values in storage

A value is kept from a slot a leaf to a slot, as `Omegyu/Logic/Layout.lean`
traces it (`Ty.trace`): a static leaf is its word; a byte string is laid
out as Solidity lays one out, short in its slot and long from the hash of
its slot on; an array has its count in its slot and its values from the
hash of its slot on, `size` slots each, laid out again as values are.

A write of a shorter string or array leaves the words of the longer one
beyond its length or count.  None of them is read again: a value is read
from its length and count on, and the next write of a longer one writes
every word it reads.

A mapping hashes the words of its key (`Ty.encode`) followed by its slot.
-/

namespace Omegyu

mutual
/-- Only the tag width matters for a sum's in-memory representation.
The ABI codec also checks byte offsets when reading external data. -/
def Ty.tagsFit : Ty → Bool
  | .sum ts _ _ => decide (ts.length < 2 ^ 256) && Values.tagsFit ts
  | .tuple ts _ => Values.tagsFit ts
  | .vector a _ _ | .array a => a.tagsFit
  | _ => true
def Values.tagsFit : List Ty → Bool
  | [] => true
  | t :: ts => t.tagsFit && Values.tagsFit ts
end

end Omegyu

namespace Omegyu.Compile

/-- A stored sum has one tag slot, including sums in array elements and
nested alternatives. Check the entire accessed type once before generating
either a read or a write. -/
def withStorageTags (τ : Ty) (k : LowerM Ir.Code) : LowerM Ir.Code :=
  if τ.tagsFit then k else throw "a stored sum needs more than one tag word"

/-- The number of words the bytes of a string of a length take. -/
def wordsOf (length : Ir.Expr) : Ir.Expr := .bin .shr (lit 5) (.bin .add length (lit 31))

/-- The address of word `i` of the bytes of a string in memory. -/
def wordAt (p i : Ir.Expr) : Ir.Expr := .bin .add (plus p 32) (.bin .shl (lit 5) i)

/-- A slot hashed with a word, as Solidity hashes a mapping's key with its
slot. -/
def hashedWith (slot key : Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code := do
  let v ← freshVar
  return .mstore (lit 0) key (.mstore (lit 0x20) slot
    (.keccak v (lit 0) (lit 0x40) (← use (.var v))))

/-- The slot of a list's first element: the hash of the list's slot, as
Solidity keeps an array's values; computed now when the slot is known. -/
def elements (slot : Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code := do
  match slot with
  | .lit w => use (.lit (U256.ofBytes (Keccak.hash (U256.toBytes w))))
  | slot =>
    let v ← freshVar
    return .mstore (lit 0) slot (.keccak v (lit 0) (lit 0x20) (← use (.var v)))

/-- The slot `i` words after a slot. -/
def slotAt (slot : Ir.Expr) (i : Nat) : Ir.Expr :=
  if i = 0 then slot else .bin .add slot (lit i)

/-- Writes the words of `count` values in turn with `one`, each given its
leaves, `size` of those left; gives where the last ends. -/
def serialEach (one : List Ir.Expr → Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code)
    (size : Nat) : (count : Nat) → List Ir.Expr → Ir.Expr → (Ir.Expr → LowerM Ir.Code) →
    LowerM Ir.Code
  | 0, _, to, use => use to
  | count + 1, ws, to, use =>
    one (ws.take size) to fun to => serialEach one size count (ws.drop size) to use

mutual
/-- Writes the words of a value, given its leaves, to memory from `to`, and
gives where they end: `Ty.encode`'s when `counted`, `Ty.inPlace`'s, without
lengths and counts, otherwise.  Nothing is allocated: the words go where
`to` says. -/
def serial (counted : Bool) : (τ : Ty) → List Ir.Expr → (to : Ir.Expr) →
    (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code
  | .tuple τs _, ws, to, use => serials counted τs ws to use
  | .vector a n _, ws, to, use => serialEach (serial counted a) a.size n ws to use
  | .sum τs _ _, ws, to, use => do
    let tag ← oneWord "a tag" (ws.take 1)
    named to fun to => do
      return .mstore to tag (← serials counted τs (ws.drop 1) (plus to 32) use)
  | .bytes, ws, to, use | .string, ws, to, use => do
    let p ← oneWord "a byte string" ws
    named p fun p => named to fun to => do
      let length ← freshVar
      let moved ←
        if counted then
          named (Codec.span (.var length)) fun size => do
            return .mcopy to p size (← named (.bin .add to size) use)
        else
          named (Codec.ceil32 (.var length)) fun size => do
            return .mcopy to (plus p 32) size (← named (.bin .add to size) use)
      return .mload length p moved
  | .array a, ws, to, use => do
    let p ← oneWord "an array" ws
    named p fun p => named to fun to => do
      let count ← freshVar
      let n : Ir.Expr := .var count
      let written ←
        if a.dynamic then
          (fun values => if counted then .mstore to n values else values) <$>
            repeated n [if counted then plus to 32 else to]
              (fun i state continue_ => do
                let cursor ← oneWord "a cursor" state
                loadAt (itemAt p i a.size) a.size fun xs =>
                  serial counted a xs cursor fun next => continue_ [next])
              fun state => do use (← oneWord "a cursor" state)
        else
          -- Static values in memory are their words: one move.
          named (plus (times n (32 * a.size)) (if counted then 32 else 0)) fun size => do
            return .mcopy to (if counted then p else plus p 32) size
              (← named (.bin .add to size) use)
      return .mload count p written
  | _, ws, to, use => named to fun to => do
    return storeAt to ws (← use (plus to (32 * ws.length)))
/-- Writes the words of the members of a tuple in turn, as `serial` does. -/
def serials (counted : Bool) : List Ty → List Ir.Expr → (to : Ir.Expr) →
    (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code
  | [], _, to, use => use to
  | τ :: τs, ws, to, use =>
    serial counted τ (ws.take τ.size) to fun to => serials counted τs (ws.drop τ.size) to use
end

/-- Hash a dynamic topic or mapping key above the heap. A mapping key
includes lengths and counts and ends with the mapping's slot. -/
def hashSerial (slot : Option Ir.Expr) (τ : Ty) (ws : List Ir.Expr)
    (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code :=
  let extra := slot.toList.length
  let fmt := if slot.isSome then Codec.Format.key else .topic
  allocate (lit 0) fun buffer =>
    Codec.checkOutput (τ.hashFits extra) buffer extra (Codec.measure fmt τ ws) <|
      serial slot.isSome τ ws buffer fun stop => do
        let v ← freshVar
        let size := Ir.Expr.bin .sub (plus stop (32 * extra)) buffer
        return storeAt stop slot.toList (.keccak v buffer size (← use (.var v)))

/-- The slot of a mapping's entry: the hash of the words of the key
(`Ty.encode`) followed by the mapping's slot.  A key of one word is hashed
as Solidity hashes it; a static key's words are written to scratch memory,
a dynamic key's after the allocated memory, which nothing allocates
meanwhile. -/
def hashed (slot : Ir.Expr) (κ : Ty) (ws : List Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) :
    LowerM Ir.Code := do
  if κ.dynamic then hashSerial (some slot) κ ws use
  else
    match ws with
    | [w] => hashedWith slot w use
    | ws => do
      reserve (32 * (ws.length + 1))
      let v ← freshVar
      return storeWords 0 ws (.mstore (lit (32 * ws.length)) slot
        (.keccak v (lit 0) (lit (32 * (ws.length + 1))) (← use (.var v))))

/-- Reads the byte string a slot holds, laid out as Solidity lays one out:
one of fewer than 32 bytes is in the slot, with twice its length in the
last byte; a longer one is in the slots from the hash of the slot on, and
the slot holds twice its length, plus one. -/
def loadString (region : Region) (slot : Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) :
    LowerM Ir.Code := do
  let header ← freshVar
  let h : Ir.Expr := .var header
  let read ← merge 1 (fun ws => do use (← oneWord "a byte string" ws)) false fun use _ => do
    let short ← allocate (lit 64) fun m => do
      return .mstore m (.bin .shr (lit 1) (.bin .and h (lit 0xff)))
        (.mstore (plus m 32) (.bin .shl (lit 8) (.bin .shr (lit 8) h)) (← use [m]))
    let long ← named (.bin .shr (lit 1) h) fun length =>
      allocate (Codec.span length) fun m => do
        let first ← freshVar
        let copied ← repeated (wordsOf length) []
          (fun i _ continue_ => do
            let w ← freshVar
            return .sload w region (.bin .add (.var first) i)
              (.mstore (wordAt m i) (.var w) (← continue_ [])))
          fun _ => use [m]
        return .mstore m length (.mstore (lit 0) slot (.keccak first (lit 0) (lit 0x20) copied))
    return .branch (.bin .and h (lit 1)) long short
  return .sload header region slot read

/-- Writes a byte string in memory to a slot, as `loadString` reads it. -/
def storeString (region : Region) (slot p : Ir.Expr) (rest : LowerM Ir.Code) :
    LowerM Ir.Code := do
  let length ← freshVar
  let n : Ir.Expr := .var length
  let written ← merge 0 (fun _ => rest) false fun use _ => do
    let short : Ir.Code ← do
      let w ← freshVar
      -- Only the bytes of the string: an empty one has no word of them.
      let bytes : Ir.Expr :=
        .bin .and (.var w) (.un .not (.bin .shr (.bin .shl (lit 3) n) (.un .not (lit 0))))
      pure (.mload w (plus p 32)
        (.sstore region slot (.bin .or bytes (.bin .shl (lit 1) n)) (← use [])))
    let long : Ir.Code ← do
      let first ← freshVar
      let copied ← repeated (wordsOf n) []
        (fun i _ continue_ => do
          let w ← freshVar
          return .mload w (wordAt p i)
            (.sstore region (.bin .add (.var first) i) (.var w) (← continue_ [])))
        fun _ => use []
      pure (.sstore region slot (.bin .add (.bin .shl (lit 1) n) (lit 1))
        (.mstore (lit 0) slot (.keccak first (lit 0) (lit 0x20) copied)))
    return .branch (.bin .lt n (lit 32)) short long
  return .mload length p written

/-- Reads the leaves of `count` values in turn with `one`, each from its
first word, `size` words apart. -/
def loadEach (one : Nat → Use → LowerM Ir.Code) (size : Nat) :
    (count : Nat) → Nat → Use → LowerM Ir.Code
  | 0, _, use => use []
  | count + 1, i, use =>
    one i fun ws => loadEach one size count (i + size) fun rest => use (ws ++ rest)

/-- Writes the leaves of `count` values in turn with `one`, each from its
first word, `size` words and leaves apart. -/
def storeEach (one : Nat → List Ir.Expr → LowerM Ir.Code → LowerM Ir.Code) (size : Nat) :
    (count : Nat) → Nat → List Ir.Expr → LowerM Ir.Code → LowerM Ir.Code
  | 0, _, _, rest => rest
  | count + 1, i, ws, rest =>
    one i (ws.take size) (storeEach one size count (i + size) (ws.drop size) rest)

/-- Writes words to the slots from word `i` of the slots from `slot` on. -/
def storeWordsAt (region : Region) (slot : Ir.Expr) : Nat → List Ir.Expr → LowerM Ir.Code →
    LowerM Ir.Code
  | _, [], rest => rest
  | i, w :: ws, rest => do
    return .sstore region (slotAt slot i) w (← storeWordsAt region slot (i + 1) ws rest)

/-- Reads the word of a static leaf, at word `i` of the slots from `slot`. -/
def loadWord (region : Region) (slot : Ir.Expr) (i : Nat) (use : Use) : LowerM Ir.Code := do
  let v ← freshVar
  return .sload v region (slotAt slot i) (← use [.var v])

mutual
/-- Reads the leaves of a value whose words start at word `i` of the slots
from `slot`: a static leaf the word there, a byte string as `loadString`
reads it, an array its count there and its values from the hash of that
slot on, each read as a value. -/
def loadValue (region : Region) (slot : Ir.Expr) : Ty → Nat → Use → LowerM Ir.Code
  | .tuple τs _, i, use => loadValues region slot τs i use
  | .vector a n _, i, use => loadEach (fun i use => loadValue region slot a i use) a.size n i use
  | .wide k, i, use => loadEach (loadWord region slot) 1 (k + 2) i use
  | .sum τs _ _, i, use =>
    loadWord region slot i fun tag => loadValues region slot τs (i + 1) fun ws => use (tag ++ ws)
  | .bytes, i, use | .string, i, use =>
    named (slotAt slot i) fun here => loadString region here fun p => use [p]
  | .array a, i, use => named (slotAt slot i) fun here => do
    let count ← freshVar
    let n : Ir.Expr := .var count
    let read ← allocate (plus (times n (32 * a.size)) 32) fun p => do
      let filled ←
        if a.size = 0 then use [p]
        else elements here fun first => named first fun first =>
          if a.dynamic then
            repeated n []
              (fun j _ continue_ => named (sum first (times j a.size)) fun base =>
                loadValue region base a 0 fun ws => do
                  return storeAt (itemAt p j a.size) ws (← continue_ []))
              fun _ => use [p]
          else
            -- Static values are their words, in a row.
            repeated (times n a.size) []
              (fun k _ continue_ => do
                let w ← freshVar
                return .sload w region (.bin .add first k)
                  (.mstore (.bin .add (plus p 32) (times k 32)) (.var w) (← continue_ [])))
              fun _ => use [p]
      return .mstore p n filled
    return .sload count region here read
  | _, i, use => loadWord region slot i use
/-- Reads the leaves of the members of a tuple in turn, from word `i` on. -/
def loadValues (region : Region) (slot : Ir.Expr) : List Ty → Nat → Use → LowerM Ir.Code
  | [], _, use => use []
  | τ :: τs, i, use =>
    loadValue region slot τ i fun ws => loadValues region slot τs (i + τ.size) fun rest =>
      use (ws ++ rest)
end

mutual
/-- Writes the leaves of a value from word `i` of the slots from `slot`, as
`loadValue` reads them. -/
def storeValue (region : Region) (slot : Ir.Expr) : Ty → Nat → List Ir.Expr →
    LowerM Ir.Code → LowerM Ir.Code
  | .tuple τs _, i, ws, rest => storeValues region slot τs i ws rest
  | .vector a n _, i, ws, rest =>
    storeEach (fun i ws rest => storeValue region slot a i ws rest) a.size n i ws rest
  | .sum τs _ _, i, ws, rest => do
    return .sstore region (slotAt slot i) (← oneWord "a tag" (ws.take 1))
      (← storeValues region slot τs (i + 1) (ws.drop 1) rest)
  | .bytes, i, ws, rest | .string, i, ws, rest => do
    let w ← oneWord "a byte string" ws
    named (slotAt slot i) fun here => named w fun p => storeString region here p rest
  | .array a, i, ws, rest => do
    let w ← oneWord "an array" ws
    named (slotAt slot i) fun here => named w fun p => do
      let count ← freshVar
      let n : Ir.Expr := .var count
      let written ←
        if a.size = 0 then rest
        else elements here fun first => named first fun first =>
          if a.dynamic then
            repeated n []
              (fun j _ continue_ =>
                loadAt (itemAt p j a.size) a.size fun xs =>
                  named (sum first (times j a.size)) fun base =>
                    storeValue region base a 0 xs (continue_ []))
              fun _ => rest
          else
            repeated (times n a.size) []
              (fun k _ continue_ => do
                let w ← freshVar
                return .mload w (.bin .add (plus p 32) (times k 32))
                  (.sstore region (.bin .add first k) (.var w) (← continue_ [])))
              fun _ => rest
      return .mload count p (.sstore region here n written)
  | _, i, ws, rest => storeWordsAt region slot i ws rest
/-- Writes the leaves of the members of a tuple in turn, from word `i` on. -/
def storeValues (region : Region) (slot : Ir.Expr) : List Ty → Nat → List Ir.Expr →
    LowerM Ir.Code → LowerM Ir.Code
  | [], _, _, rest => rest
  | τ :: τs, i, ws, rest =>
    storeValue region slot τ i (ws.take τ.size)
      (storeValues region slot τs (i + τ.size) (ws.drop τ.size) rest)
end

end Omegyu.Compile
