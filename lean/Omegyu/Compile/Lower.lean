import Omegyu.Compile.Lower.Signed
import Omegyu.Compile.Lower.Storage

/-!
# From statements to intermediate code

A typed statement becomes code on words.  A variable of a statement is the
expressions of its leaves, so pairing and projection cost nothing, and an
expression that cannot fail stays an expression.  What can fail, checked
arithmetic and the conditional forms that compute only what they need,
becomes steps and branches, in the order the meaning computes them.

The translation is in continuation style: the code of a statement is given
the code that uses its value.  Where two paths meet, a short continuation
that ends the method is repeated on each; any other becomes a join point.

Values that cross the contract's boundary, in a revert, an event, a call
or what a call returned, are written and read by `Codec`: in scratch memory
when all are static, above the heap when any is dynamic.
-/

namespace Omegyu.Compile

def envExpr : EnvVar τ → Ir.Expr
  | .self => .env .address
  | .caller => .env .caller
  | .origin => .env .origin
  | .callvalue => .env .callvalue
  | .timestamp => .env .timestamp
  | .blockNumber => .env .number
  | .chainId => .env .chainid
  | .coinbase => .env .coinbase
  | .prevRandao => .env .prevrandao
  | .gasLimit => .env .gaslimit
  | .baseFee => .env .basefee
  | .blobBaseFee => .env .blobbasefee
  | .gasPrice => .env .gasprice

def hashInput : EnvHash → Ir.Input
  | .block => .blockHash
  | .blob => .blobHash

/-- A known minimum allocation that cannot fit must fail before turning
its size into a machine word. This check emits no code when it fits. -/
def needsSpace (bytes : Nat) (k : LowerM Ir.Code) : LowerM Ir.Code :=
  if bytes ≤ heapLimit then k else pure (.limit (.minimum bytes) (lit 0) (lit 0))

/-- A length word followed by the supplied payload words in fresh memory. -/
def buffer (length : Nat) (words : List Ir.Expr) (use : Use) : LowerM Ir.Code :=
  let size := 32 + 32 * words.length
  needsSpace size <| allocate (lit size) fun p => do
    return .mstore p (lit length) (storeAt (plus p 32) words (← use [p]))

/-- A byte string known now, written to memory. -/
def text (bytes : List UInt8) (use : Use) : LowerM Ir.Code :=
  buffer bytes.length ((Bytes.pack bytes).map .lit) use

/-- Array counts must fit in the word that stores or compares them. -/
def counted {α : Type} (n : Nat) (x : LowerM α) : LowerM α :=
  if n < 2 ^ 256 then x else throw "an array of 2 ^ 256 values or more is not compiled"

/-- Writes values known now to an array in memory from its value `k` on,
each lowered by `one`. -/
def constants {α : Type} (one : α → Use → LowerM Ir.Code) (p : Ir.Expr) (size : Nat) :
    List α → (k : Nat) → LowerM Ir.Code → LowerM Ir.Code
  | [], _, rest => rest
  | v :: vs, k, rest =>
    one v fun ws => do
      return storeAt (itemAt p (lit k) size) ws (← constants one p size vs (k + 1) rest)

/-- The leaves of values known now, each lowered by `one`, in turn. -/
def constantEach {α : Type} (one : α → Use → LowerM Ir.Code) : List α → Use → LowerM Ir.Code
  | [], use => use []
  | v :: vs, use => one v fun ws => constantEach one vs fun rest => use (ws ++ rest)

mutual
/-- The leaves of a value known now. -/
def constant : (τ : Ty) → τ.denote → Use → LowerM Ir.Code
  | .tuple τs _, vs, use => constantAll τs vs use
  | .vector a _ _, vs, use => constantEach (constant a) vs.1 use
  | .bytes, v, use => text v use
  | .string, v, use => text v use
  | .array a, vs, use =>
    let size := 32 + 32 * a.size * vs.length
    counted vs.length <| needsSpace size <| allocate (lit size) fun p => do
      return .mstore p (lit vs.length) (← constants (constant a) p a.size vs 0 (use [p]))
  | .sum τs _ _, v, use => do
    sumOnly τs
    constantAll τs (Choice.spread τs v) fun ws => use (lit (Choice.index τs v) :: ws)
  | τ, v, use => use ((τ.encode v).map .lit)
/-- The leaves of the members of a tuple known now, in turn. -/
def constantAll : (τs : List Ty) → Values τs → Use → LowerM Ir.Code
  | [], _, use => use []
  | τ :: τs, (x, xs), use => constant τ x fun ws => constantAll τs xs fun rest => use (ws ++ rest)
end

/-- The leaves of a sum's alternatives, given those of the one it holds:
zeros for the others. -/
def injected : {τs : List Ty} → Member τs τ → List Ir.Expr → Use → LowerM Ir.Code
  | _ :: τs, .here, ws, use => constantAll τs (Values.zero τs) fun rest => use (ws ++ rest)
  | σ :: _, .there m, ws, use => constant σ σ.zero fun first =>
    injected m ws fun rest => use (first ++ rest)

/-- Hash the bytes after a string's length word, without padding. -/
def hashText (what : String) (ws : List Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) :
    LowerM Ir.Code := do
  named (← oneWord what ws) fun p => do
    let length ← freshVar
    let v ← freshVar
    return .mload length p (.keccak v (plus p 32) (.var length) (← use (.var v)))

/-- Dynamic output is measured only when its type alone cannot bound
the allocation size. The writer leaves room for a length word so the
result can be retained without copying its payload. -/
def abiBounded (ts : List Ty) : Bool :=
  decide (32 + 32 * (Values.headSize ts + Values.tailBound ts) < 2 ^ 192)

def abiBuffer (ts : List Ty) (ws : List Ir.Expr) (use : Use) : LowerM Ir.Code :=
  if Values.dynamic ts then
    allocate (lit 0) fun p =>
      Codec.checkOutput (abiBounded ts) p 1 (Codec.measureMembers .abi ts ws) <|
        Codec.encode ts ws (plus p 32) fun size =>
          allocate (plus size 32) fun base => do
            return .mstore base size (← use [base])
  else buffer (32 * ws.length) ws use

/-- The code of an operation of one operand, given its leaves and what uses
the leaves of its result.  A checked one branches to Solidity's panic. -/
def unOp : UnOp a b → List Ir.Expr → Use → LowerM Ir.Code
  | .not, ws, use => do use [.un .iszero (← oneWord "a condition" ws)]
  | .complement t, ws, use => Signed.complement t ws use
  | .cast s t, ws, use => Signed.cast s t ws use
  | .fit s t, ws, use => Signed.fit s t ws use
  | .neg (n := n), ws, use => do Signed.neg n.val (← oneWord "a negation" ws) fun r => use [r]
  | .addressToUint, ws, use | .uintToAddress, ws, use => use ws
  | .boolToUint (n := n), ws, use => if n.val = 0 then use [lit 0] else use ws
  | .stringToBytes, ws, use | .bytesToString, ws, use | .ofTuple _, ws, use => use ws
  | .length, ws, use | .count, ws, use => do
    let p ← oneWord "a byte string" ws
    let v ← freshVar
    return .mload v p (← use [.var v])
  | .toArray (n := n), ws, use => counted n (buffer n ws use)
  | .ofArray (a := a) (n := n), ws, use => counted n do
    named (← oneWord "an array" ws) fun p => do
      let count ← freshVar
      let values ← loadAt (plus p 32) (n * a.size) use
      return .mload count p (.branch (.bin .eq (.var count) (lit n)) values (.panic 0x32))
  | .uintToFixed n _, ws, use => do
    use [.bin .shl (lit (256 - 8 * n.val)) (← oneWord "an unsigned integer" ws)]
  | .fixedToUint n _, ws, use => do
    use [.bin .shr (lit (256 - 8 * n.val)) (← oneWord "fixed bytes" ws)]
  | .abiEncode (ts := ts), ws, use => abiBuffer ts ws use
  | .packBE (n := n) _, ws, use => do
    let x ← oneWord "an unsigned integer" ws
    if n.val = 0 then buffer 0 [] use
    else buffer (n.val / 8) [.bin .shl (lit (256 - n.val)) x] use
  | .keccak, ws, use => hashText "a byte string" ws fun v => use [v]
  | .inj (τs := τs) m, ws, use => do
    sumOnly τs
    injected m ws fun rest => use (lit m.index :: rest)
  | .is m, ws, use => do use [.bin .eq (← oneWord "a tag" (ws.take 1)) (lit m.index)]
  | .payload m, ws, use => use (memberLeaves m (ws.drop 1))

/-- The code of an operation on one-word operands, given what uses its
result.  A checked operation branches to Solidity's panic. -/
def binOp : BinOp a b c → Ir.Expr → Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code
  | .add (n := n), x, y, use =>
    if n.val = 256 then
      -- The sum overflowed when it is below an operand.
      named x fun x => do
        let sum ← freshVar
        return .let_ sum (.bin .add x y)
          (.branch (.bin .lt (.var sum) x) (.panic 0x11) (← use (.var sum)))
    else do
      let sum ← freshVar
      return .let_ sum (.bin .add x y)
        (.branch (.bin .gt (.var sum) (lit (2 ^ n.val - 1))) (.panic 0x11) (← use (.var sum)))
  | .sub, x, y, use =>
    named x fun x => named y fun y =>
      return .branch (.bin .lt x y) (.panic 0x11) (← use (.bin .sub x y))
  | .mul (n := n), x, y, use =>
    if n.val ≤ 128 then do
      let product ← freshVar
      return .let_ product (.bin .mul x y)
        (.branch (.bin .gt (.var product) (lit (2 ^ n.val - 1))) (.panic 0x11)
          (← use (.var product)))
    else
      -- Sound when the first operand is zero or the product divided by it
      -- is the second.
      named x fun x => named y fun y => do
        let product ← freshVar
        let p : Ir.Expr := .var product
        let rest ← use p
        let ranged :=
          if n.val < 256 then .branch (.bin .gt p (lit (2 ^ n.val - 1))) (.panic 0x11) rest
          else rest
        return .let_ product (.bin .mul x y)
          (.branch (.bin .or (.un .iszero x) (.bin .eq (.bin .div p x) y)) ranged (.panic 0x11))
  | .div, x, y, use =>
    named y fun y => return .branch y (← use (.bin .div x y)) (.panic 0x12)
  | .mod, x, y, use =>
    named y fun y => return .branch y (← use (.bin .mod x y)) (.panic 0x12)
  | .wrapAdd (n := n), x, y, use => use (mask n.val (.bin .add x y))
  | .wrapSub (n := n), x, y, use => use (mask n.val (.bin .sub x y))
  | .wrapMul (n := n), x, y, use => use (mask n.val (.bin .mul x y))
  | .bitAnd, x, y, use => use (.bin .and x y)
  | .bitOr, x, y, use => use (.bin .or x y)
  | .bitXor, x, y, use => use (.bin .xor x y)
  | .shl (n := n), x, y, use => use (mask n.val (.bin .shl y x))
  | .shr, x, y, use => use (.bin .shr y x)
  | .lt, x, y, use => use (.bin .lt x y)
  | .le, x, y, use => use (.un .iszero (.bin .gt x y))
  | .eq, x, y, use => use (.bin .eq x y)
  | .chunk, p, i, use => do
    let len ← freshVar
    let w ← freshVar
    return .mload len p (.branch (.bin .lt i (.bin .div (plus (.var len) 31) (lit 32)))
      (.mload w (.bin .add (plus p 32) (.bin .mul (lit 32) i)) (← use (.var w)))
      (.panic 0x32))
  | .concat, x, y, use =>
    named x fun x => named y fun y => do
      let first ← freshVar
      let second ← freshVar
      let joined ← named (.bin .add (.var first) (.var second)) fun total =>
        allocate (Codec.span total) fun p => do
          let data := plus p 32
          -- The word at the end is zeroed first, so that zeros follow the
          -- bytes up to a whole word.
          return .mstore p total
            (.mstore (.bin .add data total) (lit 0)
              (.mcopy data (plus x 32) (.var first)
                (.mcopy (.bin .add data (.var first)) (plus y 32) (.var second) (← use p))))
      return .mload first x (.mload second y joined)
  | .item, _, _, _ | .snoc, _, _, _ | .index, _, _, _ =>
    throw "an array operation lowered as one on words"
  | .wide _, _, _, _ => throw "an operation on limbs lowered as one on words"
  | .signed op, x, y, use => Signed.binOp op x y use

/-- The value of an array at an index: its leaves, read where the array
keeps them.  An index from the count on fails as Solidity's does. -/
def item (size : Nat) (p i : Ir.Expr) (use : Use) : LowerM Ir.Code :=
  named p fun p => named i fun i => do
    let count ← freshVar
    let found ← named (itemAt p i size) fun address => loadAt address size use
    return .mload count p (.branch (.bin .lt i (.var count)) found (.panic 0x32))

/-- The leaves of the value of a fixed array at an index, given its leaves,
`size` of them for each of its `n` values.  An index known now costs
nothing; another is checked against the count and the value read from a
copy of the leaves in memory. -/
def index (size n : Nat) (ws : List Ir.Expr) (i : Ir.Expr) (use : Use) : LowerM Ir.Code :=
  match i with
  | .lit k => if k.toNat < n then use ((ws.drop (k.toNat * size)).take size) else pure (.panic 0x32)
  | i => counted n <| needsSpace (32 * ws.length) <| named i fun i =>
    allocate (lit (32 * ws.length)) fun p => do
      let found ← loadAt (.bin .add p (times i (32 * size))) size use
      return storeAt p ws (.branch (.bin .lt i (lit n)) found (.panic 0x32))

/-- The leaves of a fixed array with the value at an index replaced, as
`index` reads one. -/
def update (size n : Nat) (ws : List Ir.Expr) (i : Ir.Expr) (xs : List Ir.Expr) (use : Use) :
    LowerM Ir.Code :=
  match i with
  | .lit k =>
    if k.toNat < n then use (ws.take (k.toNat * size) ++ xs ++ ws.drop ((k.toNat + 1) * size))
    else pure (.panic 0x32)
  | i => counted n <| needsSpace (32 * ws.length) <| named i fun i =>
    allocate (lit (32 * ws.length)) fun p => do
      let read ← loadAt p ws.length use
      return storeAt p ws (.branch (.bin .lt i (lit n))
        (storeAt (.bin .add p (times i (32 * size))) xs read) (.panic 0x32))

/-- An array with one more value. The new buffer holds an updated count
and a copy of the original elements followed by the new leaves. -/
def snoc (size : Nat) (p : Ir.Expr) (x : List Ir.Expr) (use : Use) : LowerM Ir.Code :=
  needsSpace (32 + 32 * size) <| named p fun p => namedAll x fun x => do
    let count ← freshVar
    let copied ← named (plus (times (.var count) (32 * size)) 32) fun bytes =>
      allocate (plus bytes (32 * size)) fun q => do
        return .mcopy q p bytes
          (.mstore q (plus (.var count) 1) (storeAt (.bin .add q bytes) x (← use [q])))
    -- A zero stride gives no bound on the count from the buffer size.
    let checked := if size = 0 then
      .branch (plus (.var count) 1) copied (.limit .length (.var count) (lit 0))
    else copied
    return .mload count p checked

/-- The conjunction of two flags, one of which may be known. -/
def both (x y : Ir.Expr) : Ir.Expr :=
  match x, y with
  | .lit 1, y => y
  | x, .lit 1 => x
  | x, y => .bin .and x y

/-- Compare two single-word leaves. -/
def equalWord (xs ys : List Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code := do
  use (.bin .eq (← oneWord "a word" xs) (← oneWord "a word" ys))

/-- Compare length-prefixed buffers. The length counts bytes for packed
strings and elements for arrays. Only equal lengths need a traversal.
Zero-width elements are all equal. -/
def sameBuffer (size : Nat) (count : Ir.Expr → Ir.Expr)
    (one : List Ir.Expr → List Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code)
    (p q : Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code :=
  named p fun p => named q fun q => do
    let first ← freshVar
    let second ← freshVar
    let compared ← named (.bin .eq (.var first) (.var second)) fun sameCount =>
      if size = 0 then use sameCount
      else
        repeated (.bin .mul sameCount (count (.var first))) [lit 1]
          (fun i state continue_ => do
            let flag ← oneWord "a flag" state
            loadAt (itemAt p i size) size fun xs =>
              loadAt (itemAt q i size) size fun ys =>
                one xs ys fun same => continue_ [both flag same])
          fun state => do use (both sameCount (← oneWord "a flag" state))
    return .mload first p (.mload second q compared)

/-- Whether `n` values, `size` leaves each, are equal to `n` others, each
compared by `one`. -/
def equalEach (one : List Ir.Expr → List Ir.Expr → (Ir.Expr → LowerM Ir.Code) → LowerM Ir.Code)
    (size : Nat) : Nat → List Ir.Expr → List Ir.Expr → (Ir.Expr → LowerM Ir.Code) →
    LowerM Ir.Code
  | 0, _, _, use => use (lit 1)
  | n + 1, xs, ys, use =>
    one (xs.take size) (ys.take size) fun first =>
      equalEach one size n (xs.drop size) (ys.drop size) fun rest => use (both first rest)

mutual
/-- Whether two values of a type, given by their leaves, are equal.  Arrays
are equal when their counts are and each value is; no turn when the counts
differ. -/
def equal : (τ : Ty) → List Ir.Expr → List Ir.Expr → (Ir.Expr → LowerM Ir.Code) →
    LowerM Ir.Code
  | .tuple τs _, xs, ys, use => equalAll τs xs ys use
  | .vector a n _, xs, ys, use => equalEach (equal a) a.size n xs ys use
  | .bytes, xs, ys, use | .string, xs, ys, use => do
    sameBuffer 1 wordsOf equalWord (← oneWord "a byte string" xs) (← oneWord "a byte string" ys) use
  | .array a, xs, ys, use => do
    sameBuffer a.size id (equal a) (← oneWord "an array" xs) (← oneWord "an array" ys) use
  | .wide _, xs, ys, use =>
    use ((List.zipWith (.bin .eq) xs ys).foldl both (lit 1))
  -- Equal tags, and equal alternatives: the others are zeros on both sides.
  | .sum τs _ _, xs, ys, use => do
    let same := Ir.Expr.bin .eq (← oneWord "a tag" (xs.take 1)) (← oneWord "a tag" (ys.take 1))
    equalAll τs (xs.drop 1) (ys.drop 1) fun rest => use (both same rest)
  | _, xs, ys, use => equalWord xs ys use
/-- Whether the members of two tuples, given by their leaves, are equal. -/
def equalAll : List Ty → List Ir.Expr → List Ir.Expr → (Ir.Expr → LowerM Ir.Code) →
    LowerM Ir.Code
  | [], _, _, use => use (lit 1)
  | τ :: τs, xs, ys, use =>
    equal τ (xs.take τ.size) (ys.take τ.size) fun first =>
      equalAll τs (xs.drop τ.size) (ys.drop τ.size) fun rest => use (both first rest)
end

/-- The code that computes an expression and uses its leaves.  `tail` says
that the use ends the method at once. -/
def expr : Expr Words τ → Use → (tail : Bool := false) → LowerM Ir.Code
  | .var v, use, _ => use v
  | .const (τ := τ) v, use, _ => constant τ v use
  | .env v, use, _ => use [envExpr v]
  | .envHash op x, use, _ =>
    expr x fun ws => do use [.input (hashInput op) (← oneWord "a hash index" ws)]
  | .un o x, use, _ => expr x fun ws => unOp o ws use
  | .bin (a := a) o x y, use, _ =>
    expr x fun xs => expr y fun ys =>
      match o with
      | .eq => equal a xs ys fun same => use [same]
      | .item (a := e) => do
        item e.size (← oneWord "an array" xs) (← oneWord "an index" ys) use
      | .snoc (a := e) => do snoc e.size (← oneWord "an array" xs) ys use
      | .index (a := e) (n := n) => do index e.size n xs (← oneWord "an index" ys) use
      | .wide op => Wide.lower op xs ys use
      | o => do
        binOp o (← oneWord "an operation" xs) (← oneWord "an operation" ys) fun r => use [r]
  | .cons x y, use, _ => expr x fun xs => expr y fun ys => use (xs ++ ys)
  | .get m x, use, _ => expr x fun ws => use (memberLeaves m ws)
  | .set m x y, use, _ => expr x fun ws => expr y fun ys => use (replaceMember m ws ys)
  | .update (a := a) (n := n) v i x, use, _ =>
    expr v fun ws => expr i fun is => expr x fun xs => do
      update a.size n ws (← oneWord "an index" is) xs use
  | .and x y, use, tail =>
    -- Both operands may be computed when the second cannot fail.
    if y.total then
      expr x fun xs => expr y fun ys => do
        use [.bin .and (← oneWord "a conjunction" xs) (← oneWord "a conjunction" ys)]
    else
      expr x fun xs => do
        let first ← oneWord "a conjunction" xs
        merge 1 use tail fun use tail =>
          return .branch first (← expr y use tail) (← use [lit 0])
  | .or x y, use, tail =>
    if y.total then
      expr x fun xs => expr y fun ys => do
        use [.bin .or (← oneWord "a disjunction" xs) (← oneWord "a disjunction" ys)]
    else
      expr x fun xs => do
        let first ← oneWord "a disjunction" xs
        merge 1 use tail fun use tail =>
          return .branch first (← use [lit 1]) (← expr y use tail)
  | .ite (τ := τ) c t e, use, tail =>
    expr c fun cs => do
      let condition ← oneWord "a condition" cs
      merge τ.size use tail fun use tail =>
        return .branch condition (← expr t use tail) (← expr e use tail)

/-- The code that computes arguments in order and uses the leaves of each. -/
def args : {τs : List Ty} → Args Words τs → (List (List Ir.Expr) → LowerM Ir.Code) →
    LowerM Ir.Code
  | [], _, use => use []
  | _ :: _, (x, xs), use => expr x fun ws => args xs fun rest => use (ws :: rest)

/-- A step from a slot toward a place's: hash a key, move a number of
slots, or go to an element of a list whose elements take `span` slots. -/
inductive Toward (E : Ty → Type) where
  | key (κ : Ty) (key : E κ)
  | skip (slots : Nat)
  | item (index : E .u256) (span : Nat)

/-- The steps of a way into storage, from the root on. -/
def _root_.Omegyu.Path.toward {top : Shape} :
    {shape : Shape} → Path Words top shape → List (Toward (Expr Words))
  | _, .here => []
  | _, .key (κ := κ) p key => p.toward ++ [.key κ key]
  | _, .fst p => p.toward
  | _, .snd (a := a) p => p.toward ++ [.skip a.span]
  | _, .count p => p.toward
  | _, .item (e := e) p i => p.toward ++ [.item i e.span]
  | _, .tag p => p.toward
  | _, .alt (alts := alts) p m => p.toward ++ [.skip (1 + Shape.spans (alts.take m.index))]

/-- The code that computes the keys and indices of a place in order and
uses the steps with their leaves. -/
def keys : List (Toward (Expr Words)) → (List (Toward Words) → LowerM Ir.Code) →
    LowerM Ir.Code
  | [], use => use []
  | .key κ key :: rest, use => expr key fun ws => keys rest fun others => use (.key κ ws :: others)
  | .skip n :: rest, use => keys rest fun others => use (.skip n :: others)
  | .item i span :: rest, use =>
    expr i fun ws => keys rest fun others => use (.item ws span :: others)

/-- The slot steps lead to from a slot. -/
def slotOf (slot : Ir.Expr) : List (Toward Words) → (Ir.Expr → LowerM Ir.Code) →
    LowerM Ir.Code
  | [], use => use slot
  | .key κ ws :: rest, use => hashed slot κ ws fun slot => slotOf slot rest use
  | .skip n :: rest, use => slotOf (plus slot n) rest use
  | .item ws span :: rest, use => do
    let i ← oneWord "an index" ws
    -- Reduce the stride to an EVM word before strength reduction.
    elements slot fun first => slotOf (sum first (times i (span % 2 ^ 256))) rest use

/-- The slot of a root. -/
def rootSlot (region : Region) (root : String) : LowerM Ir.Expr := do
  match (← get).slots.lookup (region, root) with
  | none => throw s!"the storage root {root} is not declared by the contract"
  | some index => return lit index

/-- Encode a tuple, optionally preceded by a four-byte selector. Calls
and custom errors start 28 bytes into the selector word. Logs and returns
start at the first byte. Only dynamic encodings need space above the heap. -/
def encoded (sel : Option U256) (τs : List Ty) (ws : List Ir.Expr)
    (use : Ir.Expr → Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code := do
  let tag := sel.toList.map Ir.Expr.lit
  let n := sel.toList.length
  if Values.dynamic τs then
    allocate (lit 0) fun buffer =>
      Codec.checkOutput (Values.encodable τs n) buffer n (Codec.measureMembers .abi τs ws) do
        let written ← Codec.encode τs ws (plus buffer (32 * n)) fun size =>
          use (plus buffer (28 * n)) (plus size (4 * n))
        return storeAt buffer tag written
  else
    Codec.addressable τs 0
    reserve (32 * (n + ws.length))
    return storeWords 0 (tag ++ ws) (← use (lit (28 * n)) (lit (4 * n + 32 * ws.length)))

/-- Hash a compound topic in place. Static values already consist of
the words required by Solidity. Dynamic values omit lengths and offsets. -/
def hashTopic (τ : Ty) (ws : List Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code :=
  if τ.dynamic then hashSerial none τ ws use
  else encoded none [τ] ws fun offset size => do
    let v ← freshVar
    return .keccak v offset size (← use (.var v))

/-- Lower one indexed argument to a topic. -/
def topic (τ : Ty) (ws : List Ir.Expr) (use : Ir.Expr → LowerM Ir.Code) : LowerM Ir.Code :=
  let word : LowerM Ir.Code := do use (← oneWord "an indexed event parameter" ws)
  match τ with
  | .bytes | .string => hashText "an indexed event parameter" ws use
  | .wide _ | .tuple .. | .vector .. | .array _ => hashTopic τ ws use
  | .sum τs .. => if Values.size τs = 0 then word else hashTopic τ ws use
  | _ => word

/-- Keep the order of both indexed and unindexed arguments. -/
def topics : List (Bool × Ty × List Ir.Expr) →
    (List Ir.Expr → List (Ty × List Ir.Expr) → LowerM Ir.Code) → LowerM Ir.Code
  | [], use => use [] []
  | (false, τ, ws) :: rest, use => topics rest fun ts data => use ts ((τ, ws) :: data)
  | (true, τ, ws) :: rest, use =>
    topic τ ws fun w => topics rest fun ts data => use (w :: ts) data

/-- ABI inputs that must be copied to memory before decoding. -/
inductive CopySource where
  | constructorArgs
  | returnData

def CopySource.measure : CopySource → Ir.Var → Ir.Code → Ir.Code
  | .constructorArgs, size => .let_ size (.bin .sub (.env .codesize) (.env .codeEnd))
  | .returnData, size => .returndatasize size

def CopySource.copy : CopySource → Ir.Expr → Ir.Expr → Ir.Code → Ir.Code
  | .constructorArgs, dst, size => .codecopy dst (.env .codeEnd) size
  | .returnData, dst, size => .returndatacopy dst (lit 0) size

/-- Only the allocation rounds up. Neither the copy nor the decoder
can read the padding as part of the input. -/
def copiedValues (source : CopySource) (τs : List Ty)
    (use : List (List Ir.Expr) → LowerM Ir.Code) : LowerM Ir.Code := do
  let size ← freshVar
  let copied ← allocate (Codec.ceil32 (.var size)) fun data => do
    let body ← named (.bin .add data (.var size)) fun stop =>
      Codec.decode (Codec.memory data stop) τs data use
    return source.copy data (.var size) body
  return source.measure size copied

/-- Read the successful reply to an external call. For a static result
the call has copied at most the required prefix to scratch. Check that
the prefix is complete before the ABI decoder reads it. -/
def reply (τ : Ty) (use : Use) : LowerM Ir.Code := do
  if τ.dynamic then
    copiedValues .returnData [τ] fun each => use each.flatten
  else
    let returned ← freshVar
    let bytes := 32 * τ.size
    reserve bytes
    let read ← Codec.components (Codec.memory (lit 0) (lit bytes)) (lit 0) [τ] 0
      (lit bytes) fun each => use each.flatten
    return if τ.size = 0 then read else
      .returndatasize returned (.branch (.bin .lt (.var returned) (lit bytes)) revertEmpty read)

/-- Bytes copied directly by CALL. Dynamic replies are copied after the call. -/
def replyBytes (τ : Ty) : Nat := if τ.dynamic then 0 else 32 * τ.size

/-- Encode the request, call the named account and decode its answer. -/
def invoke (gas : CallGas) (sig : Sig) (to sent : Ir.Expr) (each : List (List Ir.Expr)) (use : Use) :
    LowerM Ir.Code :=
  encoded (some (selector sig.name sig.params)) sig.params each.flatten fun offset size => do
    let ok ← freshVar
    let words := sig.result.size
    let answered ← reply sig.result use
    let called : Ir.Code :=
      .call ok ⟨.ofView sig.view, gas⟩ to sent offset size (lit 0) (lit (replyBytes sig.result))
        (.branch (.var ok) answered .bubble)
    -- With no result words there is no minimum byte count that
    -- distinguishes a reply from a call to an empty account.
    if words = 0 then
      let code ← freshVar
      return .extcodesize code to (.branch (.var code) called revertEmpty)
    else return called

/-- Materialize the last child buffer before another call can replace it.
Clear the final partial word even when the allocator returns dirty memory. -/
def returnBytes (flag : Ir.Expr) (use : Use) : LowerM Ir.Code := do
  let size ← freshVar
  let count := Ir.Expr.var size
  let copy ← allocate (Codec.span count) fun p => do
    let start := plus p 32
    return .mstore p count (.mstore (.bin .add start count) (lit 0)
      (.returndatacopy start (lit 0) count (← use [flag, p])))
  return .returndatasize size copy

/-- Selector-free STATICCALL. Retain revert data on failure. -/
def readCall (gas : CallGas) (to : Ir.Expr) (inputs : List Ir.Expr) (use : Use) : LowerM Ir.Code := do
  let p ← oneWord "a byte array" inputs
  let n ← freshVar
  let ok ← freshVar
  return .mload n p (.call ok ⟨.static, gas⟩ to (lit 0) (plus p 32) (.var n) (lit 0) (lit 0)
    (← returnBytes (.var ok) use))

/-- A low-level call reads the bytes after the array length and exposes
only the success word to its continuation. -/
def flagCall (gas : CallGas) (kind : Ir.CallKind) (to sent : Ir.Expr) (inputs : List Ir.Expr) (use : Use) :
    LowerM Ir.Code := do
  let p ← oneWord "a byte array" inputs
  let n ← freshVar
  let ok ← freshVar
  return .mload n p (.call ok ⟨kind, gas⟩ to sent (plus p 32) (.var n) (lit 0) (lit 0)
    (← use [.var ok]))

/-- Guard the init length before the opcode, which would exceptionally
halt the current frame on an oversized input. -/
def createContract (inputs amounts : List Ir.Expr) (salt : Option Ir.Expr) (use : Use) :
    LowerM Ir.Code := do
  let p ← oneWord "init code" inputs
  let value ← oneWord "an endowment" amounts
  let n ← freshVar
  let address ← freshVar
  return .mload n p (.branch (.bin .gt (.var n) (lit 49152)) revertEmpty
    (.create address value (plus p 32) (.var n) salt (← use [.var address])))

/-- The continuation either receives the success flag or runs only on success. -/
def statusWords (ok : Ir.Var) : CallStatus → List Ir.Expr
  | .bubble => []
  | .flag => [.var ok]

def checkStatus (ok : Ir.Var) (rest : Ir.Code) : CallStatus → Ir.Code
  | .bubble => .branch (.var ok) rest .bubble
  | .flag => rest

/-- The code of a statement, given what uses its value.  `tail` says that
the use ends the method at once. -/
def stmt {ι : Operand} : Stmt Words ι τ → Use → (tail : Bool) → LowerM Ir.Code
  | .ret e, use, tail => expr e use tail
  | .bind s k, use, tail =>
    stmt s (fun ws => namedAll ws fun ws => stmt (k ws) use tail) false
  | .ite (τ := τ) c t e, use, tail =>
    expr c fun cs => do
      let condition ← oneWord "a condition" cs
      merge τ.size use tail fun use tail =>
        return .branch condition (← stmt t use tail) (← stmt e use tail)
  | .immutable, use, _ => withStorageTags ι.ty do
      let size := 32 * ι.ty.size
      reserve size
      let body ← loadAt (lit 0) ι.ty.size use
      return .codecopy (lit 0) (.env .codeEnd) (lit size) body
  | .load (τ := τ) r, use, _ => withStorageTags τ do
    let root ← rootSlot r.region r.name
    keys r.path.toward fun ks => slotOf root ks fun slot => do
      let read (slot : Ir.Expr) := loadValue r.region slot τ 0 use
      if τ.size > 1 then named slot read else read slot
  | .store (τ := τ) r v, use, _ => withStorageTags τ do
    let root ← rootSlot r.region r.name
    keys r.path.toward fun ks => expr v fun ws => slotOf root ks fun slot => do
      let write (slot : Ir.Expr) :=
        storeValue r.region slot τ 0 ws (use [])
      if τ.size > 1 then named slot write else write slot
  | .revert e xs, _, _ =>
    args xs fun each =>
      encoded (some (selector e.name e.params)) e.params each.flatten fun offset size =>
        pure (.revert offset size)
  | .panic code, _, _ => pure (.panic code)
  | .emit e xs, use, _ =>
    args xs fun each => do
      let flagged := (e.params.zip each).zipIdx.map fun ((τ, ws), i) =>
        (e.indexed.getD i false, τ, ws)
      topics flagged fun indexed data => do
        if indexed.length > 3 then
          throw s!"the event {e.name} has more than three indexed parameters"
        encoded none (data.map (·.1)) (data.map (·.2)).flatten fun offset size =>
          return .log (.lit (signatureHash e.name e.params) :: indexed) offset size (← use [])
  | .loop (σ := σ) n init body, use, _ =>
    expr n fun ns => expr init fun start => do
      let count ← oneWord "a count" ns
      let index ← freshVar
      let state ← freshVars σ.size
      let turn ← stmt (body [.var index] (state.map .var)) (fun ws => pure (.continue_ ws)) true
      return .loop count index state start turn (← use (state.map .var))
  | .call target sig ether xs gas, use, _ =>
    expr target fun ts =>
      (match ether with
        | .none => fun (k : Ir.Expr → LowerM Ir.Code) => k (lit 0)
        | .some amount _ => fun k => expr amount fun ws => do k (← oneWord "an amount" ws))
      fun sent => args xs fun each => do
        let to ← oneWord "a target" ts
        named to fun to => invoke gas sig to sent each use
  | .staticCall xs gas, use, _ =>
    args xs fun each => do
      let [ts, inputs] := each | throw "expected target and calldata"
      readCall gas (← oneWord "a target" ts) inputs use
  | .rawCall xs gas, use, _ =>
    args xs fun each => do
      let [ts, amounts, inputs] := each | throw "expected target, amount and calldata"
      let to ← oneWord "a target" ts
      let sent ← oneWord "an amount" amounts
      flagCall gas .ordinary to sent inputs use
  | .delegateCall xs gas, use, _ =>
    args xs fun each => do
      let [ts, inputs] := each | throw "expected target and calldata"
      let to ← oneWord "a target" ts
      flagCall gas .delegate to (lit 0) inputs use
  | .create xs, use, _ =>
    args xs fun each => do
      let [inputs, amounts] := each | throw "expected init code and endowment"
      createContract inputs amounts none use
  | .create2 xs, use, _ =>
    args xs fun each => do
      let [inputs, salts, amounts] := each | throw "expected init code, salt and endowment"
      let salt ← oneWord "a salt" salts
      createContract inputs amounts (some salt) use
  | .transfer target amount gas status, use, _ =>
    expr target fun ts => expr amount fun ws => do
      let ok ← freshVar
      return .call ok ⟨.ordinary, gas⟩ (← oneWord "a target" ts) (← oneWord "an amount" ws)
        (lit 0) (lit 0) (lit 0) (lit 0) (checkStatus ok (← use (statusWords ok status)) status)
  | .calldata, use, _ =>
    let count := Ir.Expr.env .calldatasize
    allocate (Codec.span count) fun p => do
      let start := plus p 32
      return .mstore p count (.mstore (.bin .add start count) (lit 0)
        (.calldatacopy start (lit 0) count (← use [p])))
  | .hasCode account, use, _ =>
    expr account fun ws => do
      let v ← freshVar
      return .extcodesize v (← oneWord "an account" ws) (← use [.bin .gt (.var v) (lit 0)])
  | .balance account, use, _ =>
    expr account fun ws => do
      let v ← freshVar
      return .balance v (← oneWord "an account" ws) (← use [.var v])

end Omegyu.Compile
