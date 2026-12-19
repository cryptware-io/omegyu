import Examples.Access.ManagedToken
import Omegyu.Std.ERC.Token
import Omegyu.Std.ERC.Vault
import Examples.Assets.TokenReader
import Examples.Assets.Wrapped
import Omegyu.Check
import Omegyu.Dsl.Notation
import Tests.Interop
import Tests.Unit
import Tests.Vault.Unlocked

/-!
# Shared code

Contracts whose methods repeat runs of statements, which the compiler makes
procedures (`Code.share`): the decoder of a string that three methods take,
a check that reverts with an error inside the procedure, an update made in a
method and in each turn of another's loop, and loads whose two values the
code after each place reads.  Each test checks that the compiled code
declares the procedure the case needs, and that compiled code and meaning
agree on calls that take every path, the reverting ones among them.  The
last checks that `Outline.valid` accepts what the search shares in these
contracts and the examples, so that checking costs no byte.
-/

namespace Tests.Outline

open Omegyu Omegyu.Dsl Omegyu.Check

variable {V : Ty → Type} {ι : Operand}

def word (n : Nat) : U256 := BitVec.ofNat 256 n

def deployer : Address := 0xa11ce

/-! ## What the compiler made -/

/-- The procedures a program declares at its top, with their bodies. -/
def procedures : Ir.Code → List (Ir.Proc × List Ir.Var × Ir.Code)
  | .proc p ps body scope => (p, ps, body) :: procedures scope
  | _ => []

/-- Each invocation in code, with whether it lies in a loop's body. -/
partial def invocations (inLoop : Bool) (c : Ir.Code) : List (Ir.Proc × Bool) :=
  let own := match c with
    | .invoke p .. => [(p, inLoop)]
    | _ => []
  let inside := match c with
    | .loop _ _ _ _ body after => invocations true body ++ invocations inLoop after
    | c => (Ir.Outline.children c).flatMap (invocations inLoop)
  own ++ inside

/-- The numbers of results the yields of code give. -/
partial def yields (c : Ir.Code) : List Nat :=
  match c with
  | .yield xs => [xs.length]
  | c => (Ir.Outline.children c).flatMap yields

/-- Whether some path of code reverts. -/
partial def rejects (c : Ir.Code) : Bool :=
  match c with
  | .revert .. | .panic _ | .limit .. | .bubble => true
  | c => (Ir.Outline.children c).any rejects

/-- The runtime code of a contract as the compiler optimises it. -/
def runtimeCode (c : Contract) : Except String Ir.Code :=
  (·.1) <$> Compile.lowered (Compile.slots c) (Compile.runtime c)

/-- The procedures of a contract's runtime code that are invoked in at
least two places and pass a test. -/
def shared (c : Contract) (test : Ir.Code → List (Ir.Proc × Bool) → Ir.Code → Bool) :
    Except String Nat := do
  let program ← runtimeCode c
  let calls := invocations false program
  let found := (procedures program).filter fun (p, _, body) =>
    (calls.filter (·.1 == p)).length ≥ 2 && test program (calls.filter (·.1 == p)) body
  return found.length

/-! ## A decoder that three methods share -/

structure Directory.State where
  names : String → U256
  deriving Storable

def Directory.state : StoreOf Directory.State := Store.root _

def register : Method .unit := .procedure "register" [.string, .u256] fun who n => do
  Directory.state.names[who] ≔ n

def lookup : Method .unit := .returning "lookup" [.string] .u256 fun who =>
  Directory.state.names[who].load

def forget : Method .unit := .procedure "forget" [.string] fun who => do
  Directory.state.names[who] ≔ 0

def directory : Contract :=
  (Module.ofMethods [register, lookup, forget]).deployed "Directory"

/-- Call data of a method with a string, then words. -/
def stringCall (name : String) (text : List UInt8) (more : List U256 := [])
    (types : List Ty := []) : ByteArray :=
  let τs := .string :: types
  let head := wordBytes [word (32 * τs.length)] ++ wordBytes more
  selectorBytes name τs ++ head ++ wordBytes [word text.length] ++
    ByteArray.mk (text ++ List.replicate ((32 - text.length % 32) % 32) 0).toArray

def decoder : Test :=
  { name := "outline: a string's decoder shared by three methods, compiled against meaning"
    check := do
      let n ← shared directory fun _ _ body => (Ir.Outline.children body).length > 0
      unless n ≥ 1 do throw "no procedure is invoked in two places"
      let mut d ← deploy directory deployer 0xd1 (wordBytes [])
      for length in [0, 5, 32, 40] do
        let who := (List.range length).map (UInt8.ofNat <| 97 + ·)
        let (d', _) ← call d deployer
          (stringCall "register" who [word (length + 7)] [.u256])
        let (d', r) ← call d' deployer (stringCall "lookup" who)
        expect s!"the number under {length} bytes" r (.returned (wordBytes [word (length + 7)]))
        let (d', _) ← call d' deployer (stringCall "forget" who)
        let (d', r) ← call d' deployer (stringCall "lookup" who)
        expect s!"the number forgotten under {length} bytes" r (.returned (wordBytes [word 0]))
        d := d'
      -- An offset past the data: the decoder rejects it on both sides.
      let bad := selectorBytes "lookup" [.string] ++ wordBytes [word 0x400]
      let (_, r) ← call d deployer bad
      match r with
      | .reverted _ => pure ()
      | _ => throw "a string past the data was read" }

/-! ## A procedure that reverts -/

structure Ledger.State where
  funds : U256 → U256
  spent : U256
  deriving Storable

inductive Ledger.Error where
  | Short (account amount held : U256)
  deriving Errors

def Ledger.state : StoreOf Ledger.State := Store.root _

open Ledger (state) in
/-- Takes an amount from an account's funds, or reverts with the account,
the amount and what it holds. -/
def take (account amount : Expr V .u256) : Code V ι Unit := do
  let held ← state.funds[account].load
  require amount ≤ held else Ledger.Error.revert (.Short account amount held)
  state.funds[account] ≔ held - amount

def fund : Method .unit := .procedure "fund" [.u256, .u256] fun account amount => do
  Ledger.state.funds[account] += amount

def withdraw : Method .unit := .procedure "withdraw" [.u256, .u256] fun account amount => do
  take account amount

def burn : Method .unit := .procedure "burn" [.u256, .u256] fun account amount => do
  take account amount
  Ledger.state.spent += amount

def move : Method .unit := .procedure "move" [.u256, .u256, .u256] fun account amount to => do
  take account amount
  Ledger.state.funds[to] += amount

def balance : Method .unit := .view "balance" [.u256] .u256 fun account =>
  Ledger.state.funds[account].load

def ledger : Contract :=
  (Module.ofMethods [fund, withdraw, burn, move, balance]).deployed "Ledger"
    (declared := .of Empty Ledger.Error)

def call2 (name : String) (x y : Nat) : ByteArray := calldata name [.u256, .u256] [word x, word y]

def reverting : Test :=
  { name := "outline: a shared check that reverts with an error, compiled against meaning"
    check := do
      let n ← shared ledger fun _ _ body => rejects body
      unless n ≥ 1 do throw "no shared procedure reverts"
      let mut d ← deploy ledger deployer 0xd2 (wordBytes [])
      let (d', _) ← call d deployer (call2 "fund" 1 100)
      d := d'
      -- The third takes more than is left and reverts.
      for (name, amount) in [("withdraw", 30), ("burn", 50), ("withdraw", 21), ("burn", 10)] do
        let (d', _) ← call d deployer (call2 name 1 amount)
        d := d'
      let (d', _) ← call d deployer (calldata "move" [.u256, .u256, .u256] [word 1, word 5, word 2])
      let (_, r) ← call d' deployer (calldata "move" [.u256, .u256, .u256] [word 1, word 9, word 2])
      match r with
      | .reverted _ => pure ()
      | _ => throw "a move of more than the funds went through"
      let (_, r) ← call d' deployer (calldata "balance" [.u256] [word 2])
      expect "the funds moved" r (.returned (wordBytes [word 5])) }

/-! ## A procedure invoked in a loop -/

structure Tally.State where
  tally : U256 → U256
  last : U256 → U256
  count : U256
  total : U256
  squares : U256
  deriving Storable

inductive Tally.Event where
  | Added (key : Indexed U256) (amount count : U256)
  deriving Events

def Tally.state : StoreOf Tally.State := Store.root _

open Tally (state) in
/-- Adds to an entry of the tally, to the count, the total and the sum of
squares, and records the amount: a run long enough to pay for a call at
each turn of a loop. -/
def add (key amount : Expr V .u256) : Code V ι Unit := do
  state.tally[key] += amount
  state.last[key] ≔ amount
  state.count += 1
  state.total += amount
  state.squares += amount * amount
  let n ← state.count.load
  Tally.Event.emit (.Added key amount n)

def once : Method .unit := .procedure "once" [.u256, .u256] fun key amount => add key amount

def scaled : Method .unit := .procedure "scaled" [.u256, .u256, .u256] fun key amount factor => do
  add key (amount * factor)

def shifted : Method .unit := .procedure "shifted" [.u256, .u256] fun key amount => do
  add (key + 7) amount

def times : Method .unit := .procedure "times" [.u256, .u256, .u256] fun key amount n => do
  let _ ← forRange n (0 : Expr _ .u256) fun i acc => do
    add (key + i) amount
    return acc
  pure ()

def entry : Method .unit := .view "entry" [.u256] .u256 fun key => Tally.state.tally[key].load

def tallied : Contract :=
  (Module.ofMethods [once, scaled, shifted, times, entry]).deployed "Tally"
    (declared := .of Tally.Event Empty)

def looped : Test :=
  { name := "outline: a procedure invoked in each turn of a loop, compiled against meaning"
    check := do
      let n ← shared tallied fun _ calls _ => calls.any (·.2)
      unless n ≥ 1 do throw "no shared procedure is invoked in a loop"
      let mut d ← deploy tallied deployer 0xd3 (wordBytes [])
      let (d', _) ← call d deployer (call2 "once" 3 5)
      let (d', _) ← call d' deployer
        (calldata "scaled" [.u256, .u256, .u256] [word 3, word 2, word 3])
      let (d', _) ← call d' deployer (call2 "shifted" 1 4)
      let (d', _) ← call d' deployer
        (calldata "times" [.u256, .u256, .u256] [word 2, word 1, word 4])
      d := d'
      for (key, sum) in [(2, 1), (3, 12), (4, 1), (5, 1), (6, 0), (8, 4)] do
        let (_, r) ← call d deployer (calldata "entry" [.u256] [word key])
        expect s!"the entry {key}" r (.returned (wordBytes [word sum]))
      -- An amount that overflows an entry panics in the procedure.
      let (_, r) ← call d deployer
        (calldata "times" [.u256, .u256, .u256] [word 3, word (2 ^ 256 - 1), word 2])
      match r with
      | .reverted _ => pure ()
      | _ => throw "an overflow in the loop went through" }

/-! ## A procedure with several results -/

structure Shop.State where
  prices : U256 → U256
  stocks : U256 → U256
  deriving Storable

def Shop.state : StoreOf Shop.State := Store.root _

/-- The price and the stock of an item, which must be on sale. -/
def item (key : Expr V .u256) : Code V ι (Expr V .u256 × Expr V .u256) := do
  let price ← Shop.state.prices[key].load
  let stock ← Shop.state.stocks[key].load
  require 0 < price else panicWith 0x32
  return (price, stock)

def stockValue : Method .unit := .view "value" [.u256] .u256 fun key => do
  let (price, stock) ← item key
  return price * stock

def spare : Method .unit := .view "spare" [.u256, .u256] .u256 fun key want => do
  let (price, stock) ← item key
  return stock - want / price

def afford : Method .unit := .view "afford" [.u256, .u256] .bool fun key budget => do
  let (price, stock) ← item key
  return budget / price ≤ stock

def stock : Method .unit := .procedure "stock" [.u256, .u256, .u256] fun key price amount => do
  Shop.state.prices[key] ≔ price
  Shop.state.stocks[key] ≔ amount

def shop : Contract :=
  (Module.ofMethods [stockValue, spare, afford, stock]).deployed "Shop"

def results : Test :=
  { name := "outline: a procedure that yields two results, compiled against meaning"
    check := do
      let n ← shared shop fun _ _ body => (yields body).any (· ≥ 2)
      unless n ≥ 1 do throw "no shared procedure yields two results"
      let d ← deploy shop deployer 0xd4 (wordBytes [])
      let (d, _) ← call d deployer
        (calldata "stock" [.u256, .u256, .u256] [word 1, word 3, word 10])
      let (d, r) ← call d deployer (calldata "value" [.u256] [word 1])
      expect "the value" r (.returned (wordBytes [word 30]))
      let (d, r) ← call d deployer (call2 "spare" 1 9)
      expect "what is spare" r (.returned (wordBytes [word 7]))
      let (d, r) ← call d deployer (call2 "afford" 1 9)
      expect "a budget that buys" r (.returned (wordBytes [word 1]))
      let (d, r) ← call d deployer (call2 "spare" 1 90)
      match r with
      | .reverted _ => pure ()
      | _ => throw "more than the stock was spare"
      let (_, r) ← call d deployer (calldata "value" [.u256] [word 2])
      match r with
      | .reverted _ => pure ()
      | _ => throw "an item not on sale was valued" }

/-! ## What the checker accepts -/

/-- The runtime and creation code of a contract as the compiler gives it to
`Code.share`: lowered and improved. -/
def improved (c : Contract) : Except String (List Ir.Code) := do
  let out ← Compile.compile c
  [Compile.runtime c, Compile.creation c out.runtime.size].mapM fun piece => do
    let (program, _) ← piece.run { slots := Compile.slots c }
    return program.improve

/-- The contracts above, which share code, and the examples. -/
def sharing : List (String × Contract) :=
  [("Directory", directory), ("Ledger", ledger), ("Tally", tallied), ("Shop", shop)]

def examples : List (String × Contract) :=
  [ ("Token", Omegyu.Std.Token.contract), ("ManagedToken", Examples.ManagedToken.contract.toContract),
    ("Vault", Omegyu.Std.Vault.contract.toContract), ("VaultOpen", Tests.Vault.unlocked),
    ("TokenReader", Examples.TokenReader.contract.toContract),
    ("Wrapped", Examples.Wrapped.contract), ("Guestbook", Tests.Interop.guestbook) ]

def checked : Test :=
  { name := "outline: the checker accepts what the search shares in each contract and example"
    check := do
      let prices : Ir.Outline.Prices := { left := Compile.Emit.leftover }
      for (name, c) in sharing ++ examples do
        let pieces ← improved c
        for (piece, code) in ["runtime", "creation"].zip pieces do
          let candidate := Ir.Outline.search code prices
          unless Ir.Outline.valid code candidate do
            throw s!"the checker refuses the {piece} code {name} shares"
          if sharing.any (·.1 == name) && piece == "runtime" then
            match candidate with
            | .proc .. => pure ()
            | _ => throw s!"the runtime code of {name} shares nothing" }

def tests : List Test := [decoder, reverting, looped, results, checked]

end Tests.Outline
