import Lean.Data.Json
import Std.Data.HashSet

/-!
# Pinned Ethereum execution-specs tests

The release index, including its fork field, determines membership.
Directory names indicate where a test originated and can name a different fork.
-/

namespace Tests.Execution

open Lean System

def root : FilePath := "testdata/ethereum"
def corpus := root / "Prague"

inductive Format where
  | state
  | transaction
  | wire
  | engine
  | shared
  | reorg
  deriving BEq, DecidableEq

instance : ToString Format where
  toString
    | .state => "state_test"
    | .transaction => "transaction_test"
    | .wire => "blockchain_test"
    | .engine => "blockchain_test_engine"
    | .shared => "blockchain_test_engine_x"
    | .reorg => "blockchain_test_engine_reorg"

def formats : List (Format × Nat) :=
  [(.state, 13919), (.transaction, 94), (.wire, 16540), (.engine, 16559),
   (.shared, 16559), (.reorg, 83)]

structure Case where
  id : String
  format : Format
  path : String
  hash : String
  allocation : Option String

def allocPath (key : String) : String :=
  s!"blockchain_tests_engine_x/pre_alloc/{key}.json"

private def entry (line : String) : Except String Case := do
  let j ← Json.parse line
  let get := j.getObjValAs? String
  let name ← get "format"
  let some (format, _) := formats.find? (fun f => toString f.1 == name)
    | throw s!"unexpected fixture format {name}"
  let allocation := (get "pre_hash").toOption
  unless allocation.isSome == (format == .shared) do throw "wrong allocation format"
  unless (← get "fork") == "Prague" do throw "unexpected fork"
  return ⟨← get "id", format, ← get "json_path", ← get "fixture_hash", allocation⟩

def readJson (file : FilePath) : IO Json := do
  let text ← IO.FS.readFile file
  IO.ofExcept <| (Json.parse text).mapError fun e => s!"{file}: {e}"

def cases : IO (Array Case) := do
  let mut result := #[]
  let mut ids : Std.HashSet String := {}
  for line in ← IO.FS.lines (corpus / "index.jsonl") do
    let item ← IO.ofExcept (entry line)
    if ids.contains item.id then throw (IO.userError s!"duplicate case {item.id}")
    ids := ids.insert item.id
    result := result.push item
  for (format, expected) in formats do
    unless (result.filter (·.format == format)).size == expected do
      throw (IO.userError s!"incomplete Prague {format} index")
  return result

def Case.fixture (c : Case) (doc : Json) : Except String Json := do
  let value ← doc.getObjVal? c.id
  let info ← value.getObjVal? "_info"
  unless (← info.getObjValAs? String "hash") == c.hash do throw "fixture hash mismatch"
  unless (value.getObjValAs? String "preHash").toOption == c.allocation do throw "preHash mismatch"
  return value

/-- The index is grouped by file. Hold just one decoded document at a time. -/
def visit (selected : Array Case) (action : Case → Json → IO Unit) : IO Unit := do
  let mut path := ""
  let mut doc := Json.null
  for c in selected do
    if path != c.path then
      path := c.path
      doc ← readJson (corpus / path)
    let value ← IO.ofExcept <| (c.fixture doc).mapError fun e => s!"{path}/{c.id}: {e}"
    action c value

def inventory : IO Unit := do
  let entries ← cases
  visit entries fun _ _ => pure ()
  let keys := (entries.filterMap (·.allocation)).foldl (fun s k => s.insert k) ({} : Std.HashSet String)
  unless keys.size == 428 do throw (IO.userError "incomplete allocation inventory")
  for key in keys do
    let alloc ← readJson (corpus / allocPath key)
    unless (← IO.ofExcept (alloc.getObjValAs? String "groupHash")) == key do
      throw (IO.userError s!"allocation mismatch {key}")
  IO.println s!"{entries.size} Prague cases, {keys.size} shared allocations"
  for (k, _) in formats do IO.println s!"  {k} {(entries.filter (·.format == k)).size}"

end Tests.Execution
