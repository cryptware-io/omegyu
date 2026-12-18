import Omegyu.Std.ERC.Token
import Omegyu.Std.ERC.Vault
import Tests.RelativeLayout
import Omegyu.Compile.Abi

/-!
# Solidity layout consumers

Read the serialized artifact by following its type ids. Declaration ids
are local to the compiler, so the checks use no hard-coded ids.
-/

namespace Tests.StorageLayout

open Omegyu Omegyu.Dsl
open Lean (Json)

private def rows (layout : Json) (key := "storage") : Except String (Array Json) := do
  (← layout.getObjVal? key).getArr?

private def field (layout : Json) (index : Nat) (name slot : String)
    (offset := 0) (key := "storage") : Except String String := do
  let some row := (← rows layout key)[index]? | throw s!"missing {name}"
  let _ ← (← row.getObjVal? "astId").getNat?
  let _ ← (← row.getObjVal? "contract").getStr?
  expect "label" (← (← row.getObjVal? "label").getStr?) name
  expect name (← (← row.getObjVal? "slot").getStr?) slot
  expect name (← (← row.getObjVal? "offset").getNat?) offset
  (← row.getObjVal? "type").getStr?

private def typeOf (layout : Json) (id encoding bytes : String) : Except String Json := do
  let spec ← (← layout.getObjVal? "types").getObjVal? id
  expect id (← (← spec.getObjVal? "encoding").getStr?) encoding
  expect id (← (← spec.getObjVal? "numberOfBytes").getStr?) bytes
  return spec

def regions : Test :=
  { name := "Solidity layout: token mapping and the vault's transient lock"
    check := do
      let token ← Json.parse (← Compile.artifact Omegyu.Std.Token.contract).compress
      let p ← token.getObjVal? "storageLayout"
      let base := Layout.namespaceSlot "Omegyu.Std.ERC20.State"
      expect "supply" (← field p 0 "totalSupply" (toString base)) "t_uint256"
      let m ← typeOf p (← field p 1 "balances" (toString (base + 1))) "mapping" "32"
      let k ← (← m.getObjVal? "key").getStr?
      let v ← (← m.getObjVal? "value").getStr?
      expect "key" k "t_address"
      expect "value" v "t_uint256"
      let _ ← typeOf p k "inplace" "20"
      let _ ← typeOf p v "inplace" "32"
      let t ← token.getObjVal? "transientStorageLayout"
      expect "empty storage" (← rows t).size 0
      expect "empty types" (← t.getObjVal? "types").compress "null"
      let vault ← Json.parse (← Compile.artifact Omegyu.Std.Vault.contract).compress
      let layout ← vault.getObjVal? "storageLayout"
      let base := Layout.namespaceSlot "Omegyu.Std.Vault.State"
      expect "vault fields" (← rows layout).size 2
      let shares ← typeOf layout (← field layout 0 "token" (toString base)) "inplace" "96"
      expect "share fields" (← rows shares "members").size 3
      expect "assets" (← field layout 1 "totalAssets" (toString (base + 3))) "t_uint256"
      let lock ← vault.getObjVal? "transientStorageLayout"
      let slot := Layout.namespaceSlot "Omegyu.Std.Lock.entered"
      expect "lock" (← field lock 0 "entered" (toString slot)) "t_bool"
      let _ ← typeOf lock "t_bool" "inplace" "1"
      pure () }

def relative : Test :=
  { name := "Solidity layout: nested struct slots, packed bytes and mapping values"
    check := do
      let (p, t) := Compile.StorageLayout.layouts RelativeLayout.contract
      for (layout, label) in [(p, "saved"), (t, "temporary")] do
        let parent ← typeOf layout (← field layout 1 label "0") "inplace" "1408"
        let childId ← field parent 2 "child" "40" 0 "members"
        let child ← typeOf layout childId "inplace" "128"
        let books ← typeOf layout (← field parent 1 "books" "1" 0 "members") "mapping" "32"
        expect "reused type" (← (← books.getObjVal? "value").getStr?) childId
        let packed ← typeOf layout (← field child 0 "first" "0" 0 "members") "inplace" "32"
        expect "relative" (← field child 2 "last" "3" 0 "members") "t_uint256"
        expect "counter" (← field packed 0 "count" "0" 0 "members") "t_uint64"
        expect "total" (← field packed 1 "total" "0" 16 "members") "t_uint128"
      let (life, batch) := Compile.StorageLayout.layouts Examples.ExplicitLayout.contract
      let slot := toString (Layout.namespaceSlot "example.totals")
      let _ ← field life 0 "lifetime" slot
      let _ ← field batch 0 "batch" "7"
      pure () }

structure Flags where
  small : AtBit 3 U8
  deriving Storable

structure Unused where
  flags : Flags
  words : Array U64
  text : String
  fixed : Bytes4
  byId : U256 → Bytes4
  series : Val (.vector .u256 3)
  matrix : Array (Array U64)
  deriving Storage

def declared : Test :=
  { name := "Solidity layout: reserved roots, packed array elements and bit-level packing"
    check := do
      let c := (Module.ofMethods []).deployed "Unused" (layout := .use Unused.layout)
      let (p, _) := Compile.StorageLayout.layouts c
      let slot := fun name =>
        toString (Layout.namespaceSlot ("Tests.StorageLayout.Unused." ++ name))
      expect "raw packed word" (← field p 0 "flags" (slot "flags")) "t_uint256"
      let words ← typeOf p (← field p 1 "words" (slot "words")) "dynamic_array" "32"
      let elem ← (← words.getObjVal? "base").getStr?
      expect "packed array base" elem "t_uint64"
      let _ ← typeOf p elem "inplace" "8"
      let _ ← typeOf p (← field p 2 "text" (slot "text")) "bytes" "32"
      expect "left aligned" (← field p 3 "fixed" (slot "fixed") 28) "t_bytes4"
      let byId ← typeOf p (← field p 4 "byId" (slot "byId")) "mapping" "32"
      let item ← typeOf p (← (← byId.getObjVal? "value").getStr?) "inplace" "32"
      expect "mapping alignment" (← field item 0 "value" "0" 28 "members") "t_bytes4"
      let series ← typeOf p (← field p 5 "series" (slot "series")) "inplace" "96"
      expect "array base" (← (← series.getObjVal? "base").getStr?) "t_uint256"
      let matrix ← typeOf p (← field p 6 "matrix" (slot "matrix")) "dynamic_array" "32"
      let row ← typeOf p (← (← matrix.getObjVal? "base").getStr?) "dynamic_array" "32"
      expect "packed nested base" (← (← row.getObjVal? "base").getStr?) "t_uint64" }

structure Counters where
  a : U128
  b : U128
  c : U64
  d : AtBit 384 U128
  deriving Storable

structure Typed where
  magic : Bytes4
  account : Address
  delta : I64
  deriving Storable

structure CountersAt where
  saved : AtSlot 9 Counters
  temporary : AtSlot 9 Counters .transient
  typed : AtSlot 11 Typed
  deriving Storage

def multi : Test :=
  { name := "Solidity layout: addresses of members in a second shared word"
    check := do
      let c := (Module.ofMethods []).deployed "Counters" (layout := .use CountersAt.layout)
      let (p, t) := Compile.StorageLayout.layouts c
      let typed ← typeOf p (← field p 1 "typed" "11") "inplace" "32"
      expect "fixed" (← field typed 0 "magic" "0" 0 "members") "t_bytes4"
      expect "address" (← field typed 1 "account" "0" 4 "members") "t_address"
      expect "signed" (← field typed 2 "delta" "0" 24 "members") "t_int64"
      for (layout, name) in [(p, "saved"), (t, "temporary")] do
        let recId ← field layout 0 name "9"
        let recTy ← typeOf layout recId "inplace" "64"
        expect "a" (← field recTy 0 "a" "0" 0 "members") "t_uint128"
        expect "b" (← field recTy 1 "b" "0" 16 "members") "t_uint128"
        expect "c" (← field recTy 2 "c" "1" 0 "members") "t_uint64"
        expect "d" (← field recTy 3 "d" "1" 16 "members") "t_uint128" }

def tests : List Test := [regions, relative, declared, multi]

end Tests.StorageLayout
