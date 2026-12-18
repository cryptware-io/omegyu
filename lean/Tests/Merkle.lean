import Omegyu.Std.Crypto.Merkle.Law
import Tests.Gas.Calls

/-! # Ordered, sorted, sparse and mountain-range proofs in compiled code -/

namespace Tests.Merkle

open Omegyu Omegyu.Dsl Omegyu.Std.Merkle Omegyu.Evm.Gas
open Tests.Gas.Transaction

structure IProofs where
  sortedProof (root leaf : Bytes32) (proof : Array Bytes32) : View Bool
  orderedProof (root : Bytes32) (index : U256) (leaf : Bytes32) (proof : Array Bytes32) : View Bool
  member (root : Bytes32) (key : U256) (value : Bytes32) (mask : U256)
    (proof : Array Bytes32) : View Bool
  absent (root : Bytes32) (key mask : U256) (proof : Array Bytes32) : View Bool
  full (root : Bytes32) (key : U256) (value : Bytes32) (mask : U256)
    (proof : Array Bytes32) : View Bool
  mountain (root : Bytes32) (count index : U256) (leaf : Bytes32)
    (proof : Array Bytes32) (right : Bytes32) (left : Array Bytes32) : View Bool
  deriving Interface

def impl : IProofs.Impl where
  sortedProof := binary keccak
  orderedProof := perfect 2 keccak
  member := Sparse.member 4 keccak
  absent := Sparse.absent 4 keccak
  full := Sparse.member 256 keccak
  mountain := MountainRange.verify keccak

def contract := impl.module.deployed "Proofs"

open IProofs

private def checks (world : Evm.World) (to : Address) : Except String Unit := do
  let ask := Gas.invoke world to
  let root := node (node 1 2) (node 3 4)
  let some balanced := Perfect.ofArray? 2 #[1, 2, 3, 4] | throw "perfect"
  expect "perfect root" balanced.root root
  for i in [:4] do
    let index := BitVec.ofNat 256 i
    let some p := balanced.prove? index | throw "valid leaf rejected"
    expect "leaf order" p.leaf (index + 1)
    let _ ← ask orderedProof.sig (root, index, p.leaf, p.siblings, ()) (some [1])
    let _ ← ask orderedProof.sig (root, index ^^^ 1, p.leaf, p.siblings, ()) (some [0])
  unless (balanced.prove? 4).isNone && (balanced.replace? 4 9).isNone do
    throw "out-of-range leaf wrapped to index zero"
  let _ ← ask orderedProof.sig (root, 4, 1, [2, node 3 4], ()) none
  let _ ← ask orderedProof.sig (root, 0, 1, [2], ()) none
  let some sortedTree := Binary.ofArray? #[3, 2, 1] | throw "sorted"
  for leaf in [1, 2, 3] do
    let some p := sortedTree.prove? leaf | throw "missing leaf"
    let _ ← ask sortedProof.sig (sortedTree.root, leaf, p, ()) (some [1])
    let _ ← ask sortedProof.sig (sortedTree.root, leaf + 1, p, ()) (some [0])
  let some tree := Sparse.ofList? [(3, 6), (9, 7), (8, 2)] 4 | throw "sparse"
  let some p := tree.prove? 9 | throw "membership"
  expect "low and high neighbors" p.mask 9
  let _ ← ask member.sig (tree.root, 9, 7, p.mask, p.siblings, ()) (some [1])
  let _ ← ask member.sig (tree.root, 9, 8, p.mask, p.siblings, ()) (some [0])
  let _ ← ask member.sig (tree.root, 9, 7, 9, [], ()) none
  let _ ← ask member.sig (tree.root, 9, 7, 9, p.siblings ++ [0], ()) none
  let _ ← ask member.sig (tree.root, 9, 7, 25, p.siblings, ()) none
  let _ ← ask absent.sig (tree.root, 9, p.mask, p.siblings, ()) (some [0])
  let some changed := tree.set? 9 none | throw "deletion"
  let _ ← ask absent.sig (changed.root, 9, p.mask, p.siblings, ()) (some [1])
  let _ ← ask absent.sig (changed.root, 9, 1, [0], ()) none
  let _ ← ask absent.sig (changed.root, 25, 0, [], ()) none
  let high : U256 := 1 <<< 255
  let some deep := Sparse.ofList? [(0, 42), (high, 9)] | throw "full depth"
  let some highPath := deep.prove? high | throw "high path"
  expect "top bit" highPath.mask high
  expect "one witness" highPath.siblings.length 1
  let _ ← ask full.sig (deep.root, high, 9, highPath.mask, highPath.siblings, ()) (some [1])
  let some forest := MountainRange.ofList? (List.range 13 |>.map (BitVec.ofNat 256)) | throw "MMR"
  let some commitment := forest.root? | throw "empty range"
  for i in [:13] do
    let index := BitVec.ofNat 256 i
    let some proof := forest.prove? index | throw "missing peak"
    expect "peak leaf" proof.leaf index
    expect "bag" (proof.verify forest.size index commitment) true
    let args := (commitment, 13, index, proof.leaf, proof.siblings,
      proof.right.getD 0, proof.left, ())
    let _ ← ask mountain.sig args (some [1])
  let _ ← ask mountain.sig (commitment, 13, 13, 13, [], 0, [], ()) none
  let _ ← ask mountain.sig (commitment, 13, 12, 12, [], 0, [1], ()) none
  let _ ← ask mountain.sig (commitment, 13, 12, 12, [], 7, [1, 2], ()) none
  let _ ← ask mountain.sig (commitment, 13, 0, 0, [], 0, [], ()) none
  let some single := MountainRange.ofList? [7] | throw "singleton"
  let _ ← ask mountain.sig (single.root?.getD 0, 1, 0, 7, [], 0, [], ()) (some [1])
  pure ()

private def prefixes : Except String Unit := do
  let none := Binary.ofArray? #[] | throw "empty tree"
  let none := Perfect.ofArray? 2 #[1, 2, 3] | throw "imperfect input"
  let none := (Sparse.empty 2).set? 4 (some 1) | throw "out of range"
  let mut mmr := MountainRange.empty node
  let mut items := #[]
  for n in [:24] do
    let x := BitVec.ofNat 256 ((7*n + 1) % 13)
    items := items.push x
    let some b := Binary.ofArray? items | throw "binary construction"
    let some t := mmr.append? x | throw "append"
    mmr := t
    let some root := t.root? | throw "empty"
    expect "length" t.size items.size
    let none := t.prove? (BitVec.ofNat 256 items.size) | throw "past the end"
    for y in items, i in [:items.size] do
      let some proof := b.prove? y | throw "missing binary leaf"
      expect "sorted opening" (Binary.verify y b.root proof) true
      let idx := BitVec.ofNat 256 i
      let some p := t.prove? idx | throw "missing range leaf"
      expect "append order" p.leaf y
      expect "MMR path" (p.verify t.size idx root) true

def scenario : Test := {
  name := "Merkle: generated paths, sparse updates and all 13 MMR positions",
  check := do
    prefixes
    let p ← Compile.compile contract
    let d ← Gas.Transaction.run initial { tx none p.creation with gas := 8000000 }
    expect "deployed" d.success true
    checks d.settled d.target }

end Tests.Merkle
