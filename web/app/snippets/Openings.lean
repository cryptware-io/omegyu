import Examples.Assets.Airdrop

open Omegyu Omegyu.Std.Merkle Examples.Airdrop

def leaves : Array U256 := #[11, 22, 33, 44]

def checkOpenings : Option Bool := do
  let drop <- distribution? #[(0, 0xa11ce, 100), (1, 0xb0b, 50)]
  let leaf := entitlement 0 0xa11ce 100
  let proof <- drop.prove? leaf
  guard (Binary.verify leaf drop.root proof)

  let tree <- Perfect.ofArray? 2 leaves
  let atTwo := tree.prove 2
  guard (Perfect.verify 2 2 atTwo.leaf tree.root atTwo.siblings)

  let slots <- Sparse.ofList? [(7, 42)]
  let occupied <- slots.prove? 7
  guard (Sparse.verifyProof slots.root 7 (some 42) occupied)
  let cleared <- slots.set? 7 none
  let vacant <- cleared.prove? 7
  guard (Sparse.verifyProof cleared.root 7 none vacant)

  let history <- MountainRange.ofList? [11, 22, 33, 44]
  let next <- history.append? 55
  let entry <- next.prove? 3
  return entry.verify next.size 3 (<- next.root?)

#guard checkOpenings == some true
