import Tests.Recursive
import Omegyu.Logic.Wire
import Omegyu.Logic.Abi
import Omegyu.Std.Storage.Packing.Law

/-!
# The binary tree's value, calldata and packed nodes

The encoding bound on a message ensures that its byte offsets fit in
an EVM word. The storage codec checks child indices fit in 64 bits.

Tested mutations with passing controls:
* Reversing the emitted array breaks `roundtrip`. The general proof of
  child ordering lives in `Omegyu/Logic/Box/Layer.lean`.
* Prepending an extra word to the calldata breaks `calldata_tree`.
* Shifting leaves by two breaks `read_leaf`. Exchanging left and right
  in the branch formula breaks `read_branch`. Claiming overflow at
  63 bits breaks `refuses_large_child`.
-/

namespace Tests.Recursive

open Omegyu Omegyu.Std

/-- Both branches of the tree must fit. The wire type of each child is
U256, but its checked storage requirement is exactly 64 bits. -/
example : (Packing.Request.ofType (.sum [.u128, .tuple [.u64, .u64]])).Tight
    Tree.nodeFormat.stop := Tree.nodeFormat.tight

example : Tree.nodeFormat.request.Fits 127 256 :=
  (Tree.nodeFormat.tight _ _).mpr (by decide)

example : ¬ Tree.nodeFormat.request.Fits 128 256 := by
  rw [Tree.nodeFormat.tight]
  decide

example {α : Type} {t : Ty} [Value α t] :
    (Packing.Request.ofType (.sum [.unit, .tuple [t, .u64]])).Tight
      (Chain.nodeFormat (α := α)).stop :=
  (Chain.nodeFormat (α := α)).tight

theorem roundtrip (t : Tree) (bound : (t.emitNodes #[]).size < 2 ^ 256) :
    (ofVal (toVal t) : Tree) = t := by
  have node (x : Tree.Node) : (ofVal (toVal x) : Tree.Node) = x := by cases x <;> rfl
  change (Tree.decode? (((t.emitNodes #[]).toList.map toVal).map ofVal)).getD _ = t
  rw [List.map_map, show (ofVal ∘ toVal : Tree.Node → Tree.Node) = id from funext node,
    List.map_id, Tree.decode_emit t (Nat.le_of_lt bound)]
  rfl

theorem calldata_tree (name : String) (t : Tree)
    (bound : (t.emitNodes #[]).size < 2 ^ 256)
    (small : 32 * (Values.encode [Tree] (toVal t, ())).length < 2 ^ 256) :
    let ws := Values.encode [Tree] (toVal t, ())
    let data := input name (toVal t)
    (Values.decode [Tree] (bytesWords data 4 ws.length)).map
      (fun xs => (ofVal xs.1 : Tree)) = some t := by
  dsimp only [input, Check.calldata]
  rw [← size_selectorBytes name [Tree], bytesWords_append]
  have h := Values.decode_encode [Tree] (toVal t, ()) [] (by rfl) small
  rw [List.append_nil] at h
  rw [h, Option.map_some]
  exact congrArg some (roundtrip t bound)

/-- Independent slot equations. The discriminator is bit zero. -/
def leafWord (v : U128) : U256 := v.setWidth 256 <<< 1

def branchWord (l r : U64) : U256 :=
  1 ||| (l.setWidth 256 <<< 1) ||| (r.setWidth 256 <<< 65)

private theorem fits (x : U64) : (x.setWidth 256).toNat < 2 ^ 64 := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  exact x.isLt

private theorem leaf_fits (v : U128) : Tree.nodeFormat.Fits (toVal (Tree.Node.leaf v)) :=
  ⟨trivial, ⟨fits 0, fits 0, trivial⟩, trivial⟩

private theorem branch_fits (l r : U64) :
    Tree.nodeFormat.Fits (toVal (Tree.Node.branch (l.setWidth 256) (r.setWidth 256))) :=
  ⟨trivial, ⟨fits l, fits r, trivial⟩, trivial⟩

theorem leaf_bits (v : U128) :
    Tree.nodeFormat.encode (toVal (Tree.Node.leaf v)) = leafWord v := by
  change Packing.Range.put 128 1 v (Packing.Range.put 1 0 0 (fun _ => 0)) 0 = leafWord v
  simp [Packing.Range.put, Packing.Field.put, Packing.Range.field, Packing.Range.start,
    show (128 : Fin 257).val = 128 from rfl, leafWord]

theorem branch_bits (l r : U64) :
    Tree.nodeFormat.encode (toVal (Tree.Node.branch (l.setWidth 256) (r.setWidth 256))) =
      branchWord l r := by
  change Packing.Range.put 64 65 ((r.setWidth 256).setWidth 64)
    (Packing.Range.put 64 1 ((l.setWidth 256).setWidth 64) (Packing.Range.put 1 0 1 (fun _ => 0))) 0 =
      branchWord l r
  simp [Packing.Range.put, Packing.Field.put, Packing.Range.field, Packing.Range.start,
    Packing.Field.mask, show (64 : Fin 257).val = 64 from rfl, branchWord]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, hi,
    decide_true, Bool.true_and]
  cases i with
  | zero => rfl
  | succ i =>
    have off : (1#256).getLsbD (i + 1) = false := by simp
    by_cases under : i + 1 < 65
    · simp [under, off]
    · simp [off, BitVec.getLsbD_of_ge l i (by omega)]

theorem read_leaf (v : U128) :
    Tree.nodeFormat.decode (leafWord v) = toVal (Tree.Node.leaf v) := by
  rw [← leaf_bits]
  exact Tree.nodeFormat.decode_encode (leaf_fits v)

theorem read_branch (l r : U64) :
    Tree.nodeFormat.decode (branchWord l r) =
      toVal (Tree.Node.branch (l.setWidth 256) (r.setWidth 256)) := by
  rw [← branch_bits]
  exact Tree.nodeFormat.decode_encode (branch_fits l r)

variable {c : Context} {st : Omegyu.State} {ι : Operand} {ρ : Ty}

theorem unpack_leaf (v : U128) :
    (Tree.nodeFormat.unpack (.var (leafWord v))).eval c = .ok (toVal (Tree.Node.leaf v)) := by
  rw [← leaf_bits]
  exact Tree.nodeFormat.unpack_encode (leaf_fits v)

theorem unpack_branch (l r : U64) :
    (Tree.nodeFormat.unpack (.var (branchWord l r))).eval c =
      .ok (toVal (Tree.Node.branch (l.setWidth 256) (r.setWidth 256))) := by
  rw [← branch_bits]
  exact Tree.nodeFormat.unpack_encode (branch_fits l r)

theorem pack_leaf (v : U128) (k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ) :
    (Tree.nodeFormat.pack (.var (toVal (Tree.Node.leaf v))) ρ k).run c st =
      (k (.var (leafWord v))).run c st := by
  rw [← leaf_bits]
  exact Tree.nodeFormat.pack_run (leaf_fits v) rfl k

theorem pack_branch (l r : U64) (k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ) :
    (Tree.nodeFormat.pack (.var (toVal (Tree.Node.branch (l.setWidth 256) (r.setWidth 256))))
      ρ k).run c st =
      (k (.var (branchWord l r))).run c st := by
  rw [← branch_bits]
  exact Tree.nodeFormat.pack_run (branch_fits l r) rfl k

theorem refuses_large_child (l r : U256) (large : 2 ^ 64 ≤ l.toNat ∨ 2 ^ 64 ≤ r.toNat)
    (k : Expr Ty.denote .u256 → Stmt Ty.denote ι ρ) :
    (Tree.nodeFormat.pack (.var (toVal (Tree.Node.branch l r))) ρ k).run c st =
      .error (.panic 0x11) := by
  apply Tree.nodeFormat.pack_refused _ (x := toVal (Tree.Node.branch l r)) rfl
  intro ok
  change True ∧ (l.toNat < 2 ^ 64 ∧ r.toNat < 2 ^ 64 ∧ True) ∧ True at ok
  omega

end Tests.Recursive
