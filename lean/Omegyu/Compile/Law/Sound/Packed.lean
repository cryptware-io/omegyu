import Omegyu.Compile.Law.Sound.Scope
import Omegyu.Std.Storage.Packing.Field.Law

/-!
# Packed fields at reached EVM locations

A checked word carries both its source path and the evidence for all hash
inputs and displacements along that path. Use a single packing plan per
word, whether obtained by derivation or supplied by the contract author.
-/

namespace Omegyu.Compile.StorageScope

open Omegyu.Std

variable {l : Layout} {xs : List Slot.Access} {scope : StorageScope l xs}

structure Word (scope : StorageScope l xs) where
  root : Placed
  path : List Step
  offset : Nat
  kept : l.Keeps root path offset
  tracked : root.Hashes keccakWords scope.used path offset

namespace Word

/-- The same inclusion evidence used to prove source coverage suffices
to construct a word. Static words have an empty list of hash inputs. -/
def ofAccesses (scope : StorageScope l xs) {p : Placed} {path : List Step} {offset : Nat}
    (kept : l.Keeps p path offset)
    (seen : Slot.accesses keccakWords p (p.trace path offset) ⊆ xs) : Word scope :=
  ⟨p, path, offset, kept, (Slot.visit_spec keccakWords _ _ scope.used _ _).2.mp
    (fun a mem => scope.includes a (seen mem))⟩

def location (w : Word scope) : Region × U256 :=
  (w.root.decl.region, w.root.slot keccakWords w.path w.offset)

variable {u v : Word scope}

theorem injective (same : u.location = v.location) : u = v := by
  obtain ⟨p, path, i, kp, hp⟩ := u
  obtain ⟨q, steps, j, kq, hq⟩ := v
  obtain ⟨rfl, rfl, rfl⟩ :=
    l.slot_injective scope.separates kp kq (congrArg Prod.fst same) hp hq (congrArg Prod.snd same)
  rfl

def load (w : Word scope) (owner : Address) (world : Evm.World) : U256 :=
  match w.location.1 with
  | .persistent => world.sload owner w.location.2
  | .transient => world.tload owner w.location.2

def store (w : Word scope) (owner : Address) (value : U256) (world : Evm.World) : Evm.World :=
  match w.location.1 with
  | .persistent => world.sstore owner w.location.2 value
  | .transient => world.tstore owner w.location.2 value

/-- The EVM changes exactly this account's source word. -/
theorem load_store (u v : Word scope) (a b : Address) (x : U256) (world : Evm.World) :
    v.load b (u.store a x world) =
      if a = b ∧ u.location = v.location then x else v.load b world := by
  unfold load store
  generalize u.location = p
  generalize v.location = q
  obtain ⟨r, i⟩ := p
  obtain ⟨s, j⟩ := q
  cases r <;> cases s <;> by_cases owner : a = b <;>
    simp [Evm.World.sstore, Evm.World.sload, Evm.World.account_insert, Evm.World.tstore,
      Evm.World.tload, _root_.Std.TreeMap.getD_insert, _root_.Std.LawfulEqCmp.compare_eq_iff_eq,
      owner] <;> rfl

/-- Read a word of any live storage image, including data reached
through a dynamically sized member of a larger value. -/
theorem of_image {c : Contract} {scope : StorageScope c.layout xs}
    (w : Word scope) {owner : Address} {R : Sim.Models owner} {s : State} {world : Evm.World}
    (state : Represents c scope.used R s world)
    {path : List Step} {τ : Ty} {t : Slot.Trace} {value : U256}
    (direct : w.root.decl.shape.Direct path τ)
    (cell : τ.image (s.read w.root.decl.region w.root.decl.name path τ) t value)
    (atWord : Slot.extend (w.root.trace path 0) t = w.root.trace w.path w.offset) :
    w.load owner world = value := by
  obtain ⟨m, related, mir⟩ := state
  have occupied : Sim.Tracked scope.used w.root path t := by
    simp only [Sim.Tracked, atWord]
    exact w.tracked
  have kept := related.kept w.root w.kept.placed path _ direct _ _ cell occupied
  rw [atWord] at kept
  simp only [load, location, Placed.slot]
  cases reg : w.root.decl.region <;> rw [reg] at kept
  · exact (Emit.Mirrors.storage mir _).trans kept
  · exact (Emit.Mirrors.transient mir _).trans kept

/-- The state relation in `call_sound` determines the EVM word from
the source backing a packed field. This includes a word inside a list
or mapping, in either storage region. -/
theorem represented {c : Contract} {scope : StorageScope c.layout xs}
    (w : Word scope) {owner : Address} {R : Sim.Models owner} {s : State} {world : Evm.World}
    (state : Represents c scope.used R s world)
    (direct : w.root.decl.shape.Direct w.path .u256) (first : w.offset = 0) :
    w.load owner world = s.read w.root.decl.region w.root.decl.name w.path .u256 := by
  have image (x : U256) : Ty.image .u256 x ([], 0) x := ⟨rfl, by simp [Ty.encode]; rfl⟩
  exact w.of_image state direct (image _) (by simp [Slot.extend, Slot.shift, first])

end Word

/-- A field projection names a word in the certified domain, then one
of that word's fields. Distinct occurrences of a word use the same plan. -/
structure Field (plan : Word scope → Packing) (width : Fin 257) where
  word : Word scope
  part : (plan word).Field width

namespace Field

variable {plan : Word scope → Packing} {n k : Fin 257}
  {f : Field plan n} {g : Field plan k}

def occupies (f : Field plan n) (r : Region) (slot : U256) (bit : Fin 256) : Prop :=
  f.word.location = (r, slot) ∧ f.part.offset ≤ bit.val ∧ bit.val < f.part.offset + n.val

/-- A shared physical bit identifies both the source word and the field
index. A zero-width field occupies no bits. -/
theorem bit_injective {r : Region} {slot : U256} {bit : Fin 256}
    (hf : f.occupies r slot bit) (hg : g.occupies r slot bit) :
    f.word = g.word ∧ f.part.index.val = g.part.index.val := by
  obtain ⟨u, p⟩ := f
  obtain ⟨v, q⟩ := g
  have same : u = v := Word.injective (hf.1.trans hg.1.symm)
  subst v
  refine ⟨rfl, ?_⟩
  by_cases eq : p.index = q.index
  · exact congrArg Fin.val eq
  have disjoint := Packing.Field.apart eq
  change p.offset + n.val ≤ q.offset ∨ q.offset + k.val ≤ p.offset ∨
    n.val = 0 ∨ k.val = 0 at disjoint
  have left : p.offset ≤ bit.val ∧ bit.val < p.offset + n.val := hf.2
  have right : q.offset ≤ bit.val ∧ bit.val < q.offset + k.val := hg.2
  omega

def read (f : Field plan n) (owner : Address) (world : Evm.World) : BitVec n.val :=
  f.part.read (f.word.load owner world)

def write (f : Field plan n) (owner : Address) (x : BitVec n.val) (world : Evm.World) :
    Evm.World :=
  f.word.store owner (f.part.put (f.word.load owner world) x) world

theorem read_write (f : Field plan n) (owner : Address) (x : BitVec n.val) (world : Evm.World) :
    f.read owner (f.write owner x world) = x := by
  simp [read, write, Word.load_store, Packing.Field.read_put]

/-- This includes another account, another storage region, a different
nested element, or a neighbor packed in the same EVM word. -/
theorem read_other (f : Field plan n) (g : Field plan k) (a b : Address)
    (different : a ≠ b ∨ f.word ≠ g.word ∨ f.part.index.val ≠ g.part.index.val)
    (x : BitVec n.val) (world : Evm.World) :
    g.read b (f.write a x world) = g.read b world := by
  unfold read write
  rw [Word.load_store]
  split
  · rename_i same
    obtain ⟨u, p⟩ := f
    obtain ⟨v, q⟩ := g
    have eq : u = v := Word.injective same.2
    subst v
    have owners := same.1
    subst b
    apply Packing.Field.read_other
    intro indices
    rcases different with ne | ne | ne
    · exact ne rfl
    · exact ne rfl
    · exact ne (congrArg Fin.val indices)
  · rfl

end Field
end Omegyu.Compile.StorageScope
