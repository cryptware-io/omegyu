import Omegyu.Evm.Resource.Stack.Writes

/-!
# Forwarding memory words across disjoint writes

A stored word expires its relation to the return buffer. Its bounds
remain valid after a child call, including a reentrant call, if the
output window misses the word. No convention about heap slots is used.
The same disjointness test protects both word values and calldata slices.

The controls passed. Allowing a one-byte overlap broke `preserve`.
Ignoring the last byte of the copy broke `Slice.Holds.keep`. Reading
zero one byte below the untouched suffix broke `Cells.Holds.lookup`.
-/

namespace Omegyu.Evm.Gas.Stack

open Prague (word)

/-- All bytes at or beyond `zeroFrom` still read as zero. A write of
unknown extent loses this fact for all addressable words. -/
structure Cells where
  entries : List (U256 × Value) := []
  zeroFrom : Nat := 0
  deriving Repr, Inhabited, DecidableEq

private def disjoint (start count : Nat) (dst len : Value) : Bool :=
  len.upper = 0 || start + count ≤ dst.lower || dst.upper + len.upper ≤ start

private theorem preserve {m u : Evm.Memory} {dst len : Value} {x y : U256}
    {start count n : Nat} (a : dst.Holds n x) (b : len.Holds n y)
    (outside : Outside m u x y) (apart : disjoint start count dst len)
    {i : Nat} (lo : start ≤ i) (hi : i + 32 ≤ start + count) :
    u.read i 32 = m.read i 32 := by
  have := a.lower
  have := a.upper
  have := b.upper
  simp only [disjoint, Bool.or_eq_true, decide_eq_true_eq] at apart
  apply outside
  by_cases nz : y = 0
  · exact .inl nz
  · have pos : 0 < y.toNat := Nat.pos_of_ne_zero (fun h => nz (BitVec.eq_of_toNat_eq h))
    omega

private theorem stored {m : Evm.Memory} {i v : U256} :
    Outside m (m.write i.toNat v.toBytes) i 32 := by
  intro j apart
  apply Evm.Memory.read_apart
  rw [U256.size_toBytes]
  exact .inr (apart.resolve_left (by decide))

namespace Cells

structure Holds (s : Cells) (m : Evm.Memory) : Prop where
  saved : ∀ i v, (i, v) ∈ s.entries → ∀ n, v.Holds n (U256.ofBytes (m.read i.toNat 32))
  zero : ∀ i : U256, s.zeroFrom ≤ i.toNat → U256.ofBytes (m.read i.toNat 32) = 0

theorem empty : Holds {} {} := by
  refine ⟨by simp, ?_⟩
  intro i _
  have eq : ({} : Evm.Memory).read i.toNat 32 = ByteArray.slicePadded .empty 0 32 := by
    simp [Evm.Memory.read, slicePadded_data]
  rw [eq]
  decide +kernel

def keep (s : Cells) (dst len : Value) : Cells :=
  if len.upper = 0 then s else
    ⟨s.entries.filter (fun (i, _) => disjoint i.toNat 32 dst len),
      max s.zeroFrom (dst.upper + len.upper)⟩

def save (s : Cells) (vs : Values) : Cells :=
  let tail := keep s (get vs 0) (.const 32)
  match get vs 0 with
  | .const i => { tail with entries := (i, (get vs 1).expire) :: tail.entries }
  | _ => tail

def update (s : Cells) (vs : Values) : Write → Cells
  | .read => s
  | .store => save s vs
  | .copy => keep s (get vs 0) (get vs 2)
  | .output n => keep s (get vs n) (get vs (n+1))
  | .other => { zeroFrom := 2^256 }

variable {s : Cells} {m u : Evm.Memory} {n : Nat}

theorem Holds.same (valid : Holds s m) (read : ∀ i, u.read i 32 = m.read i 32) :
    Holds s u := by
  constructor
  · intro i v mem k
    rw [read]
    exact valid.saved i v mem k
  · intro i hi
    rw [read]
    exact valid.zero i hi

theorem Holds.keep {dst len : Value} {x y : U256} (valid : Holds s m)
    (a : dst.Holds n x) (b : len.Holds n y) (outside : Outside m u x y) :
    Holds (Cells.keep s dst len) u := by
  have := b.upper
  unfold Cells.keep
  split
  · apply valid.same
    exact fun i => outside i (.inl (BitVec.eq_of_toNat_eq (show y.toNat = 0 by omega)))
  constructor
  · intro i v mem k
    obtain ⟨hit, apart⟩ := List.mem_filter.mp mem
    rw [preserve a b outside apart (Nat.le_refl _) (Nat.le_refl _)]
    exact valid.saved i v hit k
  · intro i hi
    obtain ⟨old, far⟩ := Nat.max_le.mp hi
    rw [outside _ (.inr (.inr (Nat.le_trans (Nat.add_le_add a.upper b.upper) far)))]
    exact valid.zero i old

theorem Holds.update {f : Frame} {vs : Values} {w : Write} (valid : Holds s f.memory)
    (rel : Related f.returndata.size vs f.stack) (changed : EffectOn f u w) :
    Holds (Cells.update s vs w) u := by
  cases w with
  | read => exact valid.same changed
  | other =>
    refine ⟨by simp [Cells.update], ?_⟩
    intro i hi
    exact False.elim (Nat.not_le.mpr i.isLt hi)
  | output i => exact valid.keep (rel.words i) (rel.words _) changed
  | copy => exact valid.keep (rel.words 0) (rel.words 2) changed
  | store =>
    have left := rel.words 0
    have apart : Outside f.memory u (word f.stack 0) 32 := by rw [changed]; exact stored
    have tail := valid.keep left (len := .const 32) rfl apart
    simp only [Cells.update, save]
    split
    · rename_i j eq
      refine ⟨?_, tail.zero⟩
      intro i v hit k
      rcases List.mem_cons.mp hit with same | old
      · cases same
        rw [changed]
        rw [eq] at left
        rw [show word f.stack 0 = j from left]
        have written := Evm.Memory.read_written f.memory j.toNat (word f.stack 1).toBytes
        rw [U256.size_toBytes] at written
        rw [written, U256.ofBytes_toBytes]
        exact (rel.words 1).expire k
      · exact tail.saved i v old k
    · exact tail

def lookup (s : Cells) (i : U256) : Option Value :=
  if s.zeroFrom ≤ i.toNat then some (.const 0) else s.entries.lookup i

private theorem Holds.lookup (valid : Holds s m) {i : U256} {v : Value}
    (hit : s.lookup i = some v) (k : Nat) :
    v.Holds k (U256.ofBytes (m.read i.toNat 32)) := by
  unfold Cells.lookup at hit
  split at hit
  · cases hit
    exact valid.zero _ (by assumption)
  · obtain ⟨l, r, e, _⟩ := List.lookup_eq_some_iff.mp hit
    exact valid.saved i v (by rw [e]; simp) k

def refine (s : Cells) (x y : State) : State :=
  match get x.values 0 with
  | .const i => match s.lookup i with
    | some v => { y with values := y.values.set 0 v }
    | none => y
  | _ => y

theorem loaded {image : Image} {x y : State} {f t : Frame}
    (valid : Holds s f.memory) (h : Stack.Holds image x f)
    (ok : Stack.Holds image y t) (eq : Slice.EffectOf f t.memory t.stack .load) :
    Stack.Holds image (refine s x y) t ∧ Holds s t.memory := by
  constructor
  · unfold refine
    split <;> try exact ok
    rename_i i key
    split <;> try exact ok
    rename_i v hit
    have ix := h.stack.words 0
    rw [key] at ix
    have read := eq.2
    rw [show word f.stack 0 = i from ix] at read
    have same := valid.lookup hit t.returndata.size
    rw [← read] at same
    have rel := ok.stack.set 0 same
    rw [show t.stack.set 0 (word t.stack 0) = t.stack by cases t.stack <;> rfl] at rel
    exact { ok with stack := rel }
  · apply valid.same
    intro i
    rw [eq.1, Evm.Memory.read_touch]

end Cells

namespace Slice

def keep (s : Slice) (dst len : Value) : Slice :=
  if disjoint s.dst s.count dst len then s else {}

def update (s : Slice) (vs : Values) : Write → Slice
  | .read => s
  | .store => s.keep (get vs 0) (.const 32)
  | .copy => s.keep (get vs 0) (get vs 2)
  | .output n => s.keep (get vs n) (get vs (n+1))
  | .other => {}

variable {s : Slice} {m u : Evm.Memory} {n : Nat}

private theorem Holds.keep {dst len : Value} {x y : U256} (valid : s.Holds m)
    (a : dst.Holds n x) (b : len.Holds n y) (outside : Outside m u x y) :
    (s.keep dst len).Holds u := by
  unfold Slice.keep
  split
  · rename_i apart
    intro i k
    by_cases room : s.dst ≤ i.toNat ∧ i.toNat + 32 ≤ s.dst + s.count
    · rw [preserve a b outside apart room.1 room.2]
      exact valid i k
    · dsimp only [read]
      split
      · next h => exact False.elim (room ⟨h.1, h.2.1⟩)
      · exact Value.unknown ..
  · exact empty _

theorem Holds.update {f : Frame} {vs : Values} {w : Write} (valid : s.Holds f.memory)
    (rel : Related f.returndata.size vs f.stack) (changed : EffectOn f u w) :
    (s.update vs w).Holds u := by
  cases w with
  | read =>
    intro i k
    rw [changed]
    exact valid i k
  | store =>
    rw [changed]
    exact valid.keep (rel.words 0) (len := .const 32) rfl stored
  | copy => exact valid.keep (rel.words 0) (rel.words 2) changed
  | output i => exact valid.keep (rel.words i) (rel.words _) changed
  | other => exact empty _

end Slice
end Omegyu.Evm.Gas.Stack
