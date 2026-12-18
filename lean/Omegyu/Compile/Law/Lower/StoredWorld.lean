import Omegyu.Compile.Law.Lower.Kept
import Omegyu.Logic.Storage

/-!
# Source writes and physical writes

`World.store` applies to both regions and to any value. It asks for
the physical words of the new image and preservation of slots outside
that image. Hash separation and ownership recover the frame for all
other source paths. Old payload slots of the replaced value may be stale.

`Places.separated` also supplies separation within the new image, so a
writer can retain words already written while it writes the next ones.

Mutation checks on isolated copies, with passing controls

| Mutation | Proof that failed |
|---|---|
| Let the list count own the first hashed slot | `Shape.Owns.unique` |
| Drop the element stride or discard the mapping key | `Shape.Owns.unique` |
| Ignore the route's final offset | `Slot.extend_shift`, `Slot.extend_inj` |
| Hash the slot after the header | `Image.bounded_header` |
| Add one to component offsets | `Image.bounded_pair`, `Image.bounded_many` |
| Allow a count of 2^256 | `Ty.fits_of_storage` |
| Fall back to persistent storage on other transient slots | `region_put` |
| Skip a slot or write zero in the straight-line writer | `putAll_get` |
| Preserve outside words from the written region only | `World.store` |
-/

namespace Omegyu.Compile.Sim

mutual
/-- Any represented value meets the bounds required to store it. -/
theorem Leaves.storageFits {M : Ir.Memory} {lo heap : Nat} :
    (τ : Ty) → (x : τ.denote) → (ws : List U256) →
      Leaves M lo heap τ x ws → τ.StorageFits x
  | .bytes, _, _, h | .string, _, _, h => by
    obtain ⟨_, _, _, room, high, _⟩ := h
    simp only [Ty.StorageFits]
    omega
  | .array a, xs, _, h => by
    obtain ⟨p, _, _, room, high, count, each⟩ := h
    refine ⟨count ▸ (M.loadWord p.toNat).isLt, by omega, ?_⟩
    intro x mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    exact Leaves.storageFits a _ _ (each i hi)
  | .vector a _ _, xs, _, h => by
    intro x mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
    exact Leaves.storageFits a _ _ (h.2 i hi)
  | .tuple ts _, xs, _, h => LeavesAll.storageFits ts xs _ h
  | .sum ts _ _, x, _, h => LeavesAll.storageFits ts (Choice.spread ts x) _ h.2
  | .uint _, _, _, _ | .int _, _, _, _ | .fixed _, _, _, _ | .wide _, _, _, _
  | .bool, _, _, _ | .address, _, _, _ => trivial

theorem LeavesAll.storageFits {M : Ir.Memory} {lo heap : Nat} :
    (ts : List Ty) → (xs : Values ts) → (ws : List U256) →
      LeavesAll M lo heap ts xs ws → Values.StorageFits ts xs
  | [], _, _, _ => trivial
  | t :: ts, (x, xs), _, h =>
    ⟨Leaves.storageFits t x _ h.1, LeavesAll.storageFits ts xs _ h.2⟩
end

namespace Image

/-- Distinct live traces name distinct physical slots. -/
def Separated (a : Image) (base : U256) : Prop :=
  ∀ t w, a t w → ∀ u v, a u v →
    Slot.reach keccakWords base t = Slot.reach keccakWords base u → t = u

/-- The words a reader can observe. -/
def Installed (a : Image) (r : Region) (base : U256) (m : Ir.Machine) : Prop :=
  ∀ t w, a t w → region m r (Slot.reach keccakWords base t) = w

/-- A write installs the image, preserving unrelated slots and the rest
of the world. Scratch memory and allocation are handled separately. -/
structure Writes (a : Image) (r : Region) (base : U256) (m m' : Ir.Machine) : Prop where
  installed : a.Installed r base m'
  outside : ∀ r' k, (r' = r → ∀ t w, a t w → k ≠ Slot.reach keccakWords base t) →
    region m' r' k = region m r' k
  balance : m'.balance = m.balance
  others : m'.world = m.world
  logs : m'.logs = m.logs

end Image

variable {l : Layout} {used : Slot.Footprint} {p : Placed}
  {path : List Step} {τ : Ty} {st : State} {m m' : Ir.Machine}
  {owner : Address} {R : Models owner}

theorem physical_slot (p : Placed) (path : List Step) (t : Slot.Trace) :
    Slot.of keccakWords p.base (Slot.extend (p.trace path 0) t) =
      Slot.reach keccakWords (p.slot keccakWords path 0) t :=
  Slot.reach_extend _ _ _ _

theorem Places.separated {x : τ.denote}
    (places : Places l used p.decl.region p.decl.name path τ x)
    (sep : Hash.Separates keccakWords used l) (mem : p ∈ l.placed)
    (d : p.decl.shape.Direct path τ) :
    (τ.image x).Separated (p.slot keccakWords path 0) := by
  intro t w cell u v other same
  rw [← physical_slot, ← physical_slot] at same
  exact Slot.extend_inj (l.trace_injective sep mem mem rfl (d.cell cell).first
    (d.cell other).first (places p mem rfl rfl _ _ cell) (places p mem rfl rfl _ _ other) same).2

theorem World.installed (world : World l used R st m) (mem : p ∈ l.placed)
    (d : p.decl.shape.Direct path τ)
    (places : Places l used p.decl.region p.decl.name path τ
      (st.read p.decl.region p.decl.name path τ)) :
    (τ.image (st.read p.decl.region p.decl.name path τ)).Installed p.decl.region
      (p.slot keccakWords path 0) m := by
  intro t w cell
  rw [← physical_slot]
  exact world.kept p mem path τ d t w cell (places p mem rfl rfl _ _ cell)

/-- The encoding of a static value is valid. -/
theorem valid_static {τ : Ty} (static : τ.dynamic = false) (v : τ.denote) :
    τ.valid (τ.encode v) = true := by
  simp [Ty.valid, Ty.length_encode τ v static, Ty.decode_encode τ v (Ty.fits_of_static τ _ static)]

theorem stored_write (r : Region) (name : String) (path : List Step) (st : State)
    (τ : Ty) (x : τ.denote) :
    stored (st.write r name path τ x) r name path (τ.encode x).length = τ.encode x := by
  apply List.ext_getElem (by simp [stored])
  intro i h₁ h₂
  simp [stored, region_write, State.writeWords, List.getD_eq_getElem?_getD, h₂]

theorem World.store (sep : Hash.Separates keccakWords used l)
    (world : World l used R st m) (mem : p ∈ l.placed) (d : p.decl.shape.Direct path τ)
    (unique : ∀ σ, p.decl.shape.Reaches path σ → σ = τ) {x : τ.denote}
    (fits : τ.StorageFits x) (places : Places l used p.decl.region p.decl.name path τ x)
    (written : (τ.image x).Writes p.decl.region (p.slot keccakWords path 0) m m') :
    World l used R (st.write p.decl.region p.decl.name path τ x) m' := by
  have read := st.read_write_same p.decl.region p.decl.name path τ x (τ.fits_of_storage x fits)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q mq way σ e t w cell tracked
    by_cases same : q.decl.region = p.decl.region ∧ q.decl.name = p.decl.name ∧ way = path
    · obtain ⟨hr, hn, rfl⟩ := same
      obtain rfl := l.same_of_named mq mem hr hn
      obtain rfl := unique σ e.reaches
      rw [read] at cell
      rw [physical_slot]
      exact written.installed _ _ cell
    · rw [State.read_write_of_ne _ _ _ _ _ _ _ _ _ _ (by grind)] at cell
      refine (written.outside _ _ ?_).trans (world.kept q mq way σ e _ _ cell tracked)
      intro hr u v new equal
      rw [← physical_slot] at equal
      obtain ⟨rfl, traces⟩ := l.trace_injective sep mq mem hr (e.cell cell).first (d.cell new).first
        tracked (places p mem rfl rfl _ _ new) equal
      exact same ⟨rfl, rfl, ((e.cell cell).unique (d.cell new) traces).1⟩
  · intro q mq way σ e
    by_cases same : q.decl.region = p.decl.region ∧ q.decl.name = p.decl.name ∧ way = path
    · obtain ⟨hr, hn, rfl⟩ := same
      obtain rfl := l.same_of_named mq mem hr hn
      obtain rfl := unique σ e.reaches
      rw [read]
      refine ⟨fits, fun static => ?_⟩
      rw [← Ty.length_encode _ x static, stored_write]
      exact valid_static static x
    · rw [State.read_write_of_ne _ _ _ _ _ _ _ _ _ _ (by grind)]
      have old : stored (st.write p.decl.region p.decl.name path τ x) q.decl.region
          q.decl.name way σ.size = stored st q.decl.region q.decl.name way σ.size := by
        simp only [stored, region_write]
        apply List.map_congr_left
        intro i _
        split
        · next hr =>
          simp only [State.writeWords]
          rw [hr, ite_eq_right]
          intro both
          exact same ⟨hr, both.1, both.2⟩
        · rfl
      rw [old]
      exact world.canonical q mq way σ e
  · rw [written.balance]
    cases p.decl.region <;> exact world.balance
  · rw [written.others]
    cases p.decl.region <;> exact world.others
  · rw [written.logs]
    cases p.decl.region <;> exact world.logs
  · rw [written.others]
    cases p.decl.region <;> exact world.nonce

/-- The machine after `sstore` writes words to the slots from `slot + i` on,
one after the other. -/
def putAll (m : Ir.Machine) (r : Region) (slot : U256) : Nat → List U256 → Ir.Machine
  | _, [] => m
  | i, w :: ws => putAll (m.put r (slot + BitVec.ofNat 256 i) w) r slot (i + 1) ws

/-- Writes to storage keep the rest of the machine. -/
theorem putAll_keeps (r : Region) (slot : U256) :
    ∀ (m : Ir.Machine) (i : Nat) (ws : List U256), (putAll m r slot i ws).memory = m.memory ∧
      (putAll m r slot i ws).heap = m.heap ∧ (putAll m r slot i ws).balance = m.balance ∧
      (putAll m r slot i ws).world = m.world ∧ (putAll m r slot i ws).logs = m.logs
  | m, _, [] => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | m, i, w :: ws => by
    obtain ⟨a, b, c, d, e⟩ := putAll_keeps r slot (m.put r (slot + BitVec.ofNat 256 i) w) (i + 1) ws
    simp only [putAll]
    cases r <;> exact ⟨a, b, c, d, e⟩

/-- A write leaves a slot alone if no written word targets it. -/
theorem putAll_outside (r r' : Region) (slot k : U256) :
    ∀ (m : Ir.Machine) (i : Nat) (ws : List U256),
      (r' = r → ∀ j < ws.length, k ≠ slot + BitVec.ofNat 256 (i + j)) →
      region (putAll m r slot i ws) r' k = region m r' k
  | _, _, [], _ => rfl
  | m, i, x :: xs, outside => by
    simp only [putAll]
    rw [putAll_outside r r' slot k _ _ xs ?_, region_put]
    · split
      · next hr =>
        have ne : k ≠ slot + BitVec.ofNat 256 i := outside hr 0 (by simp)
        simp [hr, ne]
      · rfl
    · intro hr j hj
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact outside hr (j + 1) (by simpa using hj)

/-- A word survives the later writes when they are at different slots. -/
theorem putAll_get (r : Region) (slot : U256) :
    ∀ (m : Ir.Machine) (i : Nat) (ws : List U256) (j : Nat) (hj : j < ws.length),
      (∀ k < ws.length, j < k →
        slot + BitVec.ofNat 256 (i + j) ≠ slot + BitVec.ofNat 256 (i + k)) →
      region (putAll m r slot i ws) r (slot + BitVec.ofNat 256 (i + j)) = ws[j]
  | _, _, [], _, hj, _ => by cases hj
  | m, i, x :: xs, 0, _, apart => by
    rw [putAll, putAll_outside r r _ _ _ _ xs ?_]
    · simp [region_put]
    · intro _ k hk
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact apart (k + 1) (by simpa using hk) (by omega)
  | m, i, x :: xs, j + 1, hj, apart => by
    rw [putAll, List.getElem_cons_succ, show i + (j + 1) = i + 1 + j by omega]
    apply putAll_get r slot
    intro k hk lt
    rw [Nat.add_assoc, Nat.add_comm 1, Nat.add_assoc, Nat.add_comm 1]
    exact apart (k + 1) (by simpa using hk) (by omega)

/-- The straight-line writer implements the physical image of a static value. -/
theorem writes_row {r : Region} {slot : U256} {ws : List U256}
    (sep : (Image.row ws).Separated slot) (m : Ir.Machine) :
    (Image.row ws).Writes r slot m (putAll m r slot 0 ws) := by
  obtain ⟨_, _, b, o, logs⟩ := putAll_keeps r slot m 0 ws
  refine ⟨?_, ?_, b, o, logs⟩
  · rintro ⟨hs, i⟩ w ⟨empty, get⟩
    change hs = [] at empty
    subst hs
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp get
    have written := putAll_get r slot m 0 ws i hi
    simp only [Nat.zero_add] at written
    apply written
    intro j hj lt same
    have eq := sep ([], i) _ ⟨rfl, List.getElem?_eq_getElem hi⟩
      ([], j) _ ⟨rfl, List.getElem?_eq_getElem hj⟩ same
    exact Nat.ne_of_lt lt (congrArg Prod.snd eq)
  · intro r' k outside
    apply putAll_outside
    intro hr j hj
    rw [Nat.zero_add]
    exact outside hr ([], j) _ ⟨rfl, List.getElem?_eq_getElem hj⟩

end Omegyu.Compile.Sim
