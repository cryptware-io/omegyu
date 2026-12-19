import Omegyu.Compile.Law.Sound.Composition
import Omegyu.Logic.StorageRanges

/-!
# Checking the ranges exposed by raw list operations

Check an entire history against one storage domain. Include observed
counts, even if the program never uses the newly enabled indices.
Sparse domains can instead be supplied with independent evidence.
-/

namespace Omegyu.Compile

open Sim

/-- Exact for count ranges. For a point access the automatic checker
also reserves the prefix up to that offset. -/
def Sim.Requirements.windows (q : Requirements) : List Slot.Window :=
  q.ranges ++ q.slots.map fun a => ⟨a.region, a.input, a.offset + 1⟩

structure Reservation (l : Layout) (q : Requirements) where
  scope : StorageScope l q.slots
  ranges : ∀ w ∈ q.ranges, Slot.Window.Within scope.used w

namespace Reservation

variable {l : Layout} {q other : Requirements}

def check (l : Layout) (q : Requirements) : Except String (Reservation l q) :=
  if h : Slot.Window.check keccakWords l (Slot.Window.compact q.windows) then
    .ok (by
      have clear := Slot.Window.separates h
      rw [Slot.Window.compact_footprint] at clear
      refine ⟨⟨_, clear, ?_⟩, ?_⟩
      · intro a mem
        exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨a, mem, rfl⟩),
          rfl, rfl, Nat.lt_succ_self _⟩
      · intro w mem i hi
        exact ⟨w, List.mem_append_left _ mem, rfl, rfl, hi⟩)
  else .error "could not reserve the requested storage ranges in the same region"

/-- Restrict the obligations, preserving the common domain for all
frames, including a callback to an already active account. -/
def restrict (h : Reservation l q) (slots : other.slots ⊆ q.slots)
    (ranges : other.ranges ⊆ q.ranges) : Reservation l other :=
  ⟨h.scope.restrict slots, fun w mem => h.ranges w (ranges mem)⟩

theorem checks (h : Reservation l q) {A : Requirements.External}
    (sites : ∀ p ∈ q.sites, A p.1 p.2) :
    q.Checks h.scope.used A (Slot.Window.Within h.scope.used) :=
  ⟨⟨h.scope.includes, sites⟩, h.ranges⟩

theorem covered {ι : Operand} {τ : Ty} {p : Stmt Ty.denote ι τ} {c : Context} {s : State}
    (h : Reservation l (Requirements.scan l p c s {}).2) {A : Requirements.External}
    (sites : ∀ site ∈ (Requirements.scan l p c s {}).2.sites, A site.1 site.2) :
    p.Covered (Requirements.Access l h.scope.used (Slot.Window.Within h.scope.used)) A c s :=
  ((Requirements.audit l _ A c _ p s {}).2.mp (h.checks sites)).2

/-- Every enabled index is clear of static fields, without enumerating
the list. Distinct hashes and offsets are separated by `scope.separates.entries`. -/
theorem item (h : Reservation l q) {p : Placed} (mem : p ∈ l.placed)
    {e : Shape} {way : Path Ty.denote p.decl.shape (.list e)}
    {ctx : Context} {path : List Step} (resolved : way.eval ctx = .ok path)
    {count i : U256} (access : Requirements.Access l h.scope.used (Slot.Window.Within h.scope.used)
      p.decl.region p.decl.name path .u256 count)
    (live : i < count) {word : Nat} (inside : word < e.span) :
    ¬l.Reserves p.decl.region (p.slot keccakWords (path ++ [.item i]) word).toNat := by
  have found := Shape.container_eval (by intro bad; cases bad) resolved
  rw [Placed.slot_item found]
  exact h.scope.separates.clear ((access.2 _ (count_mem mem resolved count)).item live inside)

open Network

theorem admitted {calls : Calls} {net : Network calls} {used : Domain}
    {next : Invocation.Continuation calls} {x : Invocation calls} {s : State}
    (h : Reservation x.code.contract.layout (x.requirements s))
    (host : x.Hosted net used) (same : used.slots x.msg.self = h.scope.used)
    (sites : ∀ p ∈ (x.requirements s).sites, x.Boundary net used next p.1 p.2) :
    x.Admitted net used next s := by
  refine ⟨host, ?_, ?_⟩
  · rw [same]
    exact h.scope.separates
  · rw [same]
    exact (h.checks sites).1

end Reservation
end Omegyu.Compile
