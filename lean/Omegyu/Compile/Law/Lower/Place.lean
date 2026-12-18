import Omegyu.Compile.Law.Lower.Slot

/-!
# From a root's slot to a place's

`rootSlot_sat`: a root's slot is the base the layout places it at, which
`Slot.reach` from it makes `Placed.slot`; `placed_of_decl`: the layout
places each declared root.  From there `slotOf_route` (`StoredPlace.lean`)
follows the steps toward a place.  Code that runs from no scope runs as
anything says (`Sat.vacuous`).
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- A machine that keeps the storage, ether and events of one that
represents a state represents it too. -/
theorem World.machine {l : Layout} {used : Slot.Footprint} {st : State}
    {m m' : Ir.Machine} {owner : Address} {R : Models owner}
    (world : World l used R st m) (storage : m'.storage = m.storage)
    (transient : m'.transient = m.transient) (balance : m'.balance = m.balance)
    (others : m'.world = m.world) (logs : m'.logs = m.logs) : World l used R st m' := by
  refine ⟨fun p mem path τ d t w cell hashes => ?_, world.canonical, balance.trans world.balance,
    (by rw [others]; exact world.others), logs.trans world.logs, by rw [others]; exact world.nonce⟩
  have kept := world.kept p mem path τ d t w cell hashes
  cases r : p.decl.region <;> rw [r] at kept <;> simp only [region] at kept ⊢
  · rw [storage]; exact kept
  · rw [transient]; exact kept

theorem Heap.machine {c : Ir.Context} {lo : Nat} {m m' : Ir.Machine} (heap : Heap c lo m)
    (same : m'.heap = m.heap) : Heap c lo m' :=
  ⟨same ▸ heap.low, same ▸ heap.high, fun cells found => same ▸ heap.guarded cells found⟩

theorem le_reserve (g : Lowering) (n : Nat) : g.Le { g with scratch := max g.scratch n } :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_max_left _ _, rfl⟩

namespace Setting

variable {S : Setting}

/-- Code runs as anything says from no scope: when the words of a source
variable cannot compute its value. -/
theorem Sat.vacuous {x : LowerM Ir.Code} {g : Lowering} {Γ : Pairs Ty.denote Words}
    {P : State → Prop} {R : State → Except Failure (S.β × State)}
    (sat : Sat x g fun _ _ => True) (void : ∀ ρ m, Env S.c Γ ρ m S.floor → False) :
    Sat x g fun code g' => S.Runs Γ g'.scratch code P R :=
  sat.mono fun _ _ _ _ _ _ _ env => (void _ _ env).elim

end Setting

/-- Every declared root has a placement in the layout. -/
theorem placed_of_decl {l : Layout} {name : String} {r : Region} {top : Shape}
    (decl : (⟨name, r, top⟩ : FieldDecl) ∈ l.decls) :
    ∃ base, (⟨⟨name, r, top⟩, base⟩ : Placed) ∈ l.placed := by
  obtain ⟨⟨d, base⟩, mem, same⟩ := List.mem_map.mp decl
  subst same
  exact ⟨base, mem⟩

/-- A root's slot, as `Compile.slots` gives it: its base. -/
theorem lookup_layoutSlots (l : Layout) {p : Placed} (mem : p ∈ l.placed) :
    (layoutSlots l).lookup (p.decl.region, p.decl.name) = some p.base := by
  unfold layoutSlots
  have general : ∀ ps : List Placed, ps.Pairwise Placed.Distinct → p ∈ ps →
      (ps.map fun q => ((q.decl.region, q.decl.name), q.base)).lookup
        (p.decl.region, p.decl.name) = some p.base := by
    intro ps
    induction ps with
    | nil => intro _ m; cases m
    | cons q qs ih =>
      intro named m
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp named
      simp only [List.map_cons, List.lookup]
      rcases List.mem_cons.mp m with rfl | m
      · simp
      · have differ : ((p.decl.region, p.decl.name) == (q.decl.region, q.decl.name)) = false := by
          rcases head p m with d | d <;> simp [Ne.symm d]
        rw [differ]
        exact ih tail m
  exact general l.placed l.named mem

namespace Setting

variable {S : Setting}

/-- The slot of a root the layout places is its base. -/
theorem rootSlot_sat {g : Lowering} (ready : S.Ready g) {p : Placed} (mem : p ∈ S.l.placed)
    {Q : Ir.Expr → Lowering → Prop} (q : Q (lit p.base) g) :
    Sat (rootSlot p.decl.region p.decl.name) g Q := by
  unfold rootSlot
  refine Sat.bind_get ?_
  simp only [ready.slots, lookup_layoutSlots S.l mem]
  exact Sat.pure' q

end Setting
end Omegyu.Compile.Sim
