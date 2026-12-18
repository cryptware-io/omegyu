import Omegyu.Compile.Law.Lower.StorageBuffer

/-!
# Reading dynamic elements into a reserved array

Each turn reads a whole element at its computed slot, including any
nested arrays, and writes its leaves into the preallocated buffer.
An allocation failure in a nested reader propagates to the caller.
-/

namespace Omegyu.Compile.Sim.StorageArray

open LowerM
open Codec (Stable Does)

variable {S : Setting} {a : Ty} {r : Region} {base : U256} {P : Nat}
  {first p j n : Ir.Expr} {Q : Ir.Outcome → Prop} {i : Nat} {x : a.denote}
  {g : Lowering} {xs : List a.denote} {pre : Ir.Scope → Ir.Machine → Prop}
  {post : Lowering → Ir.Outcome → Prop}

def Readable (S : Setting) (a : Ty) (r : Region) (base : U256) : Needs a := fun i x m =>
  Heap S.c S.lo m ∧ 32 ≤ S.lo ∧ a.StorageFits x ∧
  (a.image x).Installed r (place base a.size i) m

def Copied (S : Setting) (a : Ty) (P : Nat) : Effect a := fun i x m m' =>
  ∃ m₁ ws, Fetched S a x m ws m₁ ∧
    m' = {m₁ with memory := storedAt m₁.memory (address P a.size i) ws}

def readOne (r : Region) (a : Ty) (first p j : Ir.Expr) (_ : List Ir.Expr) (next : Use) :=
  named (sum first (times j a.size)) fun slot =>
    loadValue r slot a 0 fun ws => do
      return storeAt (itemAt p j a.size) ws (← next [])

theorem read_one (law : Fetches a) (rf : Reads g.nextVar [first])
    (rp : Reads g.nextVar [p]) (rj : Reads g.nextVar [j])
    (oom : Sim.AllowsLimit Q) :
    Sat (readOne r a first p j [] fun ws => pure (.continue_ ws)) g fun code _ =>
      Does S.c code (Visit S a base P first p j (Readable S a r base) (Copied S a P)
        Q i x) Q := by
  let visit := Visit S a base P first p j (Readable S a r base) (Copied S a P) Q i x
  have stays : Stable g.nextVar visit := Visit.stable rf rp rj
  have rk := Codec.Reads.sum rf (Codec.Reads.times rj a.size)
  refine Codec.named_does (post := fun _ => Q) stays rk fun slot g₁ le₁ rs => ?_
  let ready (s : Ir.Scope) (m : Ir.Machine) :=
    visit s m ∧ slot.eval S.c s.vars = place base a.size i
  have stable : Stable g₁.nextVar ready := (stays.mono le₁.vars).and (Stable.eval rs _)
  refine (law S r (place base a.size i) x slot 0 _ g₁ ready (fun _ => Q)
    rs stable ?_ (fun _ => oom) ?_).mono fun _ _ run => run.weaken ?_
  · rintro s m ⟨h, key⟩
    exact ⟨by simp [key], h.ready⟩
  · intro ws g₂ _ _
    refine Sat.bind (Sat.pure' (Sat.pure' ?_))
    rintro g' _ s m ⟨m₀, ⟨h, _⟩, got⟩
    have len : ws.length = a.size := (List.length_map _).symm.trans (Leaves.length _ _ _ got.fresh)
    rw [run_storeAt _ _ _ _ _ _ _ h.clear h.position (by rw [len]; exact h.limit)]
    exact h.finish _ ⟨m, _, got, rfl⟩
  · rintro s m ⟨h, key⟩
    exact ⟨h, key.trans h.key⟩

theorem read_loop (law : Fetches a) (rf : Reads g.nextVar [first])
    (rp : Reads g.nextVar [p])
    (input : ∀ s m, pre s m → first.eval S.c s.vars = base ∧
      p.eval S.c s.vars = BitVec.ofNat 256 P ∧ n.eval S.c s.vars = BitVec.ofNat 256 xs.length ∧
      Heap S.c S.lo m ∧ 32 ≤ S.lo ∧ S.floor ≤ P ∧ address P a.size xs.length ≤ m.heap ∧
      xs.length < 2 ^ 256 ∧ (∀ x ∈ xs, a.StorageFits x) ∧
      (Image.many a.size a.image xs).Installed r base m)
    (oom : ∀ g', Sim.AllowsLimit (post g')) {rest : LowerM Ir.Code}
    (after : ∀ g₁, g.Le g₁ → Sat rest g₁ fun code g₂ =>
      Does S.c code (fun s m => ∃ m₀, pre s m₀ ∧
        Filling S a xs P xs.length m₀ m) (post g₂)) :
    Sat (repeated n [] (readOne r a first p) (fun _ => rest)) g fun code g' =>
      Does S.c code pre (post g') := by
  refine walk (xs := xs) (P := P) (base := base) (need := Readable S a r base)
    (effect := Copied S a P) rf rp (Filling S a xs P) ?_ ?_ ?_ after
  · intro s m hp
    obtain ⟨key, ptr, count, heap, _, low, top, few, _⟩ := input s m hp
    exact ⟨count, few, key, ptr, low, Nat.lt_of_le_of_lt top heap.high,
      heap, Nat.le_refl _, fun _ _ _ => rfl, rfl, fun _ h => by omega⟩
  · intro s m₀ hp i hi m prior
    obtain ⟨_, _, _, _, room, low, top, _, fits, installed⟩ := input s m₀ hp
    refine ⟨⟨prior.heap, room, fits _ (List.getElem_mem hi), ?_⟩, ?_⟩
    · intro t w cell
      have eq := installed _ _ ⟨i, hi, t, rfl, cell⟩
      rw [Slot.reach_shift] at eq
      rw [prior.rest]
      cases r <;> exact eq
    · rintro _ ⟨m₁, ws, got, rfl⟩
      exact Filling.next low top hi prior got
  · intro i x g₁ le lt end_
    exact read_one law (rf.mono le.vars) (rp.mono le.vars) (Reads.var lt) (oom end_)

end Omegyu.Compile.Sim.StorageArray
