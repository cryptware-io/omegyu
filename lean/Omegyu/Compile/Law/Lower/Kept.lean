import Omegyu.Compile.Law.Lower.Place
import Omegyu.Compile.Law.Codec.Small

/-!
# Writes to storage on the machine and in the source

`World.store` uses the effect of a write on the machine and in the
source, and uniqueness of roots by region and name. `canonical_zeros`
and `kept_zeros` establish both parts of the representation for fresh
storage, including nested dynamic values.
-/

namespace Omegyu.Compile.Sim

theorem run_sstore (c : Ir.Context) (s : Ir.Scope) (r : Region) (key value : Ir.Expr)
    (rest : Ir.Code) (m : Ir.Machine) :
    (Ir.Code.sstore r key value rest).run c s m =
      rest.run c s (m.put r (key.eval c s.vars) (value.eval c s.vars)) := by
  cases r <;> rfl

theorem run_sload (c : Ir.Context) (s : Ir.Scope) (v : Ir.Var) (r : Region) (key : Ir.Expr)
    (rest : Ir.Code) (m : Ir.Machine) :
    (Ir.Code.sload v r key rest).run c s m =
      rest.run c { s with vars := s.vars.set v (region m r (key.eval c s.vars)) } m := by
  cases r <;> rfl

theorem region_put (m : Ir.Machine) (r r' : Region) (k w : U256) :
    region (m.put r k w) r' =
      if r' = r then fun i => if i = k then w else region m r i else region m r' := by
  cases r <;> cases r' <;> rfl

theorem Heap.put {c : Ir.Context} {lo : Nat} {m : Ir.Machine} (heap : Heap c lo m) (r : Region)
    (k w : U256) : Heap c lo (m.put r k w) :=
  heap.machine (by cases r <;> rfl)

theorem Env.put {c : Ir.Context} {Γ : Pairs Ty.denote Words} {ρ : Ir.Vars} {m : Ir.Machine}
    {lo : Nat} (env : Env c Γ ρ m lo) (r : Region) (k w : U256) : Env c Γ ρ (m.put r k w) lo :=
  env.machine (by cases r <;> rfl) (by cases r <;> rfl)

theorem region_write (st : State) (r r' : Region) (root : String) (path : List Step) (τ : Ty)
    (v : τ.denote) :
    (st.write r root path τ v).region r' =
      if r' = r then State.writeWords (st.region r) root path (τ.encode v) else st.region r' := by
  cases r <;> cases r' <;> rfl

/-- Of roots a layout places, two of the same region and name are the
same. -/
theorem _root_.Omegyu.Layout.same_of_named (l : Layout) {p p' : Placed} (mem : p ∈ l.placed)
    (mem' : p' ∈ l.placed) (region : p.decl.region = p'.decl.region)
    (name : p.decl.name = p'.decl.name) : p = p' := by
  have general : ∀ (ps : List Placed), ps.Pairwise Placed.Distinct → p ∈ ps → p' ∈ ps →
      p = p' := by
    intro ps
    induction ps with
    | nil => intro _ m; cases m
    | cons q qs ih =>
      intro named inn inn'
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp named
      rcases List.mem_cons.mp inn with rfl | rest <;>
        rcases List.mem_cons.mp inn' with rfl | rest'
      · rfl
      · rcases head p' rest' with d | d
        · exact absurd region d
        · exact absurd name d
      · rcases head p rest with d | d
        · exact absurd region.symm d
        · exact absurd name.symm d
      · exact ih tail rest rest'
  exact general l.placed l.named mem mem'

theorem Ty.size_word {τ : Ty} (word : τ.word = true) : τ.size = 1 := by
  rcases Ty.word_cases word with rfl | rfl | ⟨n, rfl⟩ <;> rfl

end Omegyu.Compile.Sim

namespace Omegyu

mutual
theorem Ty.storageFits_zero : (τ : Ty) → τ.StorageFits τ.zero
  | .bytes | .string => by simp [Ty.StorageFits, Ty.zero]
  | .array _ => by simp [Ty.StorageFits, Ty.zero]
  | .tuple ts _ => Values.storageFits_zero ts
  | .sum ts _ _ => by
    simp only [Ty.StorageFits, Ty.zero, Choice.spread_zero]
    exact Values.storageFits_zero ts
  | .vector a _ _ => by
    intro x mem
    obtain rfl := (List.mem_replicate.mp mem).2
    exact a.storageFits_zero
  | .uint _ | .int _ | .fixed _ | .wide _ | .bool | .address => trivial

theorem Values.storageFits_zero : (ts : List Ty) → Values.StorageFits ts (Values.zero ts)
  | [] => trivial
  | t :: ts => ⟨t.storageFits_zero, Values.storageFits_zero ts⟩
end

namespace Compile.Sim

def Image.Zero (a : Image) : Prop := ∀ t w, a t w → w = 0

theorem Image.zero_row (n : Nat) : Image.Zero (Image.row (List.replicate n 0)) := by
  rintro t w ⟨_, eq⟩
  exact (List.mem_replicate.mp (List.mem_of_getElem? eq)).2

theorem Image.Zero.pair {a b : Image} (ha : a.Zero) (n : Nat) (hb : b.Zero) :
    (Image.pair a n b).Zero := by
  rintro t w (left | ⟨u, _, right⟩)
  · exact ha _ _ left
  · exact hb _ _ right

theorem Image.zero_static {τ : Ty} (st : τ.dynamic = false) : (τ.image τ.zero).Zero := by
  rw [τ.image_static _ st, Ty.encode_zero]
  exact zero_row _

end Compile.Sim

open Compile.Sim

mutual
theorem Ty.image_zero : (τ : Ty) → (τ.image τ.zero).Zero
  | .bytes | .string => by
    have eq : Image.text [] = Image.row [0] := by
      simp [Image.text, show Bytes.toWord [] = 0 by decide]
    simp only [Ty.image, Ty.zero, eq]
    exact Image.zero_row 1
  | .array a => by
    simp only [Ty.image, Ty.zero, List.length_nil]
    rintro t w (here | ⟨u, _, i, hi, _⟩)
    · exact Image.zero_row 1 _ _ here
    · cases hi
  | .tuple ts ns => by
    cases h : Values.dynamic ts with
    | false => exact Image.zero_static (τ := .tuple ts ns) h
    | true =>
      simp only [Ty.image, Ty.zero, h, ↓reduceIte]
      exact Values.image_zero ts
  | .vector a n pos => by
    cases h : a.dynamic with
    | false => exact Image.zero_static (τ := .vector a n pos) h
    | true =>
      simp only [Ty.image, Ty.zero, h, ↓reduceIte]
      rintro t w ⟨i, hi, u, _, cell⟩
      rw [List.getElem_replicate] at cell
      exact a.image_zero _ _ cell
  | .sum ts ns label => by
    cases h : Values.dynamic ts with
    | false => exact Image.zero_static (τ := .sum ts ns label) h
    | true =>
      simp only [Ty.image, Ty.zero, h, ↓reduceIte, Choice.spread_zero, Choice.index_zero,
        Limbs.ofNat_zero]
      exact (Image.zero_row _).pair _ (Values.image_zero ts)
  | .uint _ | .int _ | .fixed _ | .wide _ | .bool | .address => Image.zero_static rfl

theorem Values.image_zero : (ts : List Ty) → (Values.image ts (Values.zero ts)).Zero
  | [] => Image.zero_row 0
  | t :: ts => t.image_zero.pair _ (Values.image_zero ts)
end

namespace Compile.Sim

theorem read_zeros {st : State} (empty : ∀ r loc, st.region r loc = 0)
    (r : Region) (name : String) (path : List Step) (τ : Ty) :
    st.read r name path τ = τ.zero := by
  apply τ.decodeAt_encode _ (τ.fits_of_storage _ τ.storageFits_zero)
  rw [Ty.encode_zero]
  intro i hi
  simp only [empty, List.getElem_replicate]

/-- Zero source storage is canonical for every type. -/
theorem canonical_zeros (l : Layout) (st : State) (empty : ∀ r loc, st.region r loc = 0) :
    Canonical l st := by
  intro p _ path τ _
  rw [read_zeros empty]
  refine ⟨τ.storageFits_zero, fun static => ?_⟩
  have none : stored st p.decl.region p.decl.name path τ.size = τ.encode τ.zero := by
    rw [Ty.encode_zero τ]
    simp only [stored, empty]
    exact List.ext_getElem (by simp) fun i _ _ => by simp
  rw [none]
  simp [Ty.valid, Ty.length_encode τ _ static, Ty.decode_encode τ _ (Ty.fits_of_static τ _ static)]

/-- All-zero regions represent the initial state, without a hash assumption. -/
theorem kept_zeros (l : Layout) (used : Slot.Footprint) {st : State} {m : Ir.Machine}
    (empty : ∀ r loc, st.region r loc = 0) (zero : ∀ r slot, region m r slot = 0) :
    Kept l used st m := by
  intro p _ path τ _ t w cell _
  rw [read_zeros empty] at cell
  exact (zero _ _).trans (τ.image_zero _ _ cell).symm

end Compile.Sim
end Omegyu
