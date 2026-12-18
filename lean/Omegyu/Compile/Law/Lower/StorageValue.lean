import Omegyu.Compile.Law.Lower.StoreString
import Omegyu.Compile.Law.Lower.LoadString

/-!
# Lowering a value at a physical storage address

A reader preserves live values and returns the leaves of the stored
value. A writer installs its storage image without changing any other
slot. The contracts here make sense at arbitrary offsets, including
inside a larger stored value.
-/

namespace Omegyu.Compile.Sim

open LowerM
open Codec (Does Stable)
open StorageHeader (Saved)

structure Fetched (S : Setting) (τ : Ty) (x : τ.denote)
    (m : Ir.Machine) (words : List U256) (m' : Ir.Machine) : Prop where
  fresh : Leaves m'.memory m.heap m'.heap τ x words
  low : S.floor ≤ m.heap
  le : m.heap ≤ m'.heap
  agree : ∀ i, S.floor ≤ i → i < m.heap → m.memory i = m'.memory i
  heap : Heap S.c S.lo m'
  rest : m' = {m with memory := m'.memory, heap := m'.heap}

namespace Fetched

variable {S : Setting} {τ : Ty} {x : τ.denote} {m m' : Ir.Machine} {ws : List U256}

theorem leaves (h : Fetched S τ x m ws m') : Leaves m'.memory S.floor m'.heap τ x ws :=
  Codec.Leaves.lower h.low _ _ _ h.fresh

theorem keep (h : Fetched S τ x m ws m') : Retains S.floor m m' :=
  Codec.Leaves.grow h.agree h.le h.heap.high

end Fetched

def Fetches (τ : Ty) : Prop :=
  ∀ (S : Setting) (r : Region) (base : U256) (x : τ.denote) (slot : Ir.Expr)
    (i : Nat) (use : Use) (g : Lowering) (pre : Ir.Scope → Ir.Machine → Prop)
    (post : Lowering → Ir.Outcome → Prop),
    Reads g.nextVar [slot] → Stable g.nextVar pre →
    (∀ s m, pre s m → slot.eval S.c s.vars + BitVec.ofNat 256 i = base ∧
      Heap S.c S.lo m ∧ 32 ≤ S.lo ∧ τ.StorageFits x ∧ (τ.image x).Installed r base m) →
    (∀ g', Sim.AllowsLimit (post g')) →
    (∀ ws g₁, g.Le g₁ → Reads g₁.nextVar ws → Sat (use ws) g₁ fun code g₂ =>
      ∀ g', g₂.Le g' → Does S.c code (fun s m => ∃ m₀, pre s m₀ ∧
        Fetched S τ x m₀ (ws.map (·.eval S.c s.vars)) m) (post g')) →
    Sat (loadValue r slot τ i use) g fun code g' => Does S.c code pre (post g')

def Saves (τ : Ty) : Prop :=
  ∀ (S : Setting) (r : Region) (base : U256) (x : τ.denote) (slot : Ir.Expr)
    (i : Nat) (ws : List Ir.Expr) (rest : LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop) (post : Lowering → Ir.Outcome → Prop),
    Reads g.nextVar [slot] → Reads g.nextVar ws → Stable g.nextVar pre →
    (∀ s m, pre s m → slot.eval S.c s.vars + BitVec.ofNat 256 i = base ∧
      Heap S.c S.lo m ∧ 32 ≤ S.lo ∧ Rep S.c s.vars m S.floor τ x ws ∧
      (τ.image x).Separated base) →
    (∀ g₁, g.Le g₁ → Sat rest g₁ fun code g₂ => ∀ g', g₂.Le g' →
      Does S.c code (fun s m => ∃ m₀, pre s m₀ ∧ Saved S r base (τ.image x) m₀ m) (post g')) →
    Sat (storeValue r slot τ i ws rest) g fun code g' => Does S.c code pre (post g')

theorem fetch_words {τ : Ty} (st : τ.dynamic = false) (tags : τ.tagsFit = true)
    (load : ∀ r slot i use, loadValue r slot τ i use = loadWordsAt r slot i τ.size use) :
    Fetches τ := by
  intro S r base x slot i use g pre post rs stable input _ cont
  rw [load]
  refine loadWordsAt_sat τ.size i g use fun g₁ le₁ grew => ?_
  have reads : Reads g₁.nextVar ((List.range' g.nextVar τ.size).map .var) := by
    rw [grew]
    exact reads_range _ _
  refine (cont _ _ le₁ reads).mono fun code g₂ run => ?_
  intro s m hp
  obtain ⟨key, heap, _, _, installed⟩ := input _ _ hp
  rw [τ.image_static x st] at installed
  rw [run_sloads S.c r slot code i _ s m (fun v inn u free =>
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (rs _ List.mem_cons_self _ free)
      (List.mem_range'_1.mp inn).1)), List.length_range']
  have words : regionWords m r (slot.eval S.c s.vars) i τ.size = τ.encode x := by
    apply List.ext_getElem (by simp [regionWords, Ty.length_encode τ x st])
    intro j _ hj
    simp only [regionWords, List.getElem_map, List.getElem_range, BitVec.ofNat_add,
      ← BitVec.add_assoc, key]
    exact installed ([], j) _ ⟨rfl, List.getElem?_eq_getElem hj⟩
  rw [words]
  refine run g₂ (.refl _) _ m ⟨m, stable.bind _ _ hp _ _
    (fun v inn => (List.mem_range'_1.mp inn).1), ?_, heap.top.low, Nat.le_refl _,
      fun _ _ _ => rfl, heap, rfl⟩
  simp only [List.map_map]
  change Leaves m.memory m.heap m.heap τ x ((List.range' g.nextVar τ.size).map
    (s.vars.bind (List.range' g.nextVar τ.size) (τ.encode x)))
  rw [map_bound _ List.nodup_range' (by simp [Ty.length_encode _ _ st])]
  exact Codec.leaves_encode τ st tags x

theorem putAll_offset (r : Region) (base : U256) (i : Nat) :
    ∀ (ws : List U256) (m : Ir.Machine) (j : Nat), putAll m r base (i + j) ws =
      putAll m r (base + BitVec.ofNat 256 i) j ws
  | [], _, _ => rfl
  | w :: ws, m, j => by
    simp only [putAll, Nat.add_assoc, putAll_offset r base i ws, BitVec.ofNat_add,
      BitVec.add_assoc]

theorem save_words {τ : Ty} (st : τ.dynamic = false)
    (store : ∀ r slot i ws rest, ∃ vs, storeValue r slot τ i ws rest =
      storeWordsAt r slot i vs rest ∧ (ws.length = τ.size → vs = ws)) : Saves τ := by
  intro S r base x slot i ws rest g pre post _ _ _ input cont
  obtain ⟨vs, eq, same⟩ := store r slot i ws rest
  rw [eq]
  refine storeWordsAt_sat i vs _ ((cont g (.refl _)).mono fun code g' run => ?_)
  intro s m hp
  obtain ⟨key, _, _, rep, sep⟩ := input _ _ hp
  rw [τ.image_static x st] at sep
  have len : ws.length = τ.size := (List.length_map _).symm.trans (Leaves.length τ x _ rep)
  rw [same len, run_sstores, Codec.encode_of_leaves τ st x _ rep]
  erw [putAll_offset r (slot.eval S.c s.vars) i (τ.encode x) m 0, key]
  have keeps := putAll_keeps r base m 0 (τ.encode x)
  refine run g' (.refl _) _ _ ⟨m, hp, ?_, keeps.2.1, fun j _ => congrFun keeps.1.symm j⟩
  rw [τ.image_static x st]
  exact writes_row sep m

end Omegyu.Compile.Sim
