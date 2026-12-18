import Omegyu.Compile.Law.Codec.Read
import Omegyu.Compile.Law.Codec.LayRead

/-!
# ABI layouts in memory and the static decoder

`memoryModel`: memory from an address as a source of the codec, where it
holds the words read and no word read is guarded.  `Holds`: memory holds
bytes from an address; its words are then their words (`loadWord_holds`).
`componentsOk_memory`: the law of the creation code's reading of static
constructor arguments it copied to memory from `0`, in the shape of
`Setting.DecodeOk` with `Setting.RunsOn` for the memory.

`read_lay_memory` relates a payload at any base to `Values.read` for all
types. Moving the bytes in `Holds` one word forward in isolation breaks
`loadWord_holds`, which supplies the word agreement for this law.

Mutation the proof rejects, on 2026-12-13, made to a copy of `memory` with
the proofs' text unchanged (the copy unchanged passes):

| Change | Rejected by |
|---|---|
| each word read 32 bytes on (`.mload v (plus offset 32)`) | `memoryModel` |
-/

namespace Omegyu.Compile.Codec

open LowerM Sim

/-- Memory holds bytes from an address. -/
def Holds (M : Ir.Memory) (lo : Nat) (data : ByteArray) : Prop :=
  ∀ i (lt : i < data.size), M (lo + i) = data[i]

/-- A copy into memory at any base holds the bytes written there. -/
theorem holds_write (M : Ir.Memory) (p : Nat) (data : ByteArray) :
    Holds (M.write p data) p data := by
  intro i lt
  simp only [Ir.Memory.write, Nat.le_add_right, Nat.add_lt_add_iff_left, lt, and_self,
    ↓reduceIte, Nat.add_sub_cancel_left]
  simp [Array.getD_eq_getD_getElem?, lt]
  rfl

/-- A word of memory that holds bytes is their word there. -/
theorem loadWord_holds {M : Ir.Memory} {lo : Nat} {data : ByteArray} (holds : Holds M lo data)
    {a : Nat} (within : a + 32 ≤ data.size) : M.loadWord (lo + a) = dataWord data a := by
  have bytes : M.read (lo + a) 32 = ByteArray.slicePadded data a 32 := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [toList_slicePadded]
    apply List.ext_getElem (by simp [Ir.Memory.read])
    intro i h₁ h₂
    simp only [Ir.Memory.read, Array.toList_ofFn, List.getElem_ofFn, List.getElem_map,
      List.getElem_range]
    simp only [List.length_map, List.length_range] at h₂
    rw [Nat.add_assoc, holds (a + i) (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega)]
    simp only [Option.getD_some, Array.getElem_toList]
    rfl
  rw [Ir.Memory.loadWord, dataWord, bytes]

/-- A constructor payload or external reply in memory has the layout of
the original bytes. Neither trailing bytes nor memory after the payload
have to be zero. -/
theorem read_lay_memory {M : Ir.Memory} {base : Nat} {data : ByteArray}
    (holds : Holds M base data) (size : data.size < 2 ^ 256) (τs : List Ty)
    (small : Values.small τs = true) (vs : Values τs) :
    Values.read τs data 0 = some vs ↔
      LayAll M.loadWord (base + data.size) (data.size / 32) base τs vs 0
        (32 * Values.headSize τs) := by
  simpa using read_lay τs small data 0 (Nat.zero_le _) size M.loadWord base
    (base + data.size) rfl (fun i fits => by
      rw [Nat.zero_add]; exact loadWord_holds holds (by omega)) vs

/-- Memory from `start` up to `stop` as a source: from where `stop` is
`hi`, below `2 ^ 64`, and memory holds the word `W a` at each address `a`
from `lo` whose word ends by `hi`, none of them guarded. -/
def memoryModel (c : Ir.Context) (start stop : Ir.Expr) (W : Nat → U256) (lo hi n : Nat)
    (reads : Sim.Reads n [stop]) : Model c (memory start stop) where
  W := W
  start := lo
  stop := hi
  inv s m := stop.eval c s.vars = BitVec.ofNat 256 hi ∧ hi < 2 ^ 64 ∧
    ∀ a, lo ≤ a → a + 32 ≤ hi → Ir.Cells.hit c.cells a 32 = false ∧ m.memory.loadWord a = W a
  vars := n
  stable := (Stable.eval reads _).and fun _ _ _ _ _ h => h
  fits _ _ h := h.2.1
  stopEval _ _ h := h.1
  stopReads := reads
  word := by
    intro offset a use g pre post vars stable' readsOffset eval cont
    refine Sat.bind (Sat.freshVar' ?_)
    have le : g.Le { g with nextVar := g.nextVar + 1 } :=
      ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
    refine Sat.bind ((cont (.var g.nextVar) _ le (Reads.var (Nat.lt_succ_self _))).mono
      fun k g₂ does => Sat.pure' ?_)
    intro s m h
    have ⟨⟨_, small, held⟩, at_, low, high⟩ := eval s m h
    have toNat : (offset.eval c s.vars).toNat = a := by
      rw [at_, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    simp only [Ir.Code.run, toNat, (held a low high).1, Bool.false_eq_true, ↓reduceIte]
    refine does _ m ⟨stable' s m _ _ (Nat.le_refl _) h, ?_⟩
    simp only [Ir.Expr.eval, Ir.Vars.set, ↓reduceIte]
    exact (held a low high).2

/-- No access of a word below guarded cells' start touches them. -/
theorem hit_below {cells : Option Ir.Cells} {lo a : Nat}
    (guard : ∀ g, cells = some g → lo ≤ g.lo) (below : a + 32 ≤ lo) :
    Ir.Cells.hit cells a 32 = false := by
  cases cells with
  | none => rfl
  | some g =>
    have := guard g rfl
    simp only [Ir.Cells.hit, decide_eq_false_iff_not, Nat.not_lt]
    omega

theorem dataWord_extract (b : ByteArray) (n a : Nat) (within : a + 32 ≤ n) :
    dataWord (b.extract 0 n) a = dataWord b a := by
  have bytes : ByteArray.slicePadded (b.extract 0 n) a 32 = ByteArray.slicePadded b a 32 := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [toList_slicePadded, toList_slicePadded]
    apply List.map_congr_left
    intro i mem
    simp only [List.mem_range] at mem
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      List.drop_zero, List.getElem?_take, Nat.sub_zero, show a + i < n by omega, ↓reduceIte]
  rw [dataWord, dataWord, bytes]

/-- Static values read from data are read from its first bytes. -/
theorem read_extract (τs : List Ty) (static : Values.dynamic τs = false) (data : ByteArray)
    (n : Nat) (long : 32 * Values.size τs ≤ n) (within : n ≤ data.size)
    (small : 32 * Values.size τs < 2 ^ 256) :
    Values.read τs (data.extract 0 n) 0 = Values.read τs data 0 := by
  have size : (data.extract 0 n).size = n := by simp [ByteArray.size_extract]; omega
  have same : wordsFrom (dataWord (data.extract 0 n)) 0 (Values.size τs) =
      wordsFrom (dataWord data) 0 (Values.size τs) := by
    apply List.map_congr_left
    intro k mem
    simp only [List.mem_range] at mem
    exact dataWord_extract data n _ (by omega)
  apply Option.ext
  intro vs
  rw [read_static τs static _ 0 (Nat.zero_le _) small vs,
    read_static τs static data 0 (Nat.zero_le _) small vs, size, same]
  constructor
  · exact fun ⟨_, eq⟩ => ⟨by omega, eq⟩
  · exact fun ⟨_, eq⟩ => ⟨by omega, eq⟩

/-- What the source does with the values read from data at an offset: `R`
of them, or refuses (`Setting.withRead` at the offset 4). -/
def readOr {α : Type} (τs : List Ty) (data : ByteArray) (o : Nat)
    (R : Values τs → Except Failure α) : Except Failure α :=
  match Values.read τs data o with
  | some vs => R vs
  | none => .error .refused

/-- The law of reading static values that memory holds from `0`, as the
creation code reads the constructor arguments it copied there, after
reserving their words as scratch memory: the code reverts without data when
`Values.read` refuses the data, and otherwise goes on with the words of the
values read, each a source variable's. -/
theorem componentsOk_memory (S : Setting) (τs : List Ty) (static : Values.dynamic τs = false)
    (data : ByteArray) (long : 32 * Values.size τs ≤ data.size) (Γ : Pairs Ty.denote Words)
    (g : Lowering)
    (use : List (List Ir.Expr) → LowerM Ir.Code) (P : Values τs → State → Prop)
    (R : Values τs → State → Except Failure (S.β × State))
    (reserved : 32 * Values.size τs ≤ g.scratch) (below : Below Γ g.nextVar)
    (cont : ∀ Γ' each vs g₁, (∀ q ∈ Γ, q ∈ Γ') → g.Le g₁ → Below Γ' g₁.nextVar →
      Each Γ' τs each vs → Sat (use each) g₁ fun code g₂ =>
        S.RunsOn (fun m => Holds m.memory 0 data) Γ' g₂.scratch code (P vs) (R vs)) :
    Sat (components (memory (lit 0) (lit (32 * Values.size τs))) (lit 0) τs 0
        (lit (32 * Values.size τs)) use) g fun code g' =>
      S.RunsOn (fun m => Holds m.memory 0 data) Γ g'.scratch code
        (fun st => ∀ vs, Values.read τs data 0 = some vs → P vs st)
        fun st => readOr τs data 0 (R · st) := by
  by_cases fits : 32 * Values.size τs < 2 ^ 64
  case neg =>
    cases τs with
    | nil => simp [Values.size] at fits
    | cons τ τs => exact components_refused (by simpa using fits)
  let H := Values.size τs
  let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    (Sim.Env S.c Γ s.vars m S.floor ∧ Heap S.c S.lo m ∧ Sim.World S.l S.used S.models st m ∧
      (∀ vs, Values.read τs data 0 = some vs → P vs st) ∧ S.Active s.joins s.next m ∧
      Holds m.memory 0 data) ∧ 32 * H ≤ S.lo
  let post (st : State) (g' : Lowering) (o : Ir.Outcome) : Prop :=
    g'.scratch ≤ S.lo → Final S.ok o (readOr τs data 0 (R · st))
  have stable (st : State) : Stable g.nextVar (pre st) :=
    fun s m v w le ⟨⟨env, rest⟩, low⟩ => ⟨⟨env.set below le w, rest⟩, low⟩
  have each (st : State) : Sat (components (memory (lit 0) (lit (32 * H))) (lit 0) τs 0
      (lit (32 * H)) use) g fun code g' => Does S.c code (pre st) (post st g') := by
    refine components_does (memoryModel S.c (lit 0) (lit (32 * H)) (dataWord data) 0 (32 * H) 0
      (Reads.lit _)) τs static (lit 0) 0 0 (lit (32 * H)) use g (pre st) (Nat.zero_le _)
      (stable st) (Reads.lit 0) (fun s m h => ⟨⟨rfl, by omega, fun a _ end_ =>
        ⟨hit_below S.guard (by omega),
          by simpa using loadWord_holds h.1.2.2.2.2.2 (a := a) (by omega)⟩⟩,
        rfl, Nat.le_refl _, by show 0 + 0 + 32 * H ≤ 32 * H; omega⟩) ?_ ?_
    · intro ⟨s, m, h⟩ no g' _
      have none : Values.read τs data 0 = none := by
        cases found : Values.read τs data 0 with
        | none => rfl
        | some vs =>
          have := (read_static τs static data 0 (Nat.zero_le _) (by omega) vs).mp found
          exact absurd ⟨vs, this.2⟩ no
      show Final S.ok _ (readOr τs data 0 (R · st))
      unfold readOr
      rw [none]
      exact .inr rfl
    · intro ess g₁ le₁ readsEss lenEss small
      have below' (vs : Values τs) : Below (pairsOf τs ess vs ++ Γ) g₁.nextVar := by
        intro p mem
        rcases List.mem_append.mp mem with mem | mem
        · exact below_pairsOf τs ess vs readsEss p mem
        · exact (below p mem).mono le₁.vars
      have runs (vs : Values τs) := cont (pairsOf τs ess vs ++ Γ) ess vs g₁
        (fun q mem => List.mem_append_right _ mem) le₁ (below' vs)
        (each_pairsOf τs ess vs lenEss fun p mem => List.mem_append_left _ mem)
      cases found : Values.read τs data 0 with
      | none =>
        refine (runs (Values.zero τs)).mono fun k g₂ _ s m ⟨_, vs, hvs, _⟩ => ?_
        have := (read_static τs static data 0 (Nat.zero_le _) (by omega) vs).mpr
          ⟨by omega, hvs⟩
        rw [found] at this
        cases this
      | some vs₀ =>
        refine (runs vs₀).mono fun k g₂ run s m
          ⟨⟨⟨env, heap, world, p, scope, holds⟩, _⟩, vs, hvs, henc⟩ scratch => ?_
        have read := (read_static τs static data 0 (Nat.zero_le _) (by omega) vs).mpr
          ⟨by omega, hvs⟩
        rw [found, Option.some.injEq] at read
        subst read
        show Final S.ok _ (readOr τs data 0 (R · st))
        unfold readOr
        rw [found]
        refine run scratch s st m ?_ heap world (p vs₀ found) scope holds
        intro q mem
        rcases List.mem_append.mp mem with mem | mem
        · exact env_pairsOf τs static small ess vs₀ henc q mem
        · exact env q mem
  refine Sat.le ((Sat.forall (default : State) each).mono fun code g' does le scratch s st m
    env heap world p scope holds => does st s m
      ⟨⟨env, heap, world, p, scope, holds⟩, by have := le.scratch; omega⟩ scratch)

end Omegyu.Compile.Codec
