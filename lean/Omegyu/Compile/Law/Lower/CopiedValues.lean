import Omegyu.Compile.Law.Codec.DecodeMemory

/-!
# Decoding copied ABI input

Both constructor arguments and external replies need a fresh buffer for
dynamic values. The source determines how to measure and copy the bytes.
Allocation, protection of live values and decoding are shared.

Mutations on an isolated copy. The unmodified control passed.

| Change | Rejected by |
|---|---|
| Use zero for the return size or subtract an extra byte for the code suffix | `Supplied.measure` |
| Start either copy a byte late | `Supplied.copy` |
| Allocate the raw size, round the copy size or decode to the rounded end | `copiedValues_does` |
-/

namespace Omegyu.Compile.Sim

open LowerM Codec

/-- An in-bounds copy is a prefix of the suffix starting at the source. -/
theorem padded_prefix (bytes : ByteArray) (start n : Nat) (within : start + n ≤ bytes.size) :
    Ir.padded bytes start n = (bytes.extract start bytes.size).extract 0 n := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [Codec.toList_padded]
  simp only [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.drop_zero]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop,
      Array.length_toList, ByteArray.size_data]
    omega
  · intro i h₁ h₂
    have hi : i < n := by simpa using h₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop,
      List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp only [Array.length_toList, ByteArray.size_data]; omega)]
    rfl

/-- The size expression in the dynamic branch is the actual suffix length. -/
theorem ctorSize_eval (c : Ir.Context) (ρ : Ir.Vars) (within : c.codeEnd ≤ c.code.size)
    (small : c.code.size < 2 ^ 64) :
    (Ir.Expr.bin .sub (.env .codesize) (.env .codeEnd)).eval c ρ =
      BitVec.ofNat 256 (ctorArgs c).size := by
  change BitVec.ofNat 256 c.code.size - BitVec.ofNat 256 c.codeEnd = _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by
    rw [BitVec.le_def, toNat_lit (by omega), toNat_lit (by omega)]; exact within)]
  simp only [ctorArgs, ByteArray.size_extract, Nat.min_self]
  rw [toNat_lit (by omega), toNat_lit (by omega), toNat_lit (by omega)]

/-- The bytes are available and the corresponding size fits the heap model. -/
def Supplied (source : CopySource) (c : Ir.Context) (m : Ir.Machine) (data : ByteArray) : Prop :=
  match source with
  | .constructorArgs => c.codeEnd ≤ c.code.size ∧ c.code.size < 2 ^ 64 ∧ data = ctorArgs c
  | .returnData => data.size < 2 ^ 64 ∧ m.returned = data

namespace Supplied

variable {source : CopySource} {c : Ir.Context} {m m' : Ir.Machine} {data : ByteArray}

theorem grow (h : Supplied source c m data) (grown : Grown m m') : Supplied source c m' data := by
  rw [grown.rest]
  cases source <;> exact h

theorem size (h : Supplied source c m data) : data.size < 2 ^ 64 := by
  cases source with
  | constructorArgs =>
    obtain ⟨_, small, rfl⟩ := h
    simp only [ctorArgs, ByteArray.size_extract]
    omega
  | returnData => exact h.1

theorem measure (h : Supplied source c m data) (s : Ir.Scope) (v : Ir.Var) (k : Ir.Code) :
    (source.measure v k).run c s m =
      k.run c { s with vars := s.vars.set v (BitVec.ofNat 256 data.size) } m := by
  cases source with
  | constructorArgs =>
    obtain ⟨within, small, rfl⟩ := h
    simp only [CopySource.measure, Ir.Code.run, ctorSize_eval c s.vars within small]
  | returnData => simp only [CopySource.measure, Ir.Code.run, h.2]

theorem copy (h : Supplied source c m data) (s : Ir.Scope) (p size : Ir.Expr) (k : Ir.Code)
    {base : Nat} (ptr : p.eval c s.vars = BitVec.ofNat 256 base) (low : base < 2 ^ 64)
    (clear : ∀ cl, c.cells = some cl → cl.hi ≤ base)
    (len : size.eval c s.vars = BitVec.ofNat 256 data.size) :
    (source.copy p size k).run c s m =
      k.run c s { m with memory := m.memory.write base data } := by
  have n := h.size
  cases source with
  | constructorArgs =>
    obtain ⟨within, small, rfl⟩ := h
    have padded : Ir.padded c.code c.codeEnd (ctorArgs c).size = ctorArgs c := by
      rw [padded_prefix c.code c.codeEnd _ (by simp only [ctorArgs, ByteArray.size_extract]; omega)]
      exact ByteArray.extract_zero_size
    have src : (Ir.Expr.env .codeEnd).eval c s.vars = BitVec.ofNat 256 c.codeEnd := rfl
    simp only [CopySource.copy, Ir.Code.run, ptr, len, src,
      toNat_lit (show (ctorArgs c).size < 2 ^ 256 by omega), toNat_lit (show base < 2 ^ 256 by omega),
      toNat_lit (show c.codeEnd < 2 ^ 256 by omega), hit_above clear, Bool.false_eq_true,
      ↓reduceIte, padded]
  | returnData =>
    have padded : Ir.padded data 0 data.size = data := by
      rw [padded_prefix data 0 _ (by omega), ByteArray.extract_zero_size, ByteArray.extract_zero_size]
    have zero : ((lit 0).eval c s.vars).toNat = 0 := rfl
    simp only [CopySource.copy, Ir.Code.run, h.2, ptr, len, zero,
      toNat_lit (show data.size < 2 ^ 256 by omega), toNat_lit (show base < 2 ^ 256 by omega),
      Nat.zero_add, gt_iff_lt, Nat.lt_irrefl, hit_above clear, Bool.false_eq_true, ↓reduceIte, padded]

end Supplied

/-- The copied bytes are decoded in their own buffer above all live values. -/
theorem copiedValues_does {c : Ir.Context} {post : Lowering → Ir.Outcome → Prop}
    (source : CopySource) (data : ByteArray) (τs : List Ty) (lo : Nat)
    (use : List (List Ir.Expr) → LowerM Ir.Code) (g : Lowering)
    (pre : Ir.Scope → Ir.Machine → Prop) (stable : Stable g.nextVar pre) (grows : GrowStable pre)
    (eval : ∀ s m, pre s m → Supplied source c m data ∧ Heap c lo m)
    (bad : (∃ s m, pre s m) → Values.read τs data 0 = none →
      ∀ g', post g' (.reverted .empty))
    (oom : ∀ g', Sim.AllowsLimit (post g'))
    (cont : ∀ ess g₁, g.Le g₁ → (∀ es ∈ ess, Sim.Reads g₁.nextVar es) → ess.length = τs.length →
      Sat (use ess) g₁ fun k g₂ => Does c k (fun s m => pre s m ∧
        ∃ vs, Values.read τs data 0 = some vs ∧
          Sim.Env c (pairsOf τs ess vs) s.vars m lo) (post g₂)) :
    Sat (copiedValues source τs use) g fun code g' => Does c code pre (post g') := by
  let n := data.size
  let size := Ir.Expr.var g.nextVar
  let g₀ := { g with nextVar := g.nextVar + 1 }
  have le₀ : g.Le g₀ := ⟨Nat.le_succ _, Nat.le_refl _, Nat.le_refl _, rfl⟩
  have rs : Sim.Reads g₀.nextVar [size] := Sim.Reads.var (Nat.lt_succ_self _)
  let sized (s : Ir.Scope) m := pre s m ∧ size.eval c s.vars = BitVec.ofNat 256 n
  have stable₀ : Stable g₀.nextVar sized := Stable.var (stable.mono le₀.vars) rs _
  have bound {s m} (hp : pre s m) : n < 2 ^ 64 := (eval s m hp).1.size
  unfold copiedValues
  refine Sat.bind (Sat.freshVar' (Sat.bind ((allocate_does (c := c) (post := post)
    (ceil32 size) (32 * chunks n) lo _ g₀ sized stable₀ (Codec.Reads.ceil rs)
    (fun s m hp => ?_) (fun _ _ _ exceeds g => oom g _ exceeds) (fun p g₁ le₁ rp => ?_)).mono
      fun _ _ does => Sat.pure' ?_)))
  · exact ⟨ceil32_eval c s.vars size n hp.2 (by have := bound hp.1; omega), by omega,
      by have := bound hp.1; unfold chunks; omega, (eval s m hp.1).2⟩
  · have rsize := rs.mono le₁.vars
    let copied (P : Nat) (s : Ir.Scope) (m : Ir.Machine) :=
      sized s m ∧ lo ≤ P ∧ (∀ cl, c.cells = some cl → cl.hi ≤ P) ∧
        p.eval c s.vars = BitVec.ofNat 256 P ∧ Heap c (P + n) m ∧ Holds m.memory P data
    have stable₁ (P : Nat) : Stable g₁.nextVar (copied P) :=
      fun s m v w hv ⟨hp, low, clear, ptr, rest⟩ =>
        ⟨stable₀.mono le₁.vars s m v w hv hp, low, clear, Stable.eval rp _ s m v w hv ptr, rest⟩
    refine Sat.bind ((Sat.forall (ι := Nat) 0 fun P => named_does (c := c) (post := post)
      (stable₁ P) (Codec.Reads.bin.mpr ⟨rp, rsize⟩) fun stop g₂ le₂ rz => ?_).mono
        fun body _ each => Sat.pure' ?_)
    · let ready := fun (s : Ir.Scope) m => copied P s m ∧
        stop.eval c s.vars = (Ir.Expr.bin .add p size).eval c s.vars
      have re : Sim.Reads g₂.nextVar [.bin .add p size] :=
        Codec.Reads.bin.mpr ⟨rp.mono le₂.vars, rsize.mono le₂.vars⟩
      have stable₂ : Stable g₂.nextVar ready := by
        rintro s m v w hv ⟨hp, eq⟩
        exact ⟨(stable₁ P).mono le₂.vars s m v w hv hp,
          (Stable.eval rz _ s m v w hv eq).trans (Stable.eval re _ s m v w hv rfl).symm⟩
      have grow₂ : GrowStable ready := by
        rintro s m m' ⟨⟨⟨hp, len⟩, low, clear, ptr, heap, held⟩, eq⟩ grown
        refine ⟨⟨⟨grows s m m' hp grown, len⟩, low, clear, ptr, Heap.grow heap grown,
          fun i lt => ?_⟩, eq⟩
        exact (grown.agree _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt P) heap.low)).symm.trans
          (held i lt)
      refine decode_memory τs data P p stop use g₂ ready stable₂ grow₂ (rp.mono le₂.vars) rz
        (fun s m h => ?_) (fun ⟨s, m, h⟩ => bad ⟨s, m, h.1.1.1⟩) oom ?_
      · obtain ⟨⟨⟨_, len⟩, _, clear, ptr, heap, held⟩, eq⟩ := h
        refine ⟨ptr, ?_, held, heap, clear⟩
        rw [eq]
        change p.eval c s.vars + size.eval c s.vars = _
        rw [ptr, len, ← BitVec.ofNat_add]
      · intro ess g₃ le₃ reads length
        exact (cont ess g₃ (le₀.trans (le₁.trans (le₂.trans le₃))) reads length).mono
          fun _ _ does => does.weaken fun _ _ ⟨h, vs, read, env⟩ =>
            ⟨h.1.1.1, vs, read, fun q mem => Leaves.lower h.1.2.1 _ _ _ (env q mem)⟩
    · rintro s m ⟨m₀, ⟨hp, len⟩, heap, grown, _, ptr, top⟩
      have supplied := (eval s m₀ hp).1.grow grown
      rw [supplied.copy s _ _ _ ptr heap.high heap.guarded len]
      refine each m₀.heap _ _ ⟨⟨grows _ _ _ hp (grown.store ?_), len⟩, heap.low, heap.guarded,
        ptr, ⟨?_, grown.high, (Heap.grow heap grown).guarded⟩, holds_write _ _ _⟩
      · exact fun i lt => Ir.Memory.write_apart _ (.inl lt)
      · change m₀.heap + n ≤ m.heap
        unfold chunks at top
        omega
  · intro s m hp
    rw [(eval s m hp).1.measure]
    exact does _ _ ⟨stable _ _ _ _ (Nat.le_refl _) hp,
      by simp [size, Ir.Expr.eval, Ir.Vars.set, n]⟩

namespace Setting

variable {S : Setting}

/-- A handler sees the same decoded values as the source, with existing
variables preserved through the copy and subsequent allocations. -/
theorem copied_ok (source : CopySource) (data : ByteArray) (τs : List Ty)
    (Γ : Pairs Ty.denote Words) (g : Lowering) (use : List (List Ir.Expr) → LowerM Ir.Code)
    (P : Values τs → State → Prop) (R : Values τs → State → Except Failure (S.β × State))
    (below : Below Γ g.nextVar)
    (cont : ∀ Γ' each vs g₁, (∀ q ∈ Γ, q ∈ Γ') → g.Le g₁ → Below Γ' g₁.nextVar →
      Each Γ' τs each vs → Sat (use each) g₁ fun code g₂ =>
        S.Runs Γ' g₂.scratch code (P vs) (R vs)) :
    Sat (copiedValues source τs use) g fun code g' =>
      S.RunsOn (fun m => Supplied source S.c m data) Γ g'.scratch code
        (fun st => ∀ vs, Values.read τs data 0 = some vs → P vs st)
        fun st => Codec.readOr τs data 0 (R · st) := by
  let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) : Prop :=
    Supplied source S.c m data ∧ Heap S.c S.lo m ∧
    Env S.c Γ s.vars m S.floor ∧ World S.l S.used S.models st m ∧
    (∀ vs, Values.read τs data 0 = some vs → P vs st) ∧ S.Active s.joins s.next m
  let post (st : State) (g' : Lowering) (o : Ir.Outcome) : Prop :=
    g'.scratch ≤ S.lo → Final S.ok o (Codec.readOr τs data 0 (R · st))
  have stable (st : State) : Codec.Stable g.nextVar (pre st) :=
    fun s m v w le ⟨supplied, heap, env, rest⟩ =>
      ⟨supplied, heap, env.set below le w, rest⟩
  have grows (st : State) : Codec.GrowStable (pre st) :=
    fun s m m' ⟨supplied, heap, env, world, p, active⟩ grown =>
      ⟨supplied.grow grown, Codec.Heap.grow heap grown, Codec.Env.grow env grown,
        Codec.World.grow world grown, p, active.later (grown.retains _)⟩
  refine (Sat.forall (default : State) fun st =>
    copiedValues_does (c := S.c) (post := post st) source data τs S.floor use g
      (pre st) (stable st) (grows st) (fun _ _ h => ⟨h.1, Heap.top h.2.1⟩)
      (fun _ none _ _ => ?_) (fun _ _ exceeds _ => .inl exceeds) ?_).mono
    fun _ _ runs bound s st m env heap world p scope supplied =>
      runs st s m ⟨supplied, heap, env, world, p, scope⟩ bound
  · unfold Codec.readOr
    rw [none]
    exact .inr rfl
  · intro ess g₁ le reads len
    have below' (vs : Values τs) : Below (Codec.pairsOf τs ess vs ++ Γ) g₁.nextVar := by
      intro p mem
      rcases List.mem_append.mp mem with mem | mem
      · exact Codec.below_pairsOf τs ess vs reads p mem
      · exact (below p mem).mono le.vars
    refine (Sat.forall (Values.zero τs) fun vs => cont (Codec.pairsOf τs ess vs ++ Γ)
      ess vs g₁ (fun _ mem => List.mem_append_right _ mem) le (below' vs)
      (Codec.each_pairsOf τs ess vs len fun _ mem => List.mem_append_left _ mem)).mono ?_
    rintro _ _ runs s m ⟨⟨_, heap, env, world, p, scope⟩, vs, read, envVs⟩ bound
    show Final S.ok _ (Codec.readOr τs data 0 (R · st))
    unfold Codec.readOr
    rw [read]
    refine runs vs bound s st m ?_ heap world (p vs read) scope
    intro q mem
    exact (List.mem_append.mp mem).elim (envVs q) (env q)

end Setting
end Omegyu.Compile.Sim
