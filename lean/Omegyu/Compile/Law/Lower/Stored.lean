import Omegyu.Compile.Law.Lower.StoredKeys
import Omegyu.Compile.Law.Lower.StoredPlace
import Omegyu.Compile.Law.Lower.StoreArray
import Omegyu.Compile.Law.Lower.LoadArray
import Omegyu.Compile.Law.Lower.StorageVector

/-!
# Reads and writes of stored values

`loads_stored` and `stores_stored` relate a source read or write to the
physical slots of the value. Paths can pass through nested mappings,
product members, sum tags and alternatives, list lengths and elements
in persistent or transient storage.

Mutations checked on 2026-12-14 on isolated copies of the lowering
definitions and laws. The unmodified controls passed. The field laws
now cover static and dynamic members together.

| Change | Rejected by |
|---|---|
| Read the next field at offset one regardless of width | `StorageLaw.cons` |
| Write the next field at offset one regardless of width | `StorageLaw.cons` |
| Read alternatives from the tag slot or return the tag last | `StorageLaw.sum` |
| Write the tag into the alternatives or force a transient tag | `StorageLaw.sum` |
| Read with stride one or write all elements to the first slot | `StorageLaw.suffix_law` |
| Read a wide integer one limb short | the wide case of `storage_laws` |
| Omit `withStorageTags` on a read or a write | `loads_stored` or `stores_stored` |
| Let the read or write guard accept every type | the corresponding use of `storage_laws` |
| Accept oversized tags or skip nested checks | `Codec.leaves_encode`, `Codec.leavesAll_encode` |

On 2026-12-14 the four unmodified copies for text storage passed.
Each change below was checked separately against the unchanged proof.

| Change | Rejected by |
|---|---|
| Shift the short mask by two, lower the cutoff to 31, or omit the long flag | `StorageHeader.store` |
| Hash at offset 32, force persistent short writes, or repeat the first slot | `StorageHeader.store` |
| Use a five-bit mask, shift by seven, or test bit one instead of zero | `StorageHeader.load` |
| Force a transient header read or allocate the unrounded length | `StorageHeader.load` |
| Repeat the first destination word or start the payload at byte 64 | `StorageCopy.turn_ok` |
| Drop the jump arguments | `Codec.merge_does` |

The whole text reader also rejects a repeated destination. For that
change and the two loop changes in the array reader, unfolding the
emitter initially exhausted Lean's heartbeat budget. Keeping the proved
operations locally irreducible gave type mismatches at the applications
of the laws. The unchanged controls still passed.

Array storage mutations on 2026-12-14, checked individually on copies
of the reader, writer and slot computation. All three controls passed.

| Change | Rejected by |
|---|---|
| Copy one word per element or read the first slot each time | `StorageArray.fetch` |
| Write a zero count in memory or reserve an extra word | `StorageArray.fetch` |
| Copy one word per element or overwrite the first slot each time | `StorageArray.save` |
| Store a zero count or copy from the count word | `StorageArray.save` |
| Skip constant hashing or hash 64 bytes at runtime | `StorageArray.first_slot` |

For arrays of dynamic elements both unmodified copies passed on
2026-12-14. Each of the following changes, made separately to the
reader and the writer, broke `StorageArray.fetch` or `StorageArray.save`
at the application of the payload law.

* Use a storage stride of one or a memory stride of one word.
* Loop over words instead of elements.
* Start the nested value at offset one or force persistent storage.
-/

namespace Omegyu

namespace Compile.Sim

open LowerM

mutual
/-- Both directions follow the structure of a stored value, independently
of the region and the position of the value within its owner. -/
theorem storage_laws : (τ : Ty) → τ.tagsFit = true → StorageLaw τ
  | .bytes, _ => ⟨fetch_text (.inl rfl), save_text (.inl rfl)⟩
  | .string, _ => ⟨fetch_text (.inr rfl), save_text (.inr rfl)⟩
  | .array a, covered => by
    have elem := storage_laws a covered
    exact ⟨StorageArray.fetch elem.1 covered, StorageArray.save elem.2⟩
  | .tuple ts ns, covered => storage_members ts ns covered
  | .sum ts _ _, covered => by
    simp only [Ty.tagsFit, Bool.and_eq_true, decide_eq_true_eq] at covered
    exact StorageLaw.sum covered.1 (storage_members ts [] covered.2)
  | .vector a _ _, covered => StorageLaw.vector (storage_laws a covered)
  | .wide k, _ => StorageLaw.word rfl rfl (fun r slot => loadEach_word r slot (k + 2))
      (by intros; rfl)
  | .uint _, _ | .int _, _ | .fixed _, _ | .address, _ | .bool, _ =>
    StorageLaw.word rfl rfl loadWord_eq (by intros; rfl)
theorem storage_members : (ts : List Ty) → (ns : List String) → Values.tagsFit ts = true →
    StorageLaw (.tuple ts ns)
  | [], _, _ => StorageLaw.empty
  | t :: ts, _, covered => by
    simp only [Values.tagsFit, Bool.and_eq_true] at covered
    exact StorageLaw.cons (storage_laws t covered.1) (storage_members ts [] covered.2)
end

namespace Setting

variable {S : Setting} {ι : Operand}

/-- Reading an installed image yields the value at the source path. -/
theorem loadAt_ok {Γ : Pairs Ty.denote Words} {τ : Ty} (law : Fetches τ)
    {p : Placed} (mem : p ∈ S.l.placed) {way : List Step}
    (direct : p.decl.shape.Direct way τ)
    {e : Ir.Expr} (slot : ⟨.u256, p.slot keccakWords way 0, [e]⟩ ∈ Γ) {g : Lowering}
    (ready : S.Ready g) (below : Below Γ g.nextVar) {use : Use} {P : τ.denote → State → Prop}
    {K : τ.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (loadValue p.decl.region e τ 0 use) g fun code g' => S.Runs Γ g'.scratch code
      (fun st => Places S.l S.used p.decl.region p.decl.name way τ
        (st.read p.decl.region p.decl.name way τ) ∧ P (st.read p.decl.region p.decl.name way τ) st)
      fun st => K (st.read p.decl.region p.decl.name way τ) st := by
  let x (st : State) := st.read p.decl.region p.decl.name way τ
  let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) :=
    Env S.c Γ s.vars m S.floor ∧ Heap S.c S.lo m ∧ World S.l S.used S.models st m ∧
      Places S.l S.used p.decl.region p.decl.name way τ (x st) ∧ P (x st) st ∧
      S.Active s.joins s.next m ∧ 32 ≤ S.lo
  let post (st : State) (g' : Lowering) (o : Ir.Outcome) :=
    g'.scratch ≤ S.lo → Final S.ok o (K (x st) st)
  refine (sat_withLe (Sat.forall (default : State) fun st =>
    law S p.decl.region (p.slot keccakWords way 0) (x st) e 0 use g (pre st) (post st)
      (below _ slot) ?_ ?_ (fun _ _ exceeds _ => .inl exceeds) ?_)).mono fun _ _ ⟨le, run⟩ => ?_
  · rintro s m v w le ⟨env, rest⟩
    exact ⟨env.set below le w, rest⟩
  · rintro s m ⟨env, heap, world, places, _, _, room⟩
    refine ⟨?_, heap, room, (world.canonical p mem way τ direct).1,
      world.installed mem direct places⟩
    simpa using (env.word rfl slot).trans (wordOf_u256 _)
  · intro ws g₁ le₁ reads
    refine (ok ws g₁ le₁ reads).mono fun _ _ runs g' later => ?_
    rintro s m ⟨m₀, ⟨env, _, world, _, hold, scope, _⟩, got⟩ bound
    refine runs (x st) (Nat.le_trans later.scratch bound) _ st m
      ((got.keep.env env).cons got.leaves) got.heap ?_ hold (scope.later got.keep)
    rw [got.rest]
    exact world.machine rfl rfl rfl rfl rfl
  · intro bound s st m env heap world hold scope
    have room := Nat.le_trans ready.scratch (Nat.le_trans le.scratch bound)
    exact run st s m ⟨env, heap, world, hold.1, hold.2, scope, by omega⟩ bound

/-- Installing the image preserves the world relation after a source write. -/
theorem storeAt_ok {Γ : Pairs Ty.denote Words} {τ : Ty} (law : Saves τ)
    {p : Placed} (mem : p ∈ S.l.placed) {way : List Step}
    (direct : p.decl.shape.Direct way τ) (unique : ∀ τ', p.decl.shape.Reaches way τ' → τ' = τ)
    {e : Ir.Expr} (slot : ⟨.u256, p.slot keccakWords way 0, [e]⟩ ∈ Γ) {x : τ.denote}
    {ws : List Ir.Expr} (value : ⟨τ, x, ws⟩ ∈ Γ) {g : Lowering}
    (ready : S.Ready g) (below : Below Γ g.nextVar) {use : Use}
    {P : Ty.unit.denote → State → Prop}
    {K : Ty.unit.denote → State → Except Failure (S.β × State)} (ok : S.UseOk Γ g use P K) :
    Sat (storeValue p.decl.region e τ 0 ws (use [])) g fun code g' => S.Runs Γ g'.scratch code
      (fun st => Places S.l S.used p.decl.region p.decl.name way τ x ∧
        P () (st.write p.decl.region p.decl.name way τ x))
      fun st => K () (st.write p.decl.region p.decl.name way τ x) := by
  let after (st : State) := st.write p.decl.region p.decl.name way τ x
  let pre (st : State) (s : Ir.Scope) (m : Ir.Machine) :=
    Env S.c Γ s.vars m S.floor ∧ Heap S.c S.lo m ∧ World S.l S.used S.models st m ∧
      Places S.l S.used p.decl.region p.decl.name way τ x ∧ P () (after st) ∧
      S.Active s.joins s.next m ∧ 32 ≤ S.lo
  let post (st : State) (g' : Lowering) (o : Ir.Outcome) :=
    g'.scratch ≤ S.lo → Final S.ok o (K () (after st))
  refine (sat_withLe (Sat.forall (default : State) fun st =>
    law S p.decl.region (p.slot keccakWords way 0) x e 0 ws (use []) g (pre st) (post st)
      (below _ slot) (below _ value) ?_ ?_ ?_)).mono fun _ _ ⟨le, run⟩ => ?_
  · rintro s m v w le ⟨env, rest⟩
    exact ⟨env.set below le w, rest⟩
  · rintro s m ⟨env, heap, _, places, _, _, room⟩
    refine ⟨?_, heap, room, env _ value, places.separated S.separates mem direct⟩
    simpa using (env.word rfl slot).trans (wordOf_u256 _)
  · intro g₁ le₁
    refine (ok [] g₁ le₁ (fun _ h => by cases h)).mono fun _ _ runs g' later => ?_
    rintro s m ⟨m₀, ⟨env, heap, world, places, hold, scope, _⟩, saved⟩ bound
    have keep := Retains.scratch saved.same saved.top
    exact runs () (Nat.le_trans later.scratch bound) s (after st) m
      ((keep.env env).cons ((rep_flat (τ := Ty.unit) rfl () []).mpr rfl))
      (heap.machine saved.top)
      (world.store S.separates mem direct unique (Leaves.storageFits τ x _ (env _ value))
        places saved.written) hold (scope.later keep)
  · intro bound s st m env heap world hold scope
    have room := Nat.le_trans ready.scratch (Nat.le_trans le.scratch bound)
    exact run st s m ⟨env, heap, world, hold.1, hold.2, scope, by omega⟩ bound

/-- Reading a value through a storage route agrees with the source. -/
theorem loads_stored {Γ : Pairs Ty.denote Words} {τ : Ty} {r₁ : Ref Ty.denote (.value τ)}
    {r₂ : Ref Words (.value τ)} (rel : Ref.Related Γ r₁ r₂)
    (decl : r₁.rootDecl ∈ S.l.decls) (Γ' : Pairs Ty.denote Words)
    (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.load r₁) (.load r₂) tail := by
  intro g use P K ready below ok
  cases rel with
  | mk region name top relp =>
  rename_i p₁ p₂
  obtain ⟨base, mem⟩ := placed_of_decl decl
  simp only [stmt, withStorageTags]
  refine Sat.ite' (fun covered => ?_) (fun _ => Sat.throw')
  refine Sat.bind (rootSlot_sat (p := ⟨⟨name, region, top⟩, base⟩) ready mem ?_)
  refine (keys_route relp Γ' sub g _
    (fun way st => Places S.l S.used region name way τ (st.read region name way τ) ∧
      P (st.read region name way τ) st)
    (fun way st => K (st.read region name way τ) st) ready below ?_).mono
    fun code g' runs => runs.conv ?_ ?_
  · intro Γ'' ks way g₁ sub' le₁ below₁ tw
    have known : ∀ ρ m, Env S.c Γ'' ρ m S.floor →
        Env S.c (⟨.u256, BitVec.ofNat 256 base, [lit base]⟩ :: Γ'') ρ m S.floor :=
      fun ρ m env => env.known rfl (wordOf_u256 _).symm
    refine (slotOf_route (tw.mono fun q m => List.mem_cons_of_mem _ m) _ (fun _ m => m) (lit base)
      _ g₁ _ _ _ (ready.mono le₁) List.mem_cons_self
      (Below.cons (Reads.lit _ _) below₁) ?_).mono fun code g₂ runs => runs.weaken known
    intro e' g₂ le₂ below₂
    have at_ : ∀ (Γ₃ : Pairs Ty.denote Words) (g₃ : Lowering) (e : Ir.Expr), (∀ q ∈ Γ'', q ∈ Γ₃) →
        g₂.Le g₃ →
        ⟨.u256, (⟨⟨name, region, top⟩, base⟩ : Placed).slot keccakWords way 0, [e]⟩ ∈ Γ₃ →
        Below Γ₃ g₃.nextVar → Sat (loadValue region e τ 0 use) g₃ fun code g₄ =>
          S.Runs Γ₃ g₄.scratch code
            (fun st => p₁.eval S.ctx = .ok way ∧ Places S.l S.used region name way τ
              (st.read region name way τ) ∧ P (st.read region name way τ) st)
            fun st => K (st.read region name way τ) st :=
      fun Γ₃ g₃ e sub₃ le₃ slot₃ below₃ =>
        (loadAt_ok (storage_laws _ covered).1 mem tw.direct slot₃
          (ready.mono (le₁.trans (le₂.trans le₃))) below₃
          ((ok.mono (le₁.trans (le₂.trans le₃))).weaken fun q m => sub₃ q (sub' q m))).mono
          fun code g₄ runs => runs.conv (fun st hold => hold.2) fun _ _ => rfl
    refine Sat.ite' (fun _ => ?_) fun _ => ?_
    · refine named_sat (pre := []) (post := []) List.mem_cons_self below₂
        fun e'' g₃ le₃ below₃ => ?_
      exact at_ _ g₃ e'' (fun q m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ m))) le₃ List.mem_cons_self below₃
    · exact at_ _ g₂ e' (fun q m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
        (.refl _) List.mem_cons_self below₂
  · intro st hold way eq
    exact ⟨hold.1 way eq, hold.2 _ _ (by simp only [Stmt.run, eq]; rfl)⟩
  · intro st _
    simp only [Stmt.run]
    cases p₁.eval S.ctx <;> rfl

/-- Writing a value through a storage route agrees with the source. -/
theorem stores_stored {Γ : Pairs Ty.denote Words} {τ : Ty} {r₁ : Ref Ty.denote (.value τ)}
    {r₂ : Ref Words (.value τ)} {v₁ : Expr Ty.denote τ} {v₂ : Expr Words τ}
    (rel : Ref.Related Γ r₁ r₂) (relv : Expr.Related Γ v₁ v₂)
    (decl : r₁.rootDecl ∈ S.l.decls) (Γ' : Pairs Ty.denote Words)
    (sub : ∀ p ∈ Γ, p ∈ Γ') (tail : Bool) :
    S.StmtOk (ι := ι) Γ' (.store r₁ v₁) (.store r₂ v₂) tail := by
  intro g use P K ready below ok
  cases rel with
  | mk region name top relp =>
  rename_i p₁ p₂
  obtain ⟨base, mem⟩ := placed_of_decl decl
  simp only [stmt, withStorageTags]
  refine Sat.ite' (fun covered => ?_) (fun _ => Sat.throw')
  refine Sat.bind (rootSlot_sat (p := ⟨⟨name, region, top⟩, base⟩) ready mem ?_)
  refine (keys_route relp Γ' sub g _
    (fun way st => ∀ x, v₁.eval S.ctx = .ok x →
      Places S.l S.used region name way τ x ∧ P () (st.write region name way τ x))
    (fun way st => (v₁.eval S.ctx).bind fun x => K () (st.write region name way τ x))
    ready below ?_).mono fun code g' runs => runs.conv ?_ ?_
  · intro Γ'' ks way g₁ sub' le₁ below₁ tw
    refine (expr_ok relv Γ'' (fun q m => sub' q (sub q m)) g₁ _
      (fun x st => p₁.eval S.ctx = .ok way ∧ Places S.l S.used region name way τ x ∧
        P () (st.write region name way τ x))
      (fun x st => K () (st.write region name way τ x)) false (ready.mono le₁) below₁ ?_).mono
      fun code g₂ runs => runs.conv ?_ fun _ _ => rfl
    · intro ws g₂ le₂ reads
      refine Sat.forall (someOf τ) fun x => ?_
      have known : ∀ ρ m, Env S.c (⟨τ, x, ws⟩ :: Γ'') ρ m S.floor →
          Env S.c (⟨.u256, BitVec.ofNat 256 base, [lit base]⟩ :: ⟨τ, x, ws⟩ :: Γ'') ρ m S.floor :=
        fun ρ m env => env.known rfl (wordOf_u256 _).symm
      refine (slotOf_route (tw.mono fun q m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
        _ (fun _ m => m) (lit base) _ g₂ _ _ _ (ready.mono (le₁.trans le₂)) List.mem_cons_self
        (Below.cons (Reads.lit _ _) (Below.cons reads (below₁.mono le₂.vars))) ?_).mono
        fun code g₃ runs => runs.weaken known
      intro e' g₃ le₃ below₃
      have at_ : ∀ (Γ₃ : Pairs Ty.denote Words) (g₄ : Lowering) (e : Ir.Expr),
          (∀ q ∈ ⟨τ, x, ws⟩ :: Γ'', q ∈ Γ₃) → g₃.Le g₄ →
          ⟨.u256, (⟨⟨name, region, top⟩, base⟩ : Placed).slot keccakWords way 0, [e]⟩ ∈ Γ₃ →
          Below Γ₃ g₄.nextVar → Sat (storeValue region e τ 0 ws (use [])) g₄ fun code g₅ =>
            S.Runs Γ₃ g₅.scratch code
              (fun st => p₁.eval S.ctx = .ok way ∧ Places S.l S.used region name way τ x ∧
                P () (st.write region name way τ x))
              fun st => K () (st.write region name way τ x) :=
        fun Γ₃ g₄ e sub₃ le₄ slot₃ below₄ =>
          (storeAt_ok (storage_laws _ covered).2 mem tw.direct (fun _ r => tw.reaches_eq r) slot₃
            (sub₃ _ List.mem_cons_self) (ready.mono (le₁.trans (le₂.trans (le₃.trans le₄)))) below₄
            ((ok.mono (le₁.trans (le₂.trans (le₃.trans le₄)))).weaken fun q m =>
              sub₃ q (List.mem_cons_of_mem _ (sub' q m)))).mono
            fun code g₅ runs => runs.conv (fun st hold => hold.2) fun _ _ => rfl
      refine Sat.ite' (fun _ => ?_) fun _ => ?_
      · refine named_sat (pre := []) (post := []) List.mem_cons_self below₃
          fun e'' g₄ le₄ below₄ => ?_
        exact at_ _ g₄ e'' (fun q m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ m))) le₄ List.mem_cons_self below₄
      · exact at_ _ g₃ e' (fun q m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))
          (.refl _) List.mem_cons_self below₃
    · intro st hold x hx
      exact ⟨hold.1, hold.2 x hx⟩
  · intro st hold way eq
    intro x hx
    refine ⟨hold.1 way eq x hx, hold.2 _ _ ?_⟩
    simp only [Stmt.run, eq, hx]
    rfl
  · intro st _
    simp only [Stmt.run]
    cases p₁.eval S.ctx <;> try rfl
    cases v₁.eval S.ctx <;> rfl

end Setting

end Compile.Sim
end Omegyu
