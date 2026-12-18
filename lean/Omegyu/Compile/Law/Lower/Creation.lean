import Omegyu.Compile.Law.Lower.Runtime
import Omegyu.Compile.Law.Lower.Immutable

/-!
# The creation code

`ctorArguments_ok` covers every argument type. Static arguments use
scratch memory. The dynamic branch allocates and decodes the code suffix
using `copied_ok` in `CopiedValues.lean`.

`creation_runs` composes argument decoding, the payment check and
`construct_ok`.
`creation_sound` and `creation_avoids` discharge the two
creation premises for every contract.

For typed results, the unmodified control passed. Reserving space only for
the prefix, copying one byte too many, reversing result words or stopping
for an empty result each broke `deploy_ok`.

Mutations the proof rejects, on 2026-12-13, made to copies of `construct`,
`ctorArguments` and `creation` with the proof's text unchanged (the copies
unchanged pass):

| Change | Rejected by |
|---|---|
| arguments cut short not refused (`lit 0` for `lit (32 * words)`) | `ctorArguments_ok` |
| arguments copied from a word after the end of the code | `ctorArguments_ok` |
| ether taken by a constructor that is not payable (`read` always) | `creation_runs` |
| the constructor stops instead of deploying (`.stop`) | `construct_ok` |
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- `codecopy` copies as many bytes as it is asked. -/
theorem size_padded (b : ByteArray) (a n : Nat) : (Ir.padded b a n).size = n :=
  Array.size_ofFn ..

/-- Static values read from the copy of the arguments are read from the
arguments, when the code holds them. -/
theorem read_padded (τs : List Ty) (static : Values.dynamic τs = false) (c : Ir.Context)
    (n : Nat) (long : 32 * Values.size τs ≤ n) (within : c.codeEnd + n ≤ c.code.size)
    (small : c.code.size < 2 ^ 64) :
    Values.read τs (Ir.padded c.code c.codeEnd n) 0 = Values.read τs (ctorArgs c) 0 := by
  rw [padded_prefix c.code c.codeEnd n within]
  exact Codec.read_extract τs static _ n long
    (by simp only [ByteArray.size_extract]; omega) (by omega)

/-- Static values are not read from fewer bytes than their words. -/
theorem read_short (τs : List Ty) (static : Values.dynamic τs = false) (data : ByteArray)
    (short : data.size < 32 * Values.size τs) (small : 32 * Values.size τs < 2 ^ 256) :
    Values.read τs data 0 = none := by
  cases read : Values.read τs data 0 with
  | none => rfl
  | some vs =>
    have := ((Codec.read_static τs static data 0 (Nat.zero_le _) small vs).mp read).1
    omega

/-- The creation code's test of arguments cut short. -/
theorem cut_eval (c : Ir.Context) (ρ : Ir.Vars) (n : Nat) (small : c.code.size < 2 ^ 64)
    (within : c.codeEnd ≤ c.code.size) (le : n < 2 ^ 64) :
    (Ir.Expr.bin .lt (.env .codesize) (.bin .add (.env .codeEnd) (lit n))).eval c ρ ≠ 0 ↔
      c.code.size < c.codeEnd + n := by
  simp only [Ir.Expr.eval, Ir.Op2.eval, Ir.Env.eval, lit, ofBool_ne_zero, decide_eq_true_eq,
    BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_add]
  rw [Nat.mod_eq_of_lt (a := c.code.size) (by omega), Nat.mod_eq_of_lt (a := c.codeEnd) (by omega),
    Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt (by omega)]

namespace Setting

/-- The deployment result includes the immutable suffix. -/
abbrev deploy (S : Setting) (image : ByteArray) : Setting :=
  { S with β := Unit, ok := Installed image (World S.l S.used S.models) }

variable {S : Setting}

private theorem finish_world (C : Contract) (v : C.ctorResult.denote)
    {st : State} {m : Ir.Machine} (world : World S.l S.used S.models st m) :
    World S.l S.used S.models (C.finish v st) m :=
  ⟨world.kept, world.canonical, world.balance, world.others, world.logs, world.nonce⟩

/-- Every successful constructor returns its actual result in the image.
A zero-word result needs only the executable prefix. -/
theorem deploy_ok (C : Contract) (image : ByteArray) (loaded : InitCode S.c image)
    (short : S.c.codeEnd < 2 ^ 256) (Γ : Pairs Ty.denote Words) (g : Lowering) :
    (S.deploy image).UseOk Γ g (τ := C.ctorResult) (install image.size) (fun _ _ => True)
      fun v st => .ok ((), C.finish v st) := by
  intro ws g₁ _ _
  unfold install
  split
  · rename_i empty
    have zero := List.isEmpty_iff.mp empty
    subst ws
    refine Sat.pure' fun v _ s st m env _ world _ _ => .inr ⟨?_, finish_world (S := S) C v world⟩
    exact (Codec.encode_of_leaves C.ctorResult C.fixed v _ (env _ List.mem_cons_self)).symm
  · refine Sat.bind (Sat.reserve' (Sat.pure' ?_))
    intro v bound s st m env heap world _ _
    have fits : image.size + 32 * ws.length ≤ S.lo :=
      Nat.le_trans (Nat.le_max_right _ _) bound
    obtain ⟨_, ctor, args, code, endAt⟩ := loaded
    have eval := Codec.encode_of_leaves C.ctorResult C.fixed v _ (env _ List.mem_cons_self)
    have writes := Immutable.install_run S.c s m ctor image args ws code endAt short
      (by have low : S.lo ≤ m.heap := heap.low; have := heap.high; omega)
      (fun cells found => Nat.le_trans fits (S.guard cells found))
    rw [writes]
    refine .inr ⟨?_, (finish_world (S := S) C v world).machine rfl rfl rfl rfl rfl⟩
    exact congrArg (fun words => image ++ wordBytes words) eval

/-- The constructor runs at the given arguments and installs its result. -/
theorem construct_ok (C : Contract) (image : ByteArray) (loaded : InitCode S.c image)
    (short : S.c.codeEnd < 2 ^ 256)
    (placed : Stmt.gather Stmt.touched (Fn.blank C.ctor) ⊆ S.l.decls) (Γ : Pairs Ty.denote Words)
    (each : List (List Ir.Expr)) (vs : Values C.ctorParams) (g : Lowering) (ready : S.Ready g)
    (below : Below Γ g.nextVar) (each' : Each Γ C.ctorParams each vs) :
    Sat (construct image.size C.ctor each) g fun code g' =>
      (S.deploy image).Runs Γ g'.scratch code
        (fun st => (Fn.apply C.ctor vs).indexed.Covered (Places S.l S.used)
          (Interacts (World S.l S.used S.models) S.ctx S.c.toChildren) S.ctx st)
        fun st => ((Fn.apply C.ctor vs).indexed.run S.ctx st).bind fun r => .ok ((), C.finish r.1 r.2) := by
  unfold construct
  refine Sat.bind (applied_sat (C.uniform.ctor Ty.denote Words) (fun _ m => by cases m) each'
    fun Γr s₂ sub' rel => ?_)
  have roots := Fn.roots_apply (P := Constants S.ctx S.c)
    (C.uniform.ctor Ty.denote Blank) placed (by rw [C.bound.1]; simp) vs
  refine (stmt_ok rel.indexed (S.deploy image) rfl roots.indexed Γr (fun _ h => h)
    g _ (fun _ _ => True) _ ⟨ready.1, ready.2, ready.3⟩
    (fun p mem => below p (sub' p mem)) (deploy_ok C image loaded short Γr g)).mono
    fun code g₂ runs =>
      (runs.weaken fun _ _ env => env.mono sub').conv
        (fun _ h => ⟨h, fun _ _ _ => trivial⟩) fun _ _ => rfl

/-- Both branches of the constructor input code agree with `Values.read`
on the suffix that follows the creation code. -/
theorem ctorArguments_ok (τs : List Ty)
    (Γ : Pairs Ty.denote Words) (g : Lowering) (use : List (List Ir.Expr) → LowerM Ir.Code)
    (P : Values τs → State → Prop) (R : Values τs → State → Except Failure (S.β × State))
    (below : Below Γ g.nextVar)
    (cont : ∀ Γ' each vs g₁, (∀ q ∈ Γ, q ∈ Γ') → g.Le g₁ → Below Γ' g₁.nextVar →
      Each Γ' τs each vs → Sat (use each) g₁ fun code g₂ =>
        S.Runs Γ' g₂.scratch code (P vs) (R vs)) :
    Sat (ctorArguments τs use) g fun code g' =>
      S.c.codeEnd ≤ S.c.code.size → S.c.code.size < 2 ^ 64 →
        S.Runs Γ g'.scratch code
          (fun st => ∀ vs, Values.read τs (ctorArgs S.c) 0 = some vs → P vs st)
          fun st => Codec.readOr τs (ctorArgs S.c) 0 (R · st) := by
  cases static : Values.dynamic τs
  case true =>
    simp only [ctorArguments, static, ↓reduceIte]
    refine (copied_ok .constructorArgs (ctorArgs S.c) τs Γ g use P R below cont).mono ?_
    intro code g' runs within small bound s st m env heap world pre active
    exact runs bound s st m env heap world pre active ⟨within, small, rfl⟩
  have heads := Codec.headSize_static τs static
  have long : 32 * Values.size τs ≤ (Ir.padded S.c.code S.c.codeEnd (32 * Values.size τs)).size :=
    Nat.le_of_eq (size_padded _ _ _).symm
  have same : ∀ (Q : Values τs → State → Prop) (st : State), S.c.codeEnd + 32 * Values.size τs ≤
      S.c.code.size → S.c.code.size < 2 ^ 64 →
      ((∀ vs, Values.read τs (ctorArgs S.c) 0 = some vs → Q vs st) →
        ∀ vs, Values.read τs (Ir.padded S.c.code S.c.codeEnd (32 * Values.size τs)) 0 =
          some vs → Q vs st) ∧
      Codec.readOr τs (Ir.padded S.c.code S.c.codeEnd (32 * Values.size τs)) 0 (R · st) =
        Codec.readOr τs (ctorArgs S.c) 0 (R · st) := by
    intro Q st within small
    have read := read_padded τs static S.c _ (Nat.le_refl _) within small
    exact ⟨fun hold vs found => hold vs (read ▸ found), by unfold Codec.readOr; rw [read]⟩
  unfold ctorArguments
  simp only [static, Bool.false_eq_true, ↓reduceIte, heads]
  by_cases zero : Values.size τs = 0
  · rw [ite_eq_left zero]
    refine (Codec.componentsOk_memory S τs static _ long Γ g use P R
      (by rw [zero]; exact Nat.zero_le _) below fun Γ' each vs g₁ sub le₁ below₁ each' =>
        (cont Γ' each vs g₁ sub le₁ below₁ each').mono fun _ _ runs => runs.on _).mono
      fun code g' runs within small => ?_
    intro bound s st m env heap world pre scope
    obtain ⟨pre', read⟩ := same P st (by rw [zero]; omega) small
    show Final _ _ (Codec.readOr τs (ctorArgs S.c) 0 (R · st))
    rw [← read]
    exact runs bound s st m env heap world (pre' pre) scope fun i lt => by
      rw [size_padded, zero] at lt
      omega
  · rw [ite_eq_right zero]
    refine Sat.bind (Sat.reserve' (Sat.bind ((sat_withLe (Codec.componentsOk_memory S τs static _
      long Γ { g with scratch := max g.scratch (32 * Values.size τs) } use P R
      (Nat.le_max_right _ _) below
        fun Γ' each vs g₁ sub le₁ below₁ each' => (cont Γ' each vs g₁ sub
          ((le_reserve g _).trans le₁) below₁ each').mono fun _ _ runs => runs.on _)).mono
      fun body g' ⟨le', runs⟩ => Sat.pure' fun within small => ?_)))
    intro bound s st m env heap world pre scope
    have room : 32 * Values.size τs ≤ S.lo :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans le'.scratch bound)
    have below64 : S.lo < 2 ^ 64 := Nat.lt_of_le_of_lt heap.low heap.high
    simp only [Ir.Code.run]
    by_cases cut : S.c.code.size < S.c.codeEnd + 32 * Values.size τs
    · simp only [(cut_eval S.c s.vars _ small within (by omega)).mpr cut, ne_eq,
        not_false_eq_true, ↓reduceIte, run_revertEmpty]
      have none := read_short τs static (ctorArgs S.c)
        (by simp only [ctorArgs, ByteArray.size_extract]; omega) (by omega)
      unfold Codec.readOr
      rw [none]
      exact .inr rfl
    · have kept : ¬(Ir.Expr.bin .lt (.env .codesize) (.bin .add (.env .codeEnd)
          (lit (32 * Values.size τs)))).eval S.c s.vars ≠ 0 :=
        fun h => cut ((cut_eval S.c s.vars _ small within (by omega)).mp h)
      simp only [kept, ↓reduceIte]
      have miss : Ir.Cells.hit S.c.cells 0 (32 * Values.size τs) = false :=
        Ir.Cells.hit_below S.guard (by omega)
      simp only [lit, Ir.Expr.eval, Ir.Env.eval, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (a := 0) (by decide), Nat.mod_eq_of_lt (a := S.c.codeEnd) (by omega),
        Nat.mod_eq_of_lt (a := 32 * Values.size τs) (by omega), miss]
      simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨pre', read⟩ := same P st (by omega) small
      show Final _ _ (Codec.readOr τs (ctorArgs S.c) 0 (R · st))
      rw [← read]
      have := S.scratch_le_floor
      have agree : ∀ i, S.floor ≤ i → m.memory i =
          (m.memory.write 0 (Ir.padded S.c.code S.c.codeEnd (32 * Values.size τs))) i :=
        fun i le => (Ir.Memory.write_apart _ (Or.inr (by rw [size_padded]; omega))).symm
      exact runs bound s st _ (env.scratch agree) (heap.machine rfl)
        (world.machine rfl rfl rfl rfl rfl) (pre' pre) (scope.later (Retains.scratch agree rfl))
        (Codec.holds_write _ _ _)

/-- What the constructor does at the values read from the arguments, when
it takes the value of the call. -/
theorem deploy_pays (C : Contract) (ctx : Context) (args : ByteArray) (st : State)
    (blank : ctx.input = .empty) (pays : (!C.ctorPayable && decide (ctx.callvalue ≠ 0)) = false) :
    (C.deploy ctx args st).map (fun st => ((), st)) = Codec.readOr C.ctorParams args 0
      fun vs => ((Fn.apply C.ctor vs).indexed.run ctx st).bind fun r => .ok ((), C.finish r.1 r.2) := by
  have same : {ctx with input := .empty} = ctx := by rw [← blank]
  simp only [Contract.deploy, same, pays, Bool.false_eq_true, ↓reduceIte, Codec.readOr]
  cases Values.read C.ctorParams args 0 with
  | none => rfl
  | some vs =>
    show Except.map _ (((Fn.apply C.ctor vs).indexed.run ctx st).bind _) =
      ((Fn.apply C.ctor vs).indexed.run ctx st).bind _
    cases (Fn.apply C.ctor vs).indexed.run ctx st <;> rfl

/-- The creation code of a contract
does what the contract's deployment does. -/
theorem creation_runs (C : Contract) (image : ByteArray)
    (loaded : InitCode S.c image) (short : S.c.codeEnd < 2 ^ 256)
    (layout : S.l = C.layout)
    (outer : S.joins = 0) :
    Sat (creation C image.size) { slots := slots C } fun code g =>
      S.c.codeEnd ≤ S.c.code.size → S.c.code.size < 2 ^ 64 →
        (S.deploy image).Runs [] g.scratch code
          (fun st => C.ctorPayable = true ∨ S.ctx.callvalue = 0 →
            ∀ vs, Values.read C.ctorParams (ctorArgs S.c) 0 = some vs →
            (Fn.apply C.ctor vs).indexed.Covered (Places S.l S.used)
              (Interacts (World S.l S.used S.models) S.ctx S.c.toChildren) S.ctx st)
          fun st => (C.deploy S.ctx (ctorArgs S.c) st).map fun st => ((), st) := by
  have ready : S.Ready { slots := slots C } :=
    ⟨Nat.le_refl _, by rw [layout]; rfl, Nat.le_of_eq outer⟩
  unfold creation
  refine Sat.bind ((ctorArguments_ok (S := S.deploy image) C.ctorParams [] _ _ _ _
    (fun _ m => by cases m) fun Γ' each vs g₁ _ le₁ below₁ each' =>
      construct_ok C image loaded short (layout ▸ C.ctor_placed) Γ' each vs g₁
        (ready.mono le₁) below₁ each').mono fun read g' runs => Sat.pure' fun within small => ?_)
  intro bound s st m env heap world pre scope
  have values := fun h : C.ctorPayable = true ∨ S.ctx.callvalue = 0 =>
    runs within small bound s st m env heap world (pre h) scope
  cases payable : C.ctorPayable
  · have value : (Ir.Expr.env .callvalue).eval S.c s.vars = S.ctx.callvalue :=
      S.facts.callvalue
    simp only [Bool.false_eq_true, ↓reduceIte, rejectValue, Ir.Code.run, value]
    by_cases free : S.ctx.callvalue = 0
    · simp only [free, ne_eq, not_true_eq_false, ↓reduceIte]
      rw [deploy_pays C _ _ _ (S.input.trans loaded.1) (by simp only [payable, free, ne_eq, not_true_eq_false,
          decide_false, Bool.and_false])]
      exact values (.inr free)
    · simp only [free, ne_eq, not_false_eq_true, ↓reduceIte]
      have refused : C.deploy S.ctx (ctorArgs S.c) st = .error .refused := by
        simp only [Contract.deploy, payable, free, ne_eq, not_false_eq_true, decide_true,
          Bool.not_false, Bool.and_self, ↓reduceIte]
        rfl
      rw [refused, run_revertEmpty]
      exact .inr rfl
  · simp only [↓reduceIte]
    rw [deploy_pays C _ _ _ (S.input.trans loaded.1) (by simp only [payable, Bool.not_true, Bool.false_and])]
    exact values (.inl payable)

end Setting

/-- The creation code of a contract
does what the contract's deployment does. -/
theorem creation_sound (C : Contract) : CreationSound C := by
  intro image code g run used ctx R c st m assumes loaded small covered
  let S : Setting :=
    { ctx := {ctx with input := .empty }, input := loaded.1.symm,
      small := by change c.calldata.size < _; rw [loaded.1]; decide,
      c, facts := ⟨assumes.facts.address, assumes.facts.caller, assumes.facts.origin,
        assumes.facts.callvalue, assumes.facts.sameBlock, assumes.facts.sameTx⟩,
      l := C.layout, used, lo := g.scratch, β := Unit,
      ok := fun _ _ _ => False
      guard := fun cells found => by rw [assumes.unguarded] at found; cases found
      separates := assumes.separates, models := R,
      empty := assumes.empty }
  obtain ⟨blank, ctor, args, codeEq, endAt⟩ := loaded
  have within : c.codeEnd ≤ c.code.size := by
    rw [codeEq, endAt, ByteArray.size_append, ByteArray.size_append]; omega
  have runs := ((Setting.creation_runs (S := S) C image ⟨blank, ctor, args, codeEq, endAt⟩
    (show c.codeEnd < 2 ^ 256 by omega) rfl rfl) code g run).2
  exact runs within small (Nat.le_refl _) {} st m (fun _ mem => by cases mem)
    ⟨assumes.heap, assumes.bounded, fun cells found => by
      rw [show S.c.cells = none from assumes.unguarded] at found; cases found⟩
    assumes.world covered (fun _ _ => trivial)

/-- The creation code of a contract
leaves the cells above its scratch memory alone. -/
theorem creation_avoids (C : Contract) : CreationAvoids C := by
  intro image code g run used ctx R c st m assumes loaded small covered cells lo hi
  have facts := assumes.facts
  let S : Setting :=
    { ctx := {ctx with input := .empty }, input := loaded.1.symm,
      small := by change c.calldata.size < _; rw [loaded.1]; decide,
      c := { c with cells := some cells },
      facts := ⟨facts.address, facts.caller, facts.origin, facts.callvalue,
        facts.sameBlock, facts.sameTx⟩
      l := C.layout, used, lo := g.scratch, β := Unit, ok := fun _ _ _ => False
      guard := fun cells' found => by cases found; exact lo
      separates := assumes.separates, models := R,
      empty := assumes.empty }
  obtain ⟨blank, ctor, args, codeEq, endAt⟩ := loaded
  have within : c.codeEnd ≤ c.code.size := by
    rw [codeEq, endAt, ByteArray.size_append, ByteArray.size_append]; omega
  have runs := ((Setting.creation_runs (S := S) C image ⟨blank, ctor, args, codeEq, endAt⟩
    (show c.codeEnd < 2 ^ 256 by omega) rfl rfl) code g run).2
  exact Final.untouched (fun _ _ never => never) (runs within small (Nat.le_refl _) {} st m
    (fun _ mem => by cases mem)
    ⟨assumes.heap, assumes.bounded, fun cells' found => by cases found; exact hi⟩
    assumes.world covered (fun _ _ => trivial))

end Omegyu.Compile.Sim
