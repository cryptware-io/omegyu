import Omegyu.Compile.Law.Lower.Dispatch
import Omegyu.Compile.Law.Codec.All
import Omegyu.Compile.Law.Lower.Method

/-!
# The runtime code

`runtime_runs`: the runtime code of a contract does with
the call data what `Contract.call` does. Empty data goes to the receiver
if present. It refuses one to three bytes, runs the method the selector names through the dispatcher
(`dispatched_run`), and refuses a selector no method has.
`runtime_sound` and `runtime_avoids` are `RuntimeSound` and
`RuntimeAvoids` for every contract. `Codec.decodeOk` supplies
the argument proof for all types.

Mutations checked on copies of the runtime.
The unchanged copy passes.

| Change | Rejected by |
|---|---|
| data shorter than a selector dispatched (`lit 0` for `lit 4`) | `runtime_runs` |
| swap the arms of the receiver's calldata-size branch | `runtime_runs` |
| admit receivers without checking their body | `runtime_runs` at `short_sat` |
-/

namespace Omegyu.Compile.Sim

open LowerM

variable {ι : Operand}

/-- Each method with its selector and code, in order. -/
inductive Paired (R : Method ι → Ir.Code → Prop) :
    List (Method ι) → List (U256 × Ir.Code) → Prop
  | nil : Paired R [] []
  | cons {m : Method ι} {code : Ir.Code} {ms : List (Method ι)} {ps : List (U256 × Ir.Code)} :
    R m code → Paired R ms ps → Paired R (m :: ms) ((m.selector, code) :: ps)

theorem Paired.mono {R R' : Method ι → Ir.Code → Prop}
    (weaker : ∀ m code, R m code → R' m code) :
    {ms : List (Method ι)} → {ps : List (U256 × Ir.Code)} → Paired R ms ps → Paired R' ms ps
  | _, _, .nil => .nil
  | _, _, .cons r rest => .cons (weaker _ _ r) (Paired.mono weaker rest)

theorem Paired.keys {R : Method ι → Ir.Code → Prop} :
    {ms : List (Method ι)} → {ps : List (U256 × Ir.Code)} → Paired R ms ps →
      ps.map (·.1) = ms.map (·.selector)
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by rw [List.map_cons, List.map_cons, rest.keys]

/-- The dispatcher's choice among paired methods: the code of the method
the route finds, or a revert when it finds none. -/
theorem Paired.chosen {R : Method ι → Ir.Code → Prop} (w : U256) :
    {ms : List (Method ι)} → {ps : List (U256 × Ir.Code)} → Paired R ms ps →
      (ms.find? (·.selector == w) = none ∧ Compile.chosen ps w = revertEmpty) ∨
        ∃ m code, ms.find? (·.selector == w) = some m ∧ Compile.chosen ps w = code ∧ R m code
  | _, _, .nil => .inl ⟨rfl, rfl⟩
  | _, _, .cons (m := m) (code := code) (ps := ps) r rest => by
    by_cases hit : (m.selector == w) = true
    · exact .inr ⟨m, code, by simp only [List.find?_cons, hit],
        by simp only [Compile.chosen, List.find?_cons, hit], r⟩
    · have miss : (m.selector == w) = false := by simpa using hit
      have step : Compile.chosen ((m.selector, code) :: ps) w = Compile.chosen ps w := by
        simp only [Compile.chosen, List.find?_cons, miss]
      rcases Paired.chosen w rest with ⟨none, same⟩ | ⟨m', code', found, same, r'⟩
      · exact .inl ⟨by simp only [List.find?_cons, miss, none], step.trans same⟩
      · exact .inr ⟨m', code', by simp only [List.find?_cons, miss, found], step.trans same, r'⟩

theorem length_eraseDups_le {α : Type} [BEq α] (l : List α) : l.eraseDups.length ≤ l.length := by
  match l with
  | [] => simp only [List.eraseDups_nil, Nat.le_refl]
  | a :: as =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons]
    have := length_eraseDups_le (as.filter fun b => !b == a)
    have := List.length_filter_le (fun b => !b == a) as
    omega
termination_by l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_filter_le (fun b => !b == a) as
  omega

/-- A list `eraseDups` keeps whole has no two equal members. -/
theorem nodup_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α)
    (whole : l.eraseDups.length = l.length) : l.Nodup := by
  match l with
  | [] => exact List.nodup_nil
  | a :: as =>
    rw [List.eraseDups_cons, List.length_cons, List.length_cons] at whole
    have le₁ := length_eraseDups_le (as.filter fun b => !b == a)
    have le₂ := List.length_filter_le (fun b => !b == a) as
    have all : ∀ b ∈ as, (!b == a) = true :=
      List.length_filter_eq_length_iff.mp (by omega)
    have kept : as.filter (fun b => !b == a) = as := List.filter_eq_self.mpr all
    have rest := nodup_of_eraseDups (as.filter fun b => !b == a) (by omega)
    rw [kept] at rest
    refine List.nodup_cons.mpr ⟨fun mem => ?_, rest⟩
    have := all a mem
    simp at this
termination_by l.length
decreasing_by
  simp only [List.length_cons]
  have := List.length_filter_le (fun b => !b == a) as
  omega

namespace Setting

variable {S : Setting}

/-- The code of the methods, each with its selector, in order. -/
theorem methods_sat (Q : Method ι → Ir.Code → Nat → Prop)
    (mono : ∀ m code n n', Q m code n → n ≤ n' → Q m code n') :
    (ms : List (Method ι)) → (∀ m ∈ ms, ∀ g, S.Ready g → Sat (method m) g fun code g' =>
      Q m code g'.scratch) → ∀ g, S.Ready g →
      Sat (ms.mapM fun m => do return (m.selector, ← method m)) g fun ps g' =>
        Paired (fun m code => Q m code g'.scratch) ms ps
  | [], _, g, _ => by
    rw [List.mapM_nil]
    exact Sat.pure' .nil
  | m :: ms, each, g, ready => by
    rw [List.mapM_cons]
    refine Sat.bind (Sat.bind (Sat.le ((each m List.mem_cons_self g ready).mono
      fun code g₁ q le₁ => Sat.pure' (Sat.bind (Sat.le ((methods_sat Q mono ms
        (fun m' mem => each m' (List.mem_cons_of_mem _ mem)) g₁ (ready.mono le₁)).mono
          fun ps g₂ paired le₂ => Sat.pure' (.cons (mono _ _ _ _ q le₂.scratch) paired)))))))

/-- A call whose selector names a method gets the method's answer. -/
theorem call_routed (C : Contract) (ctx : Context) (data : ByteArray) (st : State)
    (m : Method C.immutables) (some : data.size ≠ 0) (long : ¬ data.size < 4)
    (input : ctx.input = data) (route : C.route (U256.ofBytes (data.extract 0 4)) = .some m) :
    C.call ctx data st = answer m ctx data st := by
  have same : {ctx with input := data} = ctx := by rw [← input]
  simp only [Contract.call, Contract.dispatch, some, long, route, ↓reduceIte, answer, same]
  split
  · rfl
  cases Values.read m.params data 4 with
  | none => rfl
  | some vs =>
    dsimp only
    cases m.call vs ctx st <;> rfl

/-- A call whose selector names no method is refused. -/
theorem call_unrouted (C : Contract) (ctx : Context) (data : ByteArray) (st : State)
    (some : data.size ≠ 0) (long : ¬ data.size < 4)
    (route : C.route (U256.ofBytes (data.extract 0 4)) = none) :
    C.call ctx data st = .error .refused := by
  simp only [Contract.call, Contract.dispatch, some, long, route, ↓reduceIte]
  rfl

/-- Data too short for a selector is refused by a contract without a
receiver. -/
theorem call_short (C : Contract) (ctx : Context) (data : ByteArray) (st : State)
    (short : data.size < 4) (none : C.receive = none) : C.call ctx data st = .error .refused := by
  by_cases empty : data.size = 0
  · simp only [Contract.call, Contract.dispatch, empty, ↓reduceIte, Contract.accept, none]
    rfl
  · simp only [Contract.call, Contract.dispatch, empty, short, ↓reduceIte]
    rfl

/-- The runtime code's test of data too short for a selector. -/
theorem short_eval (c : Ir.Context) (ρ : Ir.Vars) (small : c.calldata.size < 2 ^ 64) :
    (Ir.Expr.bin .lt (.env .calldatasize) (lit 4)).eval c ρ ≠ 0 ↔ c.calldata.size < 4 := by
  simp only [Ir.Expr.eval, Ir.Op2.eval, Ir.Env.eval, lit, ofBool_ne_zero, decide_eq_true_eq,
    BitVec.lt_def, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by decide)]

/-- A receiver returns no bytes. Its state changes are the call's. -/
theorem stop_ok (g : Lowering) :
    S.call.UseOk [] g (τ := .unit) (fun _ => pure .stop) (fun _ _ => True)
      fun _ st => .ok (.empty, st) := by
  intro ws g₁ _ _
  exact Sat.pure' fun _ _ _ _ _ _ _ world _ _ => .inr ⟨rfl, world⟩

/-- Fewer than four bytes never select a method. Only zero bytes run an
installed receiver. -/
theorem short_sat (C : Contract) (constants : Constants S.ctx S.c C.ctorResult)
    (layout : S.l = C.layout) (g : Lowering) (ready : S.Ready g) :
    ∀ (wrap : Ir.Code → Ir.Code) (Q : Ir.Code → Lowering → Prop),
    (∀ code (g' : Lowering), (S.c.calldata.size < 4 → S.call.Runs [] g'.scratch code
      (C.Covered S.used S.ctx S.models S.c.toChildren S.c.calldata) (C.call S.ctx S.c.calldata)) →
      g.Le g' → Q (wrap code) g') →
    Sat (do
      let short ← match C.receive with
        | none => pure revertEmpty
        | some r => do
          let body ← stmt (r.body (V := Words)).indexed (fun _ => pure .stop) true
          pure (.branch (.env .calldatasize) revertEmpty body)
      pure (wrap short)) g Q := by
  intro wrap Q next
  have related := C.uniform.receive
  cases hr : C.receive with
  | none =>
    refine Sat.bind (Sat.pure' (Sat.pure' (next _ _ ?_ (.refl _))))
    intro short _ s st m _ _ _ _ _
    dsimp only
    rw [run_revertEmpty, call_short C _ _ _ short hr]
    exact .inr rfl
  | some r =>
    rw [hr] at related
    have body : Fn.Uniform (params := []) r.body := related
    have entry : r.method ∈ C.entries := by simp [Contract.entries, entered, hr]
    have checked := Stmt.roots_of_related (body Ty.denote Blank) (C.entry_placed r.method entry)
    refine Sat.bind (Sat.le ((stmt_ok (Stmt.Related.indexed (body Ty.denote Words)) S.call (congrArg Layout.decls layout)
      (ReadsInstalled.of_constants constants) checked.indexed []
      (fun _ h => h) g _ (fun _ _ => True) _
      ⟨ready.1, ready.2, ready.3⟩ (fun _ h => by cases h) (stop_ok g)).mono
        fun code g' runs le => Sat.bind (Sat.pure' (Sat.pure' (next _ _ ?_ le)))))
    intro short bound s st m env heap world covered scope
    rw [branch_run]
    by_cases empty : S.c.calldata.size = 0
    · have same : {S.ctx with input := S.c.calldata} = S.ctx := by rw [← S.input]
      have blank : S.c.calldata = .empty := by
        apply ByteArray.ext
        exact Array.eq_empty_of_size_eq_zero empty
      have recv : {S.ctx with input := .empty} = S.ctx := by rw [← blank, same]
      unfold Contract.Covered at covered
      dsimp only at covered
      rw [same] at covered
      have holds := covered.1 empty r (by simp [hr])
      rw [← layout] at holds
      have endRun := runs bound s st m env heap world ⟨holds, fun _ _ _ => trivial⟩ scope
      simp only [Ir.Expr.eval, Ir.Env.eval, empty, ↓reduceIte,
        Contract.call, Contract.dispatch, Contract.accept, hr, recv]
      rw [ite_eq_right (by decide)]
      change Final _ _ ((((r.body (V := Ty.denote)).indexed.run S.ctx st).map (·.2) >>= fun s =>
        Except.ok ([], s) : Except Failure (List U256 × State)).map
          (fun r => (wordBytes r.1, r.2)))
      dsimp only [call] at endRun
      cases h : (r.body (V := Ty.denote)).indexed.run S.ctx st <;> rw [h] at endRun <;> exact endRun
    · have nz : (BitVec.ofNat 256 S.c.calldata.size) ≠ 0 := by
        intro eq
        have n := congrArg BitVec.toNat eq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega :
          S.c.calldata.size < 2 ^ 256)] at n
        contradiction
      simp only [Ir.Expr.eval, Ir.Env.eval, ↓reduceIte, run_revertEmpty,
        Contract.call, Contract.dispatch, empty, short]
      rw [ite_eq_left nz]
      exact .inr rfl

/-- The runtime code of a contract does with the call data
what the contract does. -/
theorem runtime_runs (C : Contract) (constants : Constants S.ctx S.c C.ctorResult)
    (layout : S.l = C.layout) (outer : S.joins = 0) :
    Sat (runtime C) { slots := slots C } fun code g =>
      S.c.calldata.size < 2 ^ 64 → S.call.Runs [] g.scratch code
        (C.Covered S.used S.ctx S.models S.c.toChildren S.c.calldata) (C.call S.ctx S.c.calldata) := by
  have ready : S.Ready { slots := slots C } :=
    ⟨Nat.le_refl _, by rw [layout]; rfl, Nat.le_of_eq outer⟩
  unfold runtime
  refine Sat.ite' (fun _ => Sat.bind Sat.throw') fun distinct => ?_
  have nodup : (C.methods.map (·.selector)).Nodup :=
    nodup_of_eraseDups _ (by simpa using distinct)
  refine Sat.bind (Sat.freshVar' (Sat.bind (Sat.le ((methods_sat (S := S) (fun m code n =>
    S.c.calldata.size < 2 ^ 64 → 4 ≤ S.c.calldata.size → S.call.Runs [] n code
      (fun st => m.payable = true ∨ S.ctx.callvalue = 0 →
        ∀ args, Values.read m.params S.c.calldata 4 = some args →
        (Fn.apply m.body args).indexed.Covered (Places S.l S.used)
          (Interacts (World S.l S.used S.models) S.ctx S.c.toChildren) S.ctx st)
      (answer m S.ctx S.c.calldata))
    (fun _ _ _ _ q le small long => (q small long).mono_scratch le) C.methods
    (fun m mem g ready => ?_) _ (by exact ⟨ready.1, ready.2, ready.3⟩)).mono
      fun ps g' paired le => short_sat C constants layout
        (S := S) g' (ready.mono ((le_fresh _).trans le)) _ _ ?_))))
  · exact method_ok m (Codec.decodeOk S.call m.params) (C.uniform.methods.mem m mem)
      (layout ▸ C.entry_placed m (List.mem_append_left _ mem))
      (ReadsInstalled.of_constants constants) g ready
  · intro shortCode g'' shortRuns more small bound s st mach env heap world covered scope
    have nodupPs : (ps.map (·.1)).Nodup := paired.keys ▸ nodup
    rw [branch_run]
    by_cases short : S.c.calldata.size < 4
    · rw [ite_eq_left ((short_eval S.c s.vars small).mpr short)]
      exact shortRuns short bound s st mach env heap world covered scope
    · rw [ite_eq_right fun h => short ((short_eval S.c s.vars small).mp h)]
      simp only [Ir.Code.run]
      rw [dispatched_run _ _ _ _ _ _ nodupPs]
      have word : (Ir.Expr.var ({ slots := slots C } : Lowering).nextVar).eval S.c
          (s.vars.set ({ slots := slots C } : Lowering).nextVar
            ((Ir.Expr.bin .shr (lit 224) (.input .calldata (lit 0))).eval S.c s.vars)) =
          U256.ofBytes (S.c.calldata.extract 0 4) := by
        simp only [Ir.Expr.eval, Ir.Vars.set, ↓reduceIte]
        exact selected_eval S.c s.vars (by omega)
      rw [word]
      rcases Paired.chosen (U256.ofBytes (S.c.calldata.extract 0 4)) paired with
        ⟨none, same⟩ | ⟨m, code, found, same, q⟩
      · rw [same, run_revertEmpty, call_unrouted C _ _ _ (by omega) short none]
        exact .inr rfl
      · rw [same, call_routed C _ _ _ m (by omega) short S.input found]
        have same' : {S.ctx with input := S.c.calldata} = S.ctx := by rw [← S.input]
        unfold Contract.Covered at covered
        dsimp only at covered
        rw [same'] at covered
        exact (q small (by omega)) (Nat.le_trans more.scratch bound) _ st mach
          (fun _ m => by cases m) heap world
          (by rw [layout]; exact covered.2 (by omega) m found) scope

end Setting

/-- Code that ends as the source does has not touched the cells. -/
theorem Final.untouched {β : Type} {ok : Ir.Outcome → β → State → Prop}
    (never : ∀ v st, ¬ ok .touched v st) {o : Ir.Outcome} {r : Except Failure (β × State)}
    (final : Final ok o r) : o ≠ .touched := by
  rintro rfl
  match r, final with
  | _, .inl exhausted => cases exhausted
  | .ok (v, st), .inr final => exact never v st final

/-- The runtime code of a contract does what the contract
does, including the decoding of nested arguments. -/
theorem runtime_sound (C : Contract) : RuntimeSound C := by
  intro code g run used ctx R c st m assumes constants small covered
  let S : Setting :=
    { ctx := {ctx with input := c.calldata }, input := rfl, small,
      c, facts := ⟨assumes.facts.address, assumes.facts.caller, assumes.facts.origin,
        assumes.facts.callvalue, assumes.facts.sameBlock, assumes.facts.sameTx⟩,
      l := C.layout, used, lo := g.scratch, β := Unit,
      ok := fun _ _ _ => False
      guard := fun cells found => by rw [assumes.unguarded] at found; cases found
      separates := assumes.separates, models := R,
      empty := assumes.empty }
  have runs :=
    ((Setting.runtime_runs (S := S) C constants rfl rfl) code g run).2 small
  exact runs (Nat.le_refl _) {} st m (fun _ mem => by cases mem)
    ⟨assumes.heap, assumes.bounded, fun cells found => by
      rw [show S.c.cells = none from assumes.unguarded] at found; cases found⟩
    assumes.world covered (fun _ _ => trivial)

/-- The runtime code of a contract leaves the cells above
its scratch memory alone. -/
theorem runtime_avoids (C : Contract) : RuntimeAvoids C := by
  intro code g run used ctx R c st m assumes constants small covered cells lo hi
  have facts := assumes.facts
  let S : Setting :=
    { ctx := {ctx with input := c.calldata }, input := rfl, small,
      c := { c with cells := some cells },
      facts := ⟨facts.address, facts.caller, facts.origin, facts.callvalue,
        facts.sameBlock, facts.sameTx⟩
      l := C.layout, used, lo := g.scratch, β := Unit, ok := fun _ _ _ => False
      guard := fun cells' found => by cases found; exact lo
      separates := assumes.separates, models := R,
      empty := assumes.empty }
  have runs :=
    ((Setting.runtime_runs (S := S) C constants rfl rfl) code g run).2 small
  exact Final.untouched (fun _ _ never => never) (runs (Nat.le_refl _) {} st m
    (fun _ mem => by cases mem)
    ⟨assumes.heap, assumes.bounded, fun cells' found => by cases found; exact hi⟩
    assumes.world covered (fun _ _ => trivial))

end Omegyu.Compile.Sim
