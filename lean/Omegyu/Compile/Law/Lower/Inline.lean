import Omegyu.Compile.Lower.Basic
import Omegyu.Ir.Law.Free

/-!
# Inlining a join point

`merge` replaces the one jump to a join point by the point's body, the
parameters named as the jump's arguments, when `inlinable` checks that the
body means the same there.  `run_merged`: the code `merge` returns runs as
the join point does.  `run_joins` is the frame law beneath it: code runs
alike under join points that agree on those it jumps to.
-/

namespace Omegyu.Compile.Inline

/-- Code runs alike under join points that agree on those it jumps to. -/
theorem run_joins (c : Ir.Context) :
    ∀ (code : Ir.Code) (ρ : Ir.Vars) (J J' : Ir.Join → Ir.Target) (N : Ir.Target)
      (P : Ir.Proc → Ir.Routine) (B : Ir.Target) (m : Ir.Machine),
      (∀ k ∈ targets code, J k = J' k) →
        code.run c ⟨ρ, J, N, P, B⟩ m = code.run c ⟨ρ, J', N, P, B⟩ m
  | .let_ _ _ rest, _, _, _, _, _, _, _, agree | .sload _ _ _ rest, _, _, _, _, _, _, _, agree
  | .returndatasize _ rest, _, _, _, _, _, _, _, agree | .alloc _ _ rest, _, _, _, _, _, _, _, agree
  | .extcodesize _ _ rest, _, _, _, _, _, _, _, agree
  | .balance _ _ rest, _, _, _, _, _, _, _, agree => by
    simp only [Ir.Code.run]; exact run_joins c rest _ _ _ _ _ _ _ agree
  | .sstore r _ _ rest, _, _, _, _, _, _, _, agree => by
    cases r <;> (simp only [Ir.Code.run]; exact run_joins c rest _ _ _ _ _ _ _ agree)
  | .mload _ _ rest, _, _, _, _, _, _, _, agree | .mstore _ _ rest, _, _, _, _, _, _, _, agree
  | .mstore8 _ _ rest, _, _, _, _, _, _, _, agree | .mcopy _ _ _ rest, _, _, _, _, _, _, _, agree
  | .calldatacopy _ _ _ rest, _, _, _, _, _, _, _, agree
  | .codecopy _ _ _ rest, _, _, _, _, _, _, _, agree
  | .keccak _ _ _ rest, _, _, _, _, _, _, _, agree
  | .log _ _ _ rest, _, _, _, _, _, _, _, agree => by
    simp only [Ir.Code.run]
    exact Ir.Outcome.touched_congr (run_joins c rest _ _ _ _ _ _ _ agree)
  | .create _ _ _ _ _ rest, _, _, _, _, _, _, _, agree
  | .returndatacopy _ _ _ rest, _, _, _, _, _, _, _, agree => by
    simp only [Ir.Code.run]
    split
    · rfl
    · exact Ir.Outcome.touched_congr (run_joins c rest _ _ _ _ _ _ _ agree)
  | .call _ _ _ _ _ _ _ _ rest, _, _, _, _, _, _, _, agree => by
    simp only [Ir.Code.run]
    refine Ir.Outcome.touched_congr ?_
    split
    · rfl
    · exact run_joins c rest _ _ _ _ _ _ _ agree
  | .invoke _ _ _ rest, ρ, J, J', N, P, B, m, agree => by
    have hr : ∀ (ρ' : Ir.Vars) m, rest.run c ⟨ρ', J, N, P, B⟩ m = rest.run c ⟨ρ', J', N, P, B⟩ m :=
      fun ρ' m => run_joins c rest ρ' J J' N P B m agree
    simp only [Ir.Code.run, hr]
  | .branch _ nonzero zero, _, _, _, _, _, _, _, agree => by
    simp only [targets, List.mem_append] at agree
    simp only [Ir.Code.run]
    split
    · exact run_joins c nonzero _ _ _ _ _ _ _ fun k mem => agree k (.inl mem)
    · exact run_joins c zero _ _ _ _ _ _ _ fun k mem => agree k (.inr mem)
  | .join k ps body scope, ρ, J, J', N, P, B, m, agree => by
    simp only [targets, List.mem_append] at agree
    have hb : ∀ args m, body.run c ⟨ρ.bind ps args, J, N, P, B⟩ m =
        body.run c ⟨ρ.bind ps args, J', N, P, B⟩ m :=
      fun args m => run_joins c body _ _ _ _ _ _ m fun k mem => agree k (.inl mem)
    simp only [Ir.Code.run, hb]
    refine run_joins c scope _ _ _ _ _ _ m fun k' mem => ?_
    by_cases same : k' = k
    · simp [same]
    · simp only [same, ↓reduceIte]; exact agree k' (.inr mem)
  | .jump k args, _, _, _, _, _, _, _, agree => by
    simp only [Ir.Code.run, agree k (List.mem_singleton_self k)]
  | .loop _ index state _ body after, ρ, J, J', N, P, B, m, agree => by
    simp only [targets, List.mem_append] at agree
    have hb : ∀ i values (next : Ir.Target) m,
        body.run c ⟨(ρ.set index i).bind state values, J, next, P, B⟩ m =
          body.run c ⟨(ρ.set index i).bind state values, J', next, P, B⟩ m :=
      fun i values next m => run_joins c body _ _ _ _ _ _ m fun k mem => agree k (.inl mem)
    have ha : ∀ values m, after.run c ⟨ρ.bind state values, J, N, P, B⟩ m =
        after.run c ⟨ρ.bind state values, J', N, P, B⟩ m :=
      fun values m => run_joins c after _ _ _ _ _ _ m fun k mem => agree k (.inr mem)
    simp only [Ir.Code.run, hb, ha]
  | .proc _ _ _ scope, _, _, _, _, _, _, _, agree => by
    simp only [targets, List.mem_append] at agree
    simp only [Ir.Code.run]
    exact run_joins c scope _ _ _ _ _ _ _ fun k mem => agree k (.inr mem)
  | .continue_ _, _, _, _, _, _, _, _, _ | .yield _, _, _, _, _, _, _, _, _
  | .ret _ _, _, _, _, _, _, _, _, _ | .revert _ _, _, _, _, _, _, _, _, _
  | .limit .., _, _, _, _, _, _, _, _
  | .stop, _, _, _, _, _, _, _, _ | .panic _, _, _, _, _, _, _, _, _
  | .bubble, _, _, _, _, _, _, _, _ | .deploy, _, _, _, _, _, _, _, _ => rfl

/-- Naming the parameters as the arguments, in turn, binds them. -/
theorem run_lets (c : Ir.Context) (body : Ir.Code) :
    ∀ (ps : List Ir.Var) (args : List Ir.Expr) (s : Ir.Scope) (m : Ir.Machine),
      args.length = ps.length →
      (∀ v ∈ Ir.frees args, v ∉ ps) →
      ((ps.zip args).foldr (fun (p, a) rest => .let_ p a rest) body).run c s m =
        body.run c { s with vars := s.vars.bind ps (args.map (·.eval c s.vars)) } m
  | [], [], _, _, _, _ => rfl
  | p :: ps, a :: as, s, m, len, apart => by
    simp only [List.zip_cons_cons, List.foldr_cons, Ir.Code.run]
    have apart' : ∀ v ∈ Ir.frees as, v ∉ ps := fun v mem notin =>
      apart v (by simp only [Ir.frees, List.flatMap_cons, List.mem_append] at mem ⊢; exact .inr mem)
        (List.mem_cons_of_mem _ notin)
    rw [run_lets c body ps as _ m (by simpa using len) apart']
    have same : as.map (·.eval c (s.vars.set p (a.eval c s.vars))) = as.map (·.eval c s.vars) :=
      Ir.frees_congr c as fun v mem => by
        have : v ≠ p := fun h => apart v (by
          simp only [Ir.frees, List.flatMap_cons, List.mem_append] at mem ⊢; exact .inr mem)
          (h ▸ List.mem_cons_self)
        simp [Ir.Vars.set, this]
    simp only [same, List.map_cons, Ir.Vars.bind, List.headD_cons, List.tail_cons]

/-- What `inlinable` checks, as a property of the code before the jump. -/
structure Fits (j : Ir.Join) (params : List Ir.Var) (body scope : Ir.Code) : Prop where
  plain : Inline.plain scope = true
  once : jumpsTo j scope ≤ 1
  assigns : ∀ v ∈ Inline.assigns scope, v ∉ body.free
  declares : ∀ k ∈ Inline.declares scope, k ≠ j ∧ k ∉ Inline.targets body
  args : ∀ a ∈ Inline.jumpArgs j scope, a.length = params.length ∧ ∀ v ∈ Ir.frees a, v ∉ params

/-- Binding variables the code does not read leaves what it reads. -/
theorem bind_other {ρ : Ir.Vars} {u : Ir.Var} : ∀ (ps : List Ir.Var) (ws : List U256), u ∉ ps →
    ρ.bind ps ws u = ρ u
  | [], _, _ => rfl
  | p :: ps, ws, notin => by
    simp only [Ir.Vars.bind]
    rw [bind_other ps ws.tail (fun h => notin (List.mem_cons_of_mem _ h))]
    have : u ≠ p := fun h => notin (h ▸ List.mem_cons_self)
    simp [Ir.Vars.set, this]

/-- Code without procedures that makes no jump to a join point has none
among its targets. -/
theorem not_mem_targets (j : Ir.Join) : ∀ code : Ir.Code, Inline.plain code = true →
    jumpsTo j code = 0 → j ∉ targets code
  | .let_ _ _ rest, p, z | .sload _ _ _ rest, p, z | .sstore _ _ _ rest, p, z
  | .mload _ _ rest, p, z | .mstore _ _ rest, p, z | .mstore8 _ _ rest, p, z
  | .mcopy _ _ _ rest, p, z | .calldatacopy _ _ _ rest, p, z | .codecopy _ _ _ rest, p, z
  | .returndatacopy _ _ _ rest, p, z | .returndatasize _ rest, p, z | .alloc _ _ rest, p, z
  | .keccak _ _ _ rest, p, z | .log _ _ _ rest, p, z | .call _ _ _ _ _ _ _ _ rest, p, z
  | .create _ _ _ _ _ rest, p, z
  | .extcodesize _ _ rest, p, z | .balance _ _ rest, p, z => not_mem_targets j rest p z
  | .branch _ a b, p, z | .join _ _ a b, p, z => by
    simp only [Inline.plain, Bool.and_eq_true, jumpsTo] at p z
    simp only [targets, List.mem_append, not_or]
    exact ⟨not_mem_targets j a p.1 (by omega), not_mem_targets j b p.2 (by omega)⟩
  | .loop _ _ _ _ a b, p, z => by
    simp only [Inline.plain, Bool.and_eq_true, jumpsTo] at p z
    simp only [targets, List.mem_append, not_or]
    exact ⟨not_mem_targets j a p.1 (by omega), not_mem_targets j b p.2 (by omega)⟩
  | .jump k _, _, z => by
    simp only [jumpsTo] at z
    simp only [targets, List.mem_singleton]
    intro same
    simp [same] at z
  | .proc .., p, _ | .invoke .., p, _ | .yield _, p, _ => by cases p
  | .limit .., _, _
  | .continue_ _, _, _ | .ret _ _, _, _ | .revert _ _, _, _ | .stop, _, _ | .panic _, _, _
  | .bubble, _, _ | .deploy, _, _ => by simp [targets]

/-- `Fits` of the code after a step that sets a variable the body does not
read. -/
theorem Fits.cons {j : Ir.Join} {params : List Ir.Var} {body x rest : Ir.Code} {v : Ir.Var}
    (fits : Fits j params body x) (plain : Inline.plain x = Inline.plain rest)
    (once : jumpsTo j x = jumpsTo j rest) (assigns : Inline.assigns x = v :: Inline.assigns rest)
    (declares : Inline.declares x = Inline.declares rest)
    (args : Inline.jumpArgs j x = Inline.jumpArgs j rest) :
    Fits j params body rest ∧ v ∉ body.free := by
  refine ⟨⟨plain ▸ fits.plain, once ▸ fits.once, fun u mem => ?_, fun k mem => ?_,
    fun a mem => ?_⟩, fits.assigns v (assigns ▸ List.mem_cons_self)⟩
  · exact fits.assigns u (assigns ▸ List.mem_cons_of_mem _ mem)
  · exact fits.declares k (declares ▸ mem)
  · exact fits.args a (args ▸ mem)

/-- `Fits` of the code after a step that sets no variable. -/
theorem Fits.same {j : Ir.Join} {params : List Ir.Var} {body x rest : Ir.Code}
    (fits : Fits j params body x) (plain : Inline.plain x = Inline.plain rest)
    (once : jumpsTo j x = jumpsTo j rest) (assigns : Inline.assigns x = Inline.assigns rest)
    (declares : Inline.declares x = Inline.declares rest)
    (args : Inline.jumpArgs j x = Inline.jumpArgs j rest) : Fits j params body rest :=
  ⟨plain ▸ fits.plain, once ▸ fits.once, fun u mem => fits.assigns u (assigns ▸ mem),
    fun k mem => fits.declares k (declares ▸ mem), fun a mem => fits.args a (args ▸ mem)⟩

/-- Setting a variable the body does not read keeps what it reads. -/
theorem set_other {ρ : Ir.Vars} {s₀ : Ir.Scope} {body : Ir.Code} {v : Ir.Var} (w : U256)
    (notin : v ∉ body.free) (agree : ∀ u ∈ body.free, ρ u = s₀.vars u) :
    ∀ u ∈ body.free, ρ.set v w u = s₀.vars u := by
  intro u mem
  have : u ≠ v := fun h => notin (h ▸ mem)
  simp only [Ir.Vars.set, this, ↓reduceIte]
  exact agree u mem

/-- The code with the jumps to a join point replaced by its body runs as
the code under the join point, from a scope that agrees with the join
point's on what the body reads. -/
theorem run_inlined (c : Ir.Context) (j : Ir.Join) (params : List Ir.Var) (body : Ir.Code)
    (s₀ : Ir.Scope) : ∀ (scope : Ir.Code) (ρ : Ir.Vars) (J J' : Ir.Join → Ir.Target)
      (m : Ir.Machine), Fits j params body scope → (∀ k, k ≠ j → J k = J' k) →
      J' j = (fun args m => body.run c { s₀ with vars := s₀.vars.bind params args } m) →
      (∀ u ∈ body.free, ρ u = s₀.vars u) → (∀ k ∈ targets body, J k = s₀.joins k) →
      (inlined j params body scope).run c ⟨ρ, J, s₀.next, s₀.procs, s₀.back⟩ m =
        scope.run c ⟨ρ, J', s₀.next, s₀.procs, s₀.back⟩ m
  | .let_ v _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT
  | .sload v _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT
  | .returndatasize v rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT
  | .alloc v _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT
  | .extcodesize v _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT
  | .balance v _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT => by
    obtain ⟨fits', notin⟩ := fits.cons (rest := rest) (v := v) rfl rfl rfl rfl rfl
    simp only [inlined, Ir.Code.run]
    exact run_inlined c j params body s₀ rest _ J J' _ fits' agreeJ hJ'
      (set_other _ notin agreeV) hT
  | .mload v _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT
  | .keccak v _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT => by
    obtain ⟨fits', notin⟩ := fits.cons (rest := rest) (v := v) rfl rfl rfl rfl rfl
    simp only [inlined, Ir.Code.run]
    exact Ir.Outcome.touched_congr (run_inlined c j params body s₀ rest _ J J' _ fits' agreeJ
      hJ' (set_other _ notin agreeV) hT)
  | .create v _ _ _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT => by
    obtain ⟨fits', notin⟩ := fits.cons (rest := rest) (v := v) rfl rfl rfl rfl rfl
    simp only [inlined, Ir.Code.run]
    split
    · rfl
    · exact Ir.Outcome.touched_congr (run_inlined c j params body s₀ rest _ J J' _ fits'
        agreeJ hJ' (set_other _ notin agreeV) hT)
  | .call v _ _ _ _ _ _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT => by
    obtain ⟨fits', notin⟩ := fits.cons (rest := rest) (v := v) rfl rfl rfl rfl rfl
    simp only [inlined, Ir.Code.run]
    refine Ir.Outcome.touched_congr ?_
    split
    · rfl
    · exact run_inlined c j params body s₀ rest _ J J' _ fits' agreeJ hJ'
        (set_other _ notin agreeV) hT
  | .sstore _ _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT => by
    simp only [inlined, Ir.Code.run]
    exact run_inlined c j params body s₀ rest _ J J' _
      (fits.same (rest := rest) rfl rfl rfl rfl rfl) agreeJ hJ' agreeV hT
  | .mstore _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT
  | .mstore8 _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT
  | .mcopy _ _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT
  | .calldatacopy _ _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT
  | .codecopy _ _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT
  | .log _ _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT => by
    simp only [inlined, Ir.Code.run]
    exact Ir.Outcome.touched_congr (run_inlined c j params body s₀ rest _ J J' _
      (fits.same (rest := rest) rfl rfl rfl rfl rfl) agreeJ hJ' agreeV hT)
  | .returndatacopy _ _ _ rest, _, J, J', _, fits, agreeJ, hJ', agreeV, hT => by
    simp only [inlined, Ir.Code.run]
    split
    · rfl
    · exact Ir.Outcome.touched_congr (run_inlined c j params body s₀ rest _ J J' _
        (fits.same (rest := rest) rfl rfl rfl rfl rfl) agreeJ hJ' agreeV hT)
  | .branch _ a b, ρ, J, J', m, fits, agreeJ, hJ', agreeV, hT => by
    have plain : Inline.plain a = true ∧ Inline.plain b = true := by
      simpa [Inline.plain] using fits.plain
    have once := fits.once
    simp only [jumpsTo] at once
    have fa : Fits j params body a := ⟨plain.1, by omega,
      fun v mem => fits.assigns v (by simp [Inline.assigns, mem]),
      fun k mem => fits.declares k (by simp [Inline.declares, mem]),
      fun x mem => fits.args x (by simp [Inline.jumpArgs, mem])⟩
    have fb : Fits j params body b := ⟨plain.2, by omega,
      fun v mem => fits.assigns v (by simp [Inline.assigns, mem]),
      fun k mem => fits.declares k (by simp [Inline.declares, mem]),
      fun x mem => fits.args x (by simp [Inline.jumpArgs, mem])⟩
    simp only [inlined, Ir.Code.run]
    split
    · exact run_inlined c j params body s₀ a ρ J J' m fa agreeJ hJ' agreeV hT
    · exact run_inlined c j params body s₀ b ρ J J' m fb agreeJ hJ' agreeV hT
  | .join k ps inner sc, ρ, J, J', m, fits, agreeJ, hJ', agreeV, hT => by
    have plain : Inline.plain inner = true ∧ Inline.plain sc = true := by
      simpa [Inline.plain] using fits.plain
    have once := fits.once
    simp only [jumpsTo] at once
    have fi : Fits j params body inner := ⟨plain.1, by omega,
      fun v mem => fits.assigns v (by simp [Inline.assigns, mem]),
      fun k mem => fits.declares k (by simp [Inline.declares, mem]),
      fun x mem => fits.args x (by simp [Inline.jumpArgs, mem])⟩
    have fs : Fits j params body sc := ⟨plain.2, by omega,
      fun v mem => fits.assigns v (by simp [Inline.assigns, mem]),
      fun k mem => fits.declares k (by simp [Inline.declares, mem]),
      fun x mem => fits.args x (by simp [Inline.jumpArgs, mem])⟩
    have hk := fits.declares k (by simp [Inline.declares])
    have hb : ∀ args m, (inlined j params body inner).run c
        ⟨ρ.bind ps args, J, s₀.next, s₀.procs, s₀.back⟩ m =
          inner.run c ⟨ρ.bind ps args, J', s₀.next, s₀.procs, s₀.back⟩ m := by
      intro args m
      refine run_inlined c j params body s₀ inner _ J J' m fi agreeJ hJ' (fun u mem => ?_) hT
      rw [bind_other ps args fun inPs => fits.assigns u (by simp [Inline.assigns, inPs]) mem]
      exact agreeV u mem
    simp only [inlined, Ir.Code.run, hb]
    refine run_inlined c j params body s₀ sc ρ _ _ m fs (fun k' ne => ?_) ?_ agreeV
      (fun k' mem => ?_)
    · by_cases same : k' = k
      · simp [same]
      · simp [same, agreeJ k' ne]
    · have : j ≠ k := fun h => hk.1 h.symm
      simp only [this, ↓reduceIte]
      exact hJ'
    · have : k' ≠ k := fun h => hk.2 (h ▸ mem)
      simp only [this, ↓reduceIte]
      exact hT k' mem
  | .jump k args, ρ, J, J', m, fits, agreeJ, hJ', agreeV, hT => by
    by_cases same : k = j
    · subst same
      have ⟨len, apart⟩ := fits.args args (by simp [Inline.jumpArgs])
      simp only [inlined, ↓reduceIte, Ir.Code.run]
      rw [run_lets c body params args _ m len apart, hJ']
      let vs := args.map (·.eval c ρ)
      have vars : body.run c ⟨ρ.bind params vs, J, s₀.next, s₀.procs, s₀.back⟩ m =
          body.run c ⟨s₀.vars.bind params vs, J, s₀.next, s₀.procs, s₀.back⟩ m :=
        Ir.Code.run_congr c body (s := ⟨ρ.bind params vs, J, s₀.next, s₀.procs, s₀.back⟩)
          (s' := ⟨s₀.vars.bind params vs, J, s₀.next, s₀.procs, s₀.back⟩)
          (Ir.Vars.agree_bind params _ fun u mem =>
          agreeV u (Ir.mem_unbound.1 mem).1) rfl rfl rfl rfl m
      exact vars.trans (run_joins c body _ J s₀.joins _ _ _ m hT)
    · simp only [inlined, same, ↓reduceIte, Ir.Code.run]
      rw [agreeJ k same]
  | .loop _ index state _ turn after, ρ, J, J', m, fits, agreeJ, hJ', agreeV, hT => by
    have plain : Inline.plain turn = true ∧ Inline.plain after = true := by
      simpa [Inline.plain] using fits.plain
    have once := fits.once
    simp only [jumpsTo] at once
    have notin := not_mem_targets j turn plain.1 (by omega)
    have fa : Fits j params body after := ⟨plain.2, by omega,
      fun v mem => fits.assigns v (by simp [Inline.assigns, mem]),
      fun k mem => fits.declares k (by simp [Inline.declares, mem]),
      fun x mem => fits.args x (by simp [Inline.jumpArgs, mem])⟩
    have hb : ∀ i values (next : Ir.Target) m,
        turn.run c ⟨(ρ.set index i).bind state values, J, next, s₀.procs, s₀.back⟩ m =
          turn.run c ⟨(ρ.set index i).bind state values, J', next, s₀.procs, s₀.back⟩ m :=
      fun i values next m => run_joins c turn _ _ _ _ _ _ m fun k mem =>
        agreeJ k fun h => notin (h ▸ mem)
    have ha : ∀ values m, (inlined j params body after).run c
        ⟨ρ.bind state values, J, s₀.next, s₀.procs, s₀.back⟩ m =
          after.run c ⟨ρ.bind state values, J', s₀.next, s₀.procs, s₀.back⟩ m := by
      intro values m
      refine run_inlined c j params body s₀ after _ J J' m fa agreeJ hJ' (fun u mem => ?_) hT
      rw [bind_other state values fun inState =>
        fits.assigns u (by simp [Inline.assigns, inState]) mem]
      exact agreeV u mem
    simp only [inlined, Ir.Code.run, hb, ha]
  | .proc .., _, _, _, _, fits, _, _, _, _ | .invoke .., _, _, _, _, fits, _, _, _, _
  | .yield _, _, _, _, _, fits, _, _, _, _ => by cases fits.plain
  | .continue_ _, _, _, _, _, _, _, _, _, _ | .ret _ _, _, _, _, _, _, _, _, _, _
  | .revert _ _, _, _, _, _, _, _, _, _, _ | .stop, _, _, _, _, _, _, _, _, _
  | .limit .., _, _, _, _, _, _, _, _, _
  | .panic _, _, _, _, _, _, _, _, _, _ | .bubble, _, _, _, _, _, _, _, _, _
  | .deploy, _, _, _, _, _, _, _, _, _ => rfl

/-- The code `merge` makes of a join point and the code that jumps to it
runs as the join point does. -/
theorem run_merged (c : Ir.Context) (j : Ir.Join) (params : List Ir.Var) (body scope : Ir.Code)
    (s : Ir.Scope) (m : Ir.Machine) :
    (if jumpsTo j scope ≤ 1 then inlinedChecked j params body scope
      else .join j params body scope).run c s m = (Ir.Code.join j params body scope).run c s m := by
  split
  · next once =>
    unfold inlinedChecked
    split
    · next ok =>
      simp only [inlinable, Bool.and_eq_true, List.all_eq_true] at ok
      obtain ⟨⟨⟨plain, assigns⟩, declares⟩, args⟩ := ok
      have fits : Fits j params body scope := ⟨plain, once,
        fun v mem => by simpa using assigns v mem, fun k mem => by simpa using declares k mem,
        fun a mem => by simpa using args a mem⟩
      obtain ⟨ρ, J, N, P, B⟩ := s
      simp only [Ir.Code.run]
      exact run_inlined c j params body ⟨ρ, J, N, P, B⟩ scope ρ J _ m fits
        (fun k ne => by simp [ne]) (by simp) (fun _ _ => rfl) (fun _ _ => rfl)
    · rfl
  · rfl

end Omegyu.Compile.Inline
