import Omegyu.Ir.Law.Free
import Omegyu.Ir.Pass.Outline

/-!
# Sharing keeps what code does

Code that `Outline.valid` accepts does what the original does, from every
machine and in every scope: `Outline.valid_sound`.  So shared code does what
the code did, whatever the search returned: `Code.run_share`.

The proof runs the walk's induction on two scopes that its state relates
(`Outline.Rel`): what each variable of the candidate is in the original,
which join points and loops do the same, that each procedure the candidate
declares is its entry's body, and, for each frame, that yielding resumes
the code after the invocation in a scope so related.

Mutations of `Pass/Outline/Valid.lean`, each made, seen to be rejected
here and undone on 2026-12-13:

| Mutation | Rejected at |
|---|---|
| a store to memory checks its offset and not its value | `walk_sound`, case `mstore` |
| a `yield` binds its results to the invocation's names in reverse | `walk_sound`, case `yield` |
| a binding of the original leaves the frames' renamings as they were | `walk_sound`, case `let_` |
| a pair of join points is taken when the candidate's alone matches | `agree_cons` |
| the original setting a variable keeps the candidate's of that name equal to it | `Ren.real_kill` |
-/

namespace Omegyu.Ir.Outline

section

variable (c : Context)

/-! ## Renamings -/

/-- What a renaming says of two sets of variables: each listed variable of
the candidate holds what its expression is in the original, and, when the
names are the same, each other one not lost holds the original's. -/
def Ren.Real (r : Ren) (ρC ρO : Vars) : Prop :=
  (∀ p ∈ r.map, ρC p.1 = p.2.eval c ρO) ∧ (r.same = true → ∀ v, v ∉ r.lost → ρC v = ρO v)

private theorem mem_of_lookup {l : List (Var × Expr)} {v : Var} {e : Expr}
    (found : l.lookup v = some e) : (v, e) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at found
  | cons p l ih =>
    obtain ⟨k, b⟩ := p
    simp only [List.lookup] at found
    split at found
    · next same =>
      cases found
      rw [beq_iff_eq] at same
      subst same
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih found)

private theorem set_ne {ρ : Vars} {v u : Var} (w : U256) (other : u ≠ v) : ρ.set v w u = ρ u := by
  simp [Vars.set, other]

namespace Ren

variable {c}

theorem find_sound {r : Ren} {ρC ρO : Vars} (real : r.Real c ρC ρO) {v : Var} {e : Expr}
    (found : r.find v = some e) : ρC v = e.eval c ρO := by
  unfold find at found
  split at found
  · next hl =>
    cases found
    exact real.1 _ (mem_of_lookup hl)
  · split at found
    · next keep =>
      cases found
      have keep : r.same = true ∧ v ∉ r.lost := by simpa using keep
      exact real.2 keep.1 v keep.2
    · cases found

/-- An expression of the candidate has the value of what it is in the original. -/
theorem expr_sound {r : Ren} {ρC ρO : Vars} (real : r.Real c ρC ρO) :
    ∀ {e' e : Expr}, r.expr e' = some e → e'.eval c ρC = e.eval c ρO := by
  intro e'
  induction e' with
  | lit w =>
    intro e found
    cases found
    rfl
  | var v => exact fun found => find_sound real found
  | env x =>
    intro e found
    cases found
    rfl
  | input op x ih | un op x ih =>
    intro e found
    simp only [expr, Option.map_eq_some_iff] at found
    obtain ⟨x0, hx, rfl⟩ := found
    simp only [Expr.eval, ih hx]
  | bin op x y ihx ihy =>
    intro e found
    simp only [expr] at found
    split at found
    · next x0 y0 hx hy =>
      cases found
      simp only [Expr.eval, ihx hx, ihy hy]
    · cases found
  | tern op x y z ihx ihy ihz =>
    intro e found
    simp only [expr] at found
    split at found
    · next x0 y0 z0 hx hy hz =>
      cases found
      simp only [Expr.eval, ihx hx, ihy hy, ihz hz]
    · cases found

/-- Expressions of the candidate have the values of what they are in the original. -/
theorem exprs_sound {r : Ren} {ρC ρO : Vars} (real : r.Real c ρC ρO) :
    ∀ {es' es : List Expr}, r.exprs es' = some es →
      es'.map (Expr.eval c ρC) = es.map (Expr.eval c ρO) := by
  intro es'
  induction es' with
  | nil =>
    intro es found
    cases found
    rfl
  | cons e' es' ih =>
    intro es found
    simp only [exprs] at found
    split at found
    · next x xs hx hxs =>
      cases found
      simp only [List.map_cons, expr_sound real hx, ih hxs]
    · cases found

theorem real_empty (ρC ρO : Vars) : Ren.Real c {} ρC ρO :=
  ⟨fun _ h => (nomatch h), fun h => (nomatch h)⟩

theorem real_id (ρ : Vars) : Ren.id.Real c ρ ρ :=
  ⟨fun _ h => (nomatch h), fun _ _ _ => rfl⟩

/-- The original setting a variable keeps what the renaming says once it is killed. -/
theorem real_kill {r : Ren} {ρC ρO : Vars} (real : r.Real c ρC ρO) (a : Var) (w : U256) :
    (r.kill a).Real c ρC (ρO.set a w) := by
  refine ⟨fun p hp => ?_, fun same v lost => ?_⟩
  · have hp : p ∈ r.map ∧ a ∉ p.2.free := by simpa [kill] using hp
    rw [real.1 p hp.1]
    exact Expr.eval_congr c p.2 fun u hu =>
      (set_ne w fun h : u = a => hp.2 (by subst h; exact hu)).symm
  · simp only [kill, List.mem_cons, not_or] at lost
    rw [set_ne w lost.1]
    exact real.2 same v lost.2

theorem real_kills {r : Ren} {ρC ρO : Vars} (real : r.Real c ρC ρO) (vs : List Var)
    (ws : List U256) : (r.kills vs).Real c ρC (ρO.bind vs ws) := by
  induction vs generalizing r ρO ws with
  | nil => exact real
  | cons v vs ih => exact ih (real_kill real v (ws.headD 0)) ws.tail

/-- The candidate setting a variable to what an expression is in the
original keeps what the renaming says once it is pushed. -/
theorem real_push {r : Ren} {ρC ρO : Vars} (real : r.Real c ρC ρO) (v : Var) {e : Expr}
    {w : U256} (value : e.eval c ρO = w) : (r.push v e).Real c (ρC.set v w) ρO := by
  have kept : ∀ p ∈ r.map.filter (·.1 != v), ρC.set v w p.1 = p.2.eval c ρO := by
    intro p hp
    simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
    rw [set_ne w hp.2]
    exact real.1 p hp.1
  unfold push
  split
  · next same =>
    refine ⟨kept, fun _ u lost => ?_⟩
    by_cases hu : u = v
    · subst hu
      rw [same.2] at value
      simp only [Vars.set]
      exact value.symm
    · simp only [List.mem_filter, bne_iff_ne, ne_eq, hu, not_false_eq_true, and_true] at lost
      rw [set_ne w hu]
      exact real.2 same.1 u lost
  · refine ⟨fun p hp => ?_, fun same u lost => ?_⟩
    · simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · simp only [Vars.set]
        exact value.symm
      · exact kept p hp
    · simp only [List.mem_cons, not_or] at lost
      rw [set_ne w lost.1]
      exact real.2 same u lost.2

theorem real_pushes {r : Ren} {ρC ρO : Vars} (real : r.Real c ρC ρO) :
    ∀ {vs : List Var} {es : List Expr}, vs.length = es.length →
      (r.pushes vs es).Real c (ρC.bind vs (es.map (Expr.eval c ρO))) ρO := by
  intro vs
  induction vs generalizing r ρC with
  | nil =>
    intro es _
    exact real
  | cons v vs ih =>
    intro es same
    cases es with
    | nil => cases same
    | cons e es =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at same
      exact ih (real_push real v rfl) same

/-- Both binding variables pairwise to the same words keeps what the
renaming says once they are bound in it. -/
theorem real_binds {r : Ren} {ρC ρO : Vars} (real : r.Real c ρC ρO) :
    ∀ {vs' vs : List Var}, vs'.length = vs.length → ∀ ws : List U256,
      (r.binds vs' vs).Real c (ρC.bind vs' ws) (ρO.bind vs ws) := by
  intro vs'
  induction vs' generalizing r ρC ρO with
  | nil =>
    intro vs same ws
    cases vs with
    | nil => exact real
    | cons => cases same
  | cons v' vs' ih =>
    intro vs same ws
    cases vs with
    | nil => cases same
    | cons v vs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at same
      have value : (Expr.var v).eval c (ρO.set v (ws.headD 0)) = ws.headD 0 := by
        simp [Expr.eval, Vars.set]
      exact ih (real_push (real_kill real v (ws.headD 0)) v' value) same ws.tail

end Ren

/-! ## Join points and procedures -/

/-- What pairs of join points say: each pair names targets that do the same. -/
def Agree (L : List (Join × Join)) (JC JO : Join → Target) : Prop :=
  ∀ a b, pairs L a b = true → JC a = JO b

theorem agree_nil (JC JO : Join → Target) : Agree [] JC JO := fun _ _ h => by cases h

theorem agree_cons {L : List (Join × Join)} {JC JO : Join → Target} (agree : Agree L JC JO)
    (j' j : Join) {tC tO : Target} (same : tC = tO) :
    Agree ((j', j) :: L) (fun i => if i = j' then tC else JC i)
      (fun i => if i = j then tO else JO i) := by
  intro a b h
  simp only [pairs] at h
  split at h
  · simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [same]
  · next none =>
    simp only [not_or] at none
    simp only [Ne.symm none.1, Ne.symm none.2, ite_false]
    exact agree a b h

/-- What invoking a procedure does. -/
def routine (ps : List Var) (body : Code) (P : Proc → Routine) : Routine :=
  fun args back m => body.run c { vars := Vars.bind (fun _ => 0) ps args, procs := P, back } m

/-- What the candidate's procedures are: each entry's routine, in the
procedures declared around it. -/
def Holds : List Entry → (Proc → Routine) → Prop
  | [], _ => True
  | (q, ps, body) :: T, P =>
    ∃ P', P = (fun x => if x = q then routine c ps body P' else P' x) ∧ Holds T P'

theorem holds_lookup {T : List Entry} {P : Proc → Routine} (holds : Holds c T P) {q : Proc}
    {ps : List Var} {body : Code} {T' : List Entry} (found : lookupProc T q = some (ps, body, T')) :
    ∃ P', P q = routine c ps body P' ∧ Holds c T' P' := by
  induction T generalizing P with
  | nil => cases found
  | cons e T ih =>
    obtain ⟨p, ps0, body0⟩ := e
    obtain ⟨P', rfl, rest⟩ := holds
    simp only [lookupProc] at found
    split at found
    · next same =>
      cases found
      exact ⟨P', by simp [same], rest⟩
    · next other =>
      obtain ⟨P'', hq, h''⟩ := ih rest found
      exact ⟨P'', by simp [Ne.symm other, hq], h''⟩

/-! ## The walk's invariant -/

/-- What an invocation does when its procedure yields, in the scope it was made in. -/
def Frame.resume (f : Frame) (s : Scope) : Target :=
  fun values m => f.rest.run c { s with vars := s.vars.bind f.outs values } m

/-- What the walk's state says of two scopes, besides the frames. -/
def Base (T : List Entry) (r : Ren) (L : List (Join × Join)) (nx : Bool) (sC sO : Scope) : Prop :=
  r.Real c sC.vars sO.vars ∧ Agree L sC.joins sO.joins ∧ (nx = true → sC.next = sO.next) ∧
    Holds c T sC.procs

/-- What the walk's state says of two scopes: each frame is where the
candidate yields to, in a scope of which its state says what the original's
is. -/
def Rel : List Frame → List Entry → Ren → List (Join × Join) → Bool → Scope → Scope → Prop
  | [], T, r, L, nx, sC, sO => Base c T r L nx sC sO
  | f :: fs, T, r, L, nx, sC, sO =>
    Base c T r L nx sC sO ∧
      ∃ sK : Scope, sC.back = f.resume c sK ∧ Rel fs f.procs f.ren f.joins f.loop sK sO

variable {c}

theorem Rel.base {fs : List Frame} {T : List Entry} {r : Ren} {L : List (Join × Join)}
    {nx : Bool} {sC sO : Scope} (rel : Rel c fs T r L nx sC sO) : Base c T r L nx sC sO := by
  cases fs with
  | nil => exact rel
  | cons => exact rel.1

/-- The state at the candidate's scope can change when its frames stay. -/
theorem Rel.update {fs : List Frame} {T T' : List Entry} {r r' : Ren}
    {L L' : List (Join × Join)} {nx nx' : Bool} {sC sC' sO : Scope}
    (rel : Rel c fs T r L nx sC sO) (base : Base c T' r' L' nx' sC' sO)
    (back : sC'.back = sC.back) : Rel c fs T' r' L' nx' sC' sO := by
  cases fs with
  | nil => exact base
  | cons f fs => exact ⟨base, back ▸ rel.2⟩

/-- The original binding variables keeps the state once they are killed. -/
theorem Rel.killO {vs : List Var} {ws : List U256} :
    ∀ {fs : List Frame} {T : List Entry} {r : Ren} {L : List (Join × Join)} {nx : Bool}
      {sC sO : Scope}, Rel c fs T r L nx sC sO →
      Rel c (killFrames fs vs) T (r.kills vs) L nx sC { sO with vars := sO.vars.bind vs ws } := by
  intro fs
  induction fs with
  | nil =>
    intro T r L nx sC sO rel
    obtain ⟨real, agree, next, holds⟩ := rel
    exact ⟨Ren.real_kills real vs ws, agree, next, holds⟩
  | cons f fs ih =>
    intro T r L nx sC sO rel
    obtain ⟨⟨real, agree, next, holds⟩, sK, back, deeper⟩ := rel
    exact ⟨⟨Ren.real_kills real vs ws, agree, next, holds⟩, sK, back, ih deeper⟩

/-- Both binding variables pairwise to the same words keeps the state. -/
theorem Rel.binds {fs : List Frame} {T : List Entry} {r : Ren} {L : List (Join × Join)}
    {nx : Bool} {sC sO : Scope} (rel : Rel c fs T r L nx sC sO) {vs' vs : List Var}
    (same : vs'.length = vs.length) (ws : List U256) :
    Rel c (killFrames fs vs) T (r.binds vs' vs) L nx { sC with vars := sC.vars.bind vs' ws }
      { sO with vars := sO.vars.bind vs ws } := by
  obtain ⟨real, agree, next, holds⟩ := rel.base
  have base : Base c T (r.binds vs' vs) L nx { sC with vars := sC.vars.bind vs' ws }
      { sO with vars := sO.vars.bind vs ws } :=
    ⟨Ren.real_binds real same ws, agree, next, holds⟩
  cases fs with
  | nil => exact base
  | cons f fs =>
    obtain ⟨_, sK, back, deeper⟩ := rel
    exact ⟨base, sK, back, Rel.killO deeper⟩

/-- Both setting a variable to the same word keeps the state. -/
theorem Rel.bind {fs : List Frame} {T : List Entry} {r : Ren} {L : List (Join × Join)}
    {nx : Bool} {sC sO : Scope} (rel : Rel c fs T r L nx sC sO) (v' v : Var) (w : U256) :
    Rel c (killFrames fs [v]) T (r.binds [v'] [v]) L nx { sC with vars := sC.vars.set v' w }
      { sO with vars := sO.vars.set v w } :=
  rel.binds (vs' := [v']) (vs := [v]) rfl [w]

end

/-! ## Soundness -/

/-- Code the walk accepts does what the original does, in two scopes of
which the walk's state says what each other is. -/
theorem walk_sound (c : Context) : ∀ (n : Nat) (T : List Entry) (r : Ren)
    (L : List (Join × Join)) (nx : Bool) (fs : List Frame) (C O : Code) (sC sO : Scope)
    (m : Machine), walk n T r L nx fs C O = true → Rel c fs T r L nx sC sO →
      C.run c sC m = O.run c sO m := by
  intro n
  induction n with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ h
    simp [walk] at h
  | succ n ih =>
    intro T r L nx fs C O sC sO m h rel
    obtain ⟨real, agree, next, holds⟩ := rel.base
    cases C with
    | invoke q args outs rest =>
      simp only [walk] at h
      split at h
      · next ps body T' es found ex =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨len, hw⟩ := h
        obtain ⟨P, hq, hT'⟩ := holds_lookup c holds found
        simp only [Code.run, hq, routine, Ren.exprs_sound real ex]
        exact ih T' _ [] false _ body O _ sO m hw
          ⟨⟨Ren.real_pushes (Ren.real_empty _ _) len, agree_nil _ _, nofun, hT'⟩, sC, rfl, rel⟩
      · cases h
    | yield results =>
      simp only [walk] at h
      split at h
      · next f fs' es ex =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨len, hw⟩ := h
        obtain ⟨_, sK, back, deeper⟩ := rel
        obtain ⟨realK, agreeK, nextK, holdsK⟩ := deeper.base
        simp only [Code.run, back, Frame.resume, Ren.exprs_sound real ex]
        exact ih _ _ _ _ _ _ _ _ _ m hw
          (deeper.update ⟨Ren.real_pushes realK len, agreeK, nextK, holdsK⟩ rfl)
      · cases h
    | let_ v' e' rest' =>
      simp only [walk] at h
      split at h
      · next v e rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨he, hw⟩ := h
        simp only [Code.run, Ren.expr_sound real he]
        exact ih _ _ _ _ _ _ _ _ _ m hw (rel.bind v' v _)
      · cases h
    | sload v' g' k' rest' =>
      simp only [walk] at h
      split at h
      · next v g k rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hk⟩, hw⟩ := h
        simp only [Code.run, Ren.expr_sound real hk]
        exact ih _ _ _ _ _ _ _ _ _ m hw (rel.bind v' v _)
      · cases h
    | sstore g' k' w' rest' =>
      simp only [walk] at h
      split at h
      · next g k w rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hx⟩, hw⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2]
        exact ih _ _ _ _ _ _ _ _ _ _ hw rel
      · cases h
    | mload v' o' rest' =>
      simp only [walk] at h
      split at h
      · next v o rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨he, hw⟩ := h
        simp only [Code.run, Ren.expr_sound real he]
        exact Outcome.touched_congr (ih _ _ _ _ _ _ _ _ _ m hw (rel.bind v' v _))
      · cases h
    | mstore o' w' rest' =>
      simp only [walk] at h
      split at h
      · next o w rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hx, hw⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2]
        exact Outcome.touched_congr (ih _ _ _ _ _ _ _ _ _ _ hw rel)
      · cases h
    | mstore8 o' w' rest' =>
      simp only [walk] at h
      split at h
      · next o w rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hx, hw⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2]
        exact Outcome.touched_congr (ih _ _ _ _ _ _ _ _ _ _ hw rel)
      · cases h
    | mcopy a' b' k' rest' =>
      simp only [walk] at h
      split at h
      · next a b k rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hx, hw⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2.1, hx.2.2]
        exact Outcome.touched_congr (ih _ _ _ _ _ _ _ _ _ _ hw rel)
      · cases h
    | calldatacopy a' b' k' rest' =>
      simp only [walk] at h
      split at h
      · next a b k rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hx, hw⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2.1, hx.2.2]
        exact Outcome.touched_congr (ih _ _ _ _ _ _ _ _ _ _ hw rel)
      · cases h
    | codecopy a' b' k' rest' =>
      simp only [walk] at h
      split at h
      · next a b k rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hx, hw⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2.1, hx.2.2]
        exact Outcome.touched_congr (ih _ _ _ _ _ _ _ _ _ _ hw rel)
      · cases h
    | returndatacopy a' b' k' rest' =>
      simp only [walk] at h
      split at h
      · next a b k rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hx, hw⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2.1, hx.2.2]
        split
        · rfl
        · exact Outcome.touched_congr (ih _ _ _ _ _ _ _ _ _ _ hw rel)
      · cases h
    | returndatasize v' rest' =>
      simp only [walk] at h
      split at h
      · next v rest =>
        simp only [Code.run]
        exact ih _ _ _ _ _ _ _ _ _ m h (rel.bind v' v _)
      · cases h
    | alloc v' k' rest' =>
      simp only [walk] at h
      split at h
      · next v k rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨he, hw⟩ := h
        simp only [Code.run, Ren.expr_sound real he]
        exact ih _ _ _ _ _ _ _ _ _ _ hw (rel.bind v' v _)
      · cases h
    | keccak v' o' k' rest' =>
      simp only [walk] at h
      split at h
      · next v o k rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hx, hw⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2]
        exact Outcome.touched_congr (ih _ _ _ _ _ _ _ _ _ m hw (rel.bind v' v _))
      · cases h
    | log ts' o' k' rest' =>
      simp only [walk] at h
      split at h
      · next ts o k rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hx, hw⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.cons.injEq] at hx
        simp only [Code.run, hx.1, hx.2.1, hx.2.2]
        exact Outcome.touched_congr (ih _ _ _ _ _ _ _ _ _ _ hw rel)
      · cases h
    | create v' w' o' len' salt' rest' =>
      simp only [walk] at h
      split at h
      · next v w o len salt rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hx, hw⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.cons.injEq] at hx
        simp only [Code.run, hx.1, hx.2.1, hx.2.2.1]
        split
        · rfl
        apply Outcome.touched_congr
        have salts := hx.2.2.2
        cases salt' <;> cases salt <;>
          simp only [Option.toList, List.map_cons, List.map_nil, List.cons.injEq,
            reduceCtorEq] at salts
        · exact ih _ _ _ _ _ _ _ _ _ _ hw (rel.bind v' v _)
        · simp only [Option.map, salts.1]
          exact ih _ _ _ _ _ _ _ _ _ _ hw (rel.bind v' v _)
      · cases h
    | call ok' st' t' w' o' k' out' size' rest' =>
      simp only [walk] at h
      split at h
      · next ok st t w o k out size rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, hx⟩, hw⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2]
        refine Outcome.touched_congr ?_
        split
        · rfl
        · exact ih _ _ _ _ _ _ _ _ _ _ hw (rel.bind ok' ok _)
      · cases h
    | extcodesize v' a' rest' =>
      simp only [walk] at h
      split at h
      · next v a rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨he, hw⟩ := h
        simp only [Code.run, Ren.expr_sound real he]
        exact ih _ _ _ _ _ _ _ _ _ m hw (rel.bind v' v _)
      · cases h
    | balance v' a' rest' =>
      simp only [walk] at h
      split at h
      · next v a rest =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨he, hw⟩ := h
        simp only [Code.run, Ren.expr_sound real he]
        exact ih _ _ _ _ _ _ _ _ _ m hw (rel.bind v' v _)
      · cases h
    | branch b' x' y' =>
      simp only [walk] at h
      split at h
      · next b x y =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨hb, hx⟩, hy⟩ := h
        simp only [Code.run, Ren.expr_sound real hb]
        split
        · exact ih _ _ _ _ _ _ _ _ _ m hx rel
        · exact ih _ _ _ _ _ _ _ _ _ m hy rel
      · cases h
    | join j' ps' body' scope' =>
      simp only [walk] at h
      split at h
      · next j ps body scope =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨len, hb⟩, hs⟩ := h
        have targets :
            (fun args m => body'.run c { sC with vars := sC.vars.bind ps' args } m : Target) =
              fun args m => body.run c { sO with vars := sO.vars.bind ps args } m := by
          funext args m
          exact ih _ _ _ _ _ _ _ _ _ m hb (rel.binds len args)
        simp only [Code.run]
        exact ih _ _ _ _ [] _ _ _ _ m hs ⟨real, agree_cons agree j' j targets, next, holds⟩
      · cases h
    | jump j' args' =>
      simp only [walk] at h
      split at h
      · next j args =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hp, ha⟩ := h
        simp only [Code.run, agree j' j hp, Ren.exprs_sound real ha]
      · cases h
    | loop k' i' st' init' body' after' =>
      simp only [walk] at h
      split at h
      · next k i st init body after =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨hx, len⟩, hb⟩, ha⟩ := h
        have hx := Ren.exprs_sound real hx
        simp only [List.map_cons, List.cons.injEq] at hx
        simp only [Code.run, hx.1, hx.2]
        congr 1
        · funext idx values nxt m
          exact ih _ _ _ _ _ _ _ _ _ m hb
            ⟨Ren.real_binds (Ren.real_binds real (vs' := [i']) (vs := [i]) rfl [idx]) len values,
              agree, fun _ => rfl, holds⟩
        · funext values m
          exact ih _ _ _ _ _ _ _ _ _ m ha (rel.binds len values)
      · cases h
    | continue_ xs' =>
      simp only [walk] at h
      split at h
      · next xs =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨hn, hx⟩ := h
        simp only [Code.run, next hn, Ren.exprs_sound real hx]
      · cases h
    | proc => simp [walk] at h
    | stop =>
      simp only [walk] at h
      split at h
      · rfl
      · cases h
    | ret o' k' =>
      simp only [walk] at h
      split at h
      · next o k =>
        simp only [decide_eq_true_eq] at h
        have hx := Ren.exprs_sound real h
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2]
      · cases h
    | revert o' k' =>
      simp only [walk] at h
      split at h
      · next o k =>
        simp only [decide_eq_true_eq] at h
        have hx := Ren.exprs_sound real h
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2]
      · cases h
    | limit b' p' n' =>
      simp only [walk] at h
      split at h
      · next b p n =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, operands⟩ := h
        have hx := Ren.exprs_sound real operands
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hx
        simp only [Code.run, hx.1, hx.2]
      · cases h
    | panic code' =>
      simp only [walk] at h
      split at h
      · next code =>
        simp only [decide_eq_true_eq] at h
        subst h
        rfl
      · cases h
    | bubble =>
      simp only [walk] at h
      split at h
      · rfl
      · cases h
    | deploy =>
      simp only [walk] at h
      split at h
      · rfl
      · cases h

/-- Code the top of the walk accepts does what the original does, in
scopes with the same variables and loop, the candidate's procedures those
of `T`. -/
theorem top_sound (c : Context) (n : Nat) (O : Code) : ∀ (C : Code) (T : List Entry)
    (sC sO : Scope) (m : Machine), top n T C O = true → Holds c T sC.procs →
      sC.vars = sO.vars → sC.next = sO.next → C.run c sC m = O.run c sO m := by
  intro C
  induction C with
  | proc q ps body scope _ ih =>
    intro T sC sO m h holds vars next
    simp only [top] at h
    simp only [Code.run]
    exact ih _ _ _ m h ⟨sC.procs, rfl, holds⟩ vars next
  | _ =>
    intro T sC sO m h holds vars next
    simp only [top] at h
    have real : Ren.id.Real c sC.vars sO.vars := by
      rw [← vars]
      exact Ren.real_id _
    exact walk_sound c _ _ _ _ _ _ _ _ _ _ m h ⟨real, agree_nil _ _, fun _ => next, holds⟩

/-- Code with procedures that `Outline.valid` accepts does what the
original does, from every machine and in every scope. -/
theorem valid_sound (c : Context) {original candidate : Code}
    (accepted : valid original candidate = true) (s : Scope) (m : Machine) :
    candidate.run c s m = original.run c s m :=
  top_sound c _ original candidate [] s s m accepted trivial rfl rfl

end Omegyu.Ir.Outline

namespace Omegyu.Ir.Code

/-- Shared code does what the code did. -/
theorem run_share (c : Context) (prices : Outline.Prices) (code : Code) (s : Scope)
    (m : Machine) : (code.share prices).run c s m = code.run c s m := by
  dsimp only [share]
  split
  · next accepted => exact Outline.valid_sound c accepted s m
  · rfl

end Omegyu.Ir.Code
