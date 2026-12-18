import Omegyu.Compile.Law.Lower.OpsBuilt
import Omegyu.Compile.Law.Lower.Static

/-!
# Division of wide integers only grows the state

The code of `Wide.divide` and `Wide.byOne` names its operands, joins two
paths (`merge`), loops a bit at a time (`repeated`, `turn`) and builds
straight-line code (`byWord`, `exact`, `step`).  Each piece binds fresh
variables and join points only, and hands its continuation words that read
variables named by then; so does the code of every operation on wide
integers (`wideOp_tame`), whatever the leaves of its operands.

Mutation the proof rejects, on 2026-12-13, made to a copy of `merge` with
the proof's text unchanged (the copy unchanged passes):

| Change | Rejected by |
|---|---|
| the join's body reads its parameters shifted by one (the last unbound) | `merge_tame` |
-/

namespace Omegyu.Compile.Sim

open LowerM

theorem BSat.map {α β : Type} {g : Lowering} {f : α → β} {m : Wide.Build α}
    {Q : β → Lowering → Prop} (sat : BSat m g fun a g' => Q (f a) g') : BSat (f <$> m) g Q := by
  rw [map_eq_pure_bind]
  exact BSat.bind (sat.mono fun _ _ _ q => BSat.pure' q)

/-- What exact division shares reads variables named by then. -/
def ExactReads (n : Nat) (e : Wide.Exact) : Prop :=
  Wide.Reads n e.twos ∧ Wide.Reads n e.flip ∧ Wide.Reads n e.inverse

theorem ExactReads.mono {n n' : Nat} {e : Wide.Exact} (r : ExactReads n e) (le : n ≤ n') :
    ExactReads n' e :=
  ⟨r.1.mono le, r.2.1.mono le, r.2.2.mono le⟩

/-! ## Lists of words -/

theorem ReadsAll.sub {n : Nat} {es es' : List Ir.Expr} (r : ReadsAll n es) (sub : es' ⊆ es) :
    ReadsAll n es' :=
  fun e mem => r e (sub mem)

theorem ReadsAll.append {n : Nat} {es es' : List Ir.Expr} (r : ReadsAll n es)
    (r' : ReadsAll n es') : ReadsAll n (es ++ es') := by
  intro e mem
  rcases List.mem_append.1 mem with mem | mem
  · exact r e mem
  · exact r' e mem

theorem ReadsAll.one {n : Nat} {e : Ir.Expr} (r : Wide.Reads n e) : ReadsAll n [e] :=
  ReadsAll.cons r fun _ mem => by cases mem

theorem ReadsAll.replicate {n k : Nat} {e : Ir.Expr} (r : Wide.Reads n e) :
    ReadsAll n (List.replicate k e) := fun _ mem => (List.eq_of_mem_replicate mem) ▸ r

theorem getLastD_reads {n : Nat} {d : Ir.Expr} (rd : Wide.Reads n d) :
    (l : List Ir.Expr) → ReadsAll n l → Wide.Reads n (l.getLastD d)
  | [], _ => rd
  | x :: xs, r => by
    rw [List.getLastD_cons]
    exact getLastD_reads (r x List.mem_cons_self) xs r.tail

theorem headD_reads {n : Nat} {d : Ir.Expr} (rd : Wide.Reads n d) :
    (l : List Ir.Expr) → ReadsAll n l → Wide.Reads n (l.headD d)
  | [], _ => rd
  | x :: _, r => r x List.mem_cons_self

/-- Fresh variables read variables named by then. -/
theorem vars_reads {n v k : Nat} (le : v + k ≤ n) :
    Reads n ((List.range' v k).map Ir.Expr.var) := by
  intro w mem
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 mem
  exact Wide.Reads.var (by have := (List.mem_range'_1.1 hu).2; omega)

theorem moved_reads {n : Nat} {ws : List Ir.Expr} {fill : Ir.Expr} (rw : ReadsAll n ws)
    (rf : Wide.Reads n fill) : ReadsAll n (Wide.moved ws fill) := by
  intro e mem
  unfold Wide.moved at mem
  obtain ⟨⟨w, below⟩, hp, rfl⟩ := List.mem_map.1 mem
  have hw := List.of_mem_zip hp
  refine Wide.Reads.bin.2 ⟨Wide.Reads.bin.2 ⟨Wide.Reads.lit _ _, rw w hw.1⟩,
    Wide.Reads.bin.2 ⟨Wide.Reads.lit _ _, ?_⟩⟩
  rcases List.mem_append.1 hw.2 with h | h
  · exact rw below (List.mem_of_mem_drop h)
  · rw [List.mem_singleton.1 h]
    exact rf

section
variable {g : Lowering}

theorem exact_bsat {d : Ir.Expr} (rd : Wide.Reads g.nextVar d) :
    BSat (Wide.exact d) g fun e g' => ExactReads g'.nextVar e := by
  have lit := Wide.Reads.lit
  have bin := @Wide.Reads.bin
  unfold Wide.exact
  refine BSat.bind (BSat.name ((bin).2 ⟨rd, (bin).2 ⟨lit _ _, rd⟩⟩) fun twos g₁ le₁ rt => ?_)
  refine BSat.bind (BSat.name ((bin).2 ⟨rd.mono le₁, rt⟩) fun odd g₂ le₂ ro => ?_)
  have rt₂ := rt.mono le₂
  refine BSat.bind (BSat.name ((bin).2 ⟨(bin).2 ⟨(bin).2 ⟨lit _ _, rt₂⟩, rt₂⟩, lit _ _⟩)
    fun flip g₃ le₃ rf => ?_)
  have ro₃ := ro.mono le₃
  refine BSat.bind (BSat.name ((bin).2 ⟨(bin).2 ⟨lit _ _, ro₃⟩, lit _ _⟩)
    fun inv g₄ le₄ ri => ?_)
  refine BSat.bind ((BSat.forIn _ _ (fun _ inv' g' => g₄.nextVar ≤ g'.nextVar ∧
      Wide.Reads g'.nextVar inv') ?_ ⟨Nat.le_refl _, ri⟩).mono fun _ g₅ _ ⟨le₅, ri'⟩ => ?_)
  · intro _ _ inv' g' ⟨le', ri'⟩
    have ro' := ro₃.mono (Nat.le_trans le₄ le')
    exact BSat.bind (BSat.name ((bin).2 ⟨ri', (bin).2 ⟨lit _ _, (bin).2 ⟨ro', ri'⟩⟩⟩)
      fun _ g'' le'' r => BSat.pure' ⟨_, rfl, Nat.le_trans le' le'', r⟩)
  · exact BSat.pure' ⟨rt₂.mono (Nat.le_trans le₃ (Nat.le_trans le₄ le₅)),
      rf.mono (Nat.le_trans le₄ le₅), ri'⟩

theorem wrapped_bsat {d : Ir.Expr} (rd : Wide.Reads g.nextVar d) :
    BSat (Wide.wrapped d) g fun e g' => Wide.Reads g'.nextVar e := by
  unfold Wide.wrapped
  exact BSat.name_reads (Wide.Reads.bin.2 ⟨Wide.Reads.bin.2 ⟨Wide.Reads.lit _ _, rd⟩, rd⟩)

theorem remainder_bsat {base d high low : Ir.Expr} (rb : Wide.Reads g.nextVar base)
    (rd : Wide.Reads g.nextVar d) (rh : Wide.Reads g.nextVar high)
    (rl : Wide.Reads g.nextVar low) :
    BSat (Wide.remainder base d high low) g fun e g' => Wide.Reads g'.nextVar e := by
  unfold Wide.remainder
  exact BSat.name_reads (Wide.Reads.tern.2 ⟨Wide.Reads.tern.2 ⟨rh, rb, rd⟩, rl, rd⟩)

theorem step_bsat {e : Wide.Exact} {high low rem : Ir.Expr} (re : ExactReads g.nextVar e)
    (rh : Wide.Reads g.nextVar high) (rl : Wide.Reads g.nextVar low)
    (rr : Wide.Reads g.nextVar rem) :
    BSat (Wide.step e high low rem) g fun q g' => Wide.Reads g'.nextVar q := by
  have bin := @Wide.Reads.bin
  unfold Wide.step
  refine BSat.bind (BSat.name ((bin).2 ⟨rl, rr⟩) fun lo g₁ le₁ rlo => ?_)
  have hi : Wide.Reads g₁.nextVar (.bin .sub high (.bin .lt low rem)) :=
    ((bin).2 ⟨rh, (bin).2 ⟨rl, rr⟩⟩).mono le₁
  have re₁ := re.mono le₁
  refine BSat.bind (BSat.name ((bin).2 ⟨(bin).2 ⟨rlo, re₁.1⟩, (bin).2 ⟨hi, re₁.2.1⟩⟩)
    fun sh g₂ le₂ rs => ?_)
  exact BSat.name_reads ((bin).2 ⟨rs, re₁.2.2.mono le₂⟩)

/-- The loop of `byWord`, whatever exact division it shares. -/
theorem byWordLoop_bsat {e : Option Wide.Exact} {base d top r : Ir.Expr} {rest : List Ir.Expr}
    (re : ∀ x, e = some x → ExactReads g.nextVar x) (rb : Wide.Reads g.nextVar base)
    (rd : Wide.Reads g.nextVar d) (rt : Wide.Reads g.nextVar top)
    (rr : Wide.Reads g.nextVar r) (rx : ReadsAll g.nextVar rest) :
    BSat (do
      let mut r := r
      let mut qs : List Ir.Expr := [.bin .div top d]
      for low in rest do
        let low ← Wide.name low
        let rem ← Wide.remainder base d r low
        if let some e := e then qs := qs ++ [← Wide.step e r low rem]
        r := rem
      return (qs, r) : Wide.Build (List Ir.Expr × Ir.Expr)) g fun r g' =>
      ReadsAll g'.nextVar r.1 ∧ Wide.Reads g'.nextVar r.2 := by
  refine BSat.bind ((BSat.forIn _ _ (fun _ st g' => g.nextVar ≤ g'.nextVar ∧
      Wide.Reads g'.nextVar st.1 ∧ ReadsAll g'.nextVar st.2) ?_
      ⟨Nat.le_refl _, rr, ReadsAll.one (Wide.Reads.bin.2 ⟨rt, rd⟩)⟩).mono
    fun _ g₁ _ ⟨_, r₁, q₁⟩ => BSat.pure' ⟨q₁, r₁⟩)
  intro i hi st g' ⟨le', rr', rq'⟩
  refine BSat.bind (BSat.name ((rx _ (List.getElem_mem hi)).mono le') fun low g₁ le₁ rl => ?_)
  have le := Nat.le_trans le' le₁
  refine BSat.bind ((remainder_bsat (rb.mono le) (rd.mono le) (rr'.mono le₁) rl).mono
    fun rem g₂ le₂ rm => ?_)
  split
  · next x =>
    refine BSat.bind ((step_bsat ((re x rfl).mono (Nat.le_trans le le₂)) (rr'.mono
      (Nat.le_trans le₁ le₂)) (rl.mono le₂) rm).mono fun q g₃ le₃ rq => ?_)
    refine BSat.pure' ⟨_, rfl, Nat.le_trans le (Nat.le_trans le₂ le₃), rm.mono le₃,
      fun w mem => ?_⟩
    rcases List.mem_append.1 mem with mem | mem
    · exact (rq' w mem).mono (Nat.le_trans le₁ (Nat.le_trans le₂ le₃))
    · rw [List.mem_singleton.1 mem]
      exact rq
  · exact BSat.pure' ⟨_, rfl, Nat.le_trans le le₂, rm, rq'.mono (Nat.le_trans le₁ le₂)⟩

/-- The quotient's limbs and the remainder of limbs by a word read
variables named by the end. -/
theorem byWord_bsat {quotient : Bool} {xs : List Ir.Expr} {d : Ir.Expr}
    (rx : ReadsAll g.nextVar xs) (rd : Wide.Reads g.nextVar d) :
    BSat (Wide.byWord quotient xs d) g fun r g' =>
      ReadsAll g'.nextVar r.1 ∧ Wide.Reads g'.nextVar r.2 := by
  unfold Wide.byWord
  split
  · exact BSat.pure' ⟨(fun _ mem => by cases mem), Wide.Reads.lit _ _⟩
  · next top rest =>
    refine BSat.bind (BSat.name (rx top List.mem_cons_self) fun t g₁ le₁ rt => ?_)
    have rd₁ := rd.mono le₁
    refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨rt, rd₁⟩) fun r g₂ le₂ rr => ?_)
    have rt₂ := rt.mono le₂
    have rd₂ := rd₁.mono le₂
    split
    · exact BSat.pure' ⟨ReadsAll.cons (Wide.Reads.bin.2 ⟨rt₂, rd₂⟩) (fun _ mem => by cases mem),
        rr⟩
    · refine BSat.bind ((wrapped_bsat rd₂).mono fun base g₃ le₃ rb => ?_)
      have rx₃ : ReadsAll g₃.nextVar rest :=
        rx.tail.mono (Nat.le_trans le₁ (Nat.le_trans le₂ le₃))
      split
      · refine BSat.bind (BSat.map ((exact_bsat (rd₂.mono le₃)).mono fun x g₄ le₄ re => ?_))
        exact byWordLoop_bsat (e := some x) (base := base) (d := d) (top := t) (r := r)
          (rest := rest) (fun _ same => Option.some.inj same ▸ re) (rb.mono le₄)
          ((rd₂.mono le₃).mono le₄) ((rt₂.mono le₃).mono le₄) ((rr.mono le₃).mono le₄)
          (rx₃.mono le₄)
      · exact BSat.bind (BSat.pure' (byWordLoop_bsat (e := none) (base := base) (d := d)
          (top := t) (r := r) (rest := rest) (fun _ same => nomatch same) rb
          (rd₂.mono le₃) (rt₂.mono le₃) (rr.mono le₃) rx₃))

end

/-! ## Code with join points and loops -/

/-- A jump to a join point grows nothing. -/
theorem jump_tame (g : Lowering) (j : Ir.Join) : Tame g fun ws => pure (.jump j ws) :=
  fun _ _ _ _ => Sat.pure' trivial

/-- Code two paths lead to grows the state when its continuation and its
paths do. -/
theorem merge_tame {words : Nat} {use : Use} {paths : Use → Bool → LowerM Ir.Code}
    {g : Lowering} (tame : Tame g use)
    (each : ∀ (j : Ir.Join) (g₁ : Lowering), g.Le g₁ →
      Sat (paths (fun ws => pure (.jump j ws)) true) g₁ fun _ _ => True) :
    Sat (merge words use false paths) g fun _ _ => True := by
  unfold merge
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Sat.bind (Omegyu.Compile.Sim.Sat.freshVars_le fun g₁ le₁ next => ?_)
  refine Sat.bind (Sat.le ((tame _ g₁ le₁ (vars_reads (Nat.le_of_eq next.symm))).mono
    fun _ g₂ _ le₂ => ?_))
  refine Sat.bind (Sat.freshJoin' (Sat.then (each _ _ ?_)))
  exact (le₁.trans le₂).trans ⟨Nat.le_refl _, Nat.le_succ _, Nat.le_refl _, rfl⟩

/-- A loop grows the state when its turn and what follows it do. -/
theorem repeated_tame {count : Ir.Expr} {init : List Ir.Expr}
    {turn : Ir.Expr → List Ir.Expr → Use → LowerM Ir.Code} {use : Use} {g : Lowering}
    (each : ∀ (g₁ : Lowering) (index : Ir.Var) (state : List Ir.Var), g.Le g₁ →
      index < g₁.nextVar → Reads g₁.nextVar (state.map .var) →
      Sat (turn (.var index) (state.map .var) fun next => pure (.continue_ next)) g₁
        fun _ _ => True)
    (tame : Tame g use) : Sat (repeated count init turn use) g fun _ _ => True := by
  unfold repeated
  refine Sat.bind (Omegyu.Compile.Sim.Sat.freshVar_le fun g₁ le₁ n₁ => ?_)
  refine Sat.bind (Omegyu.Compile.Sim.Sat.freshVars_le fun g₂ le₂ n₂ => ?_)
  refine Sat.bind (Sat.le ((each g₂ _ _ (le₁.trans le₂)
    (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq n₁.symm))
      le₂.vars) (vars_reads (Nat.le_of_eq n₂.symm))).mono fun _ g₃ _ le₃ => ?_))
  exact Sat.then (tame _ g₃ ((le₁.trans le₂).trans le₃)
    (vars_reads (Nat.le_trans (Nat.le_of_eq n₂.symm) le₃.vars)))

/-- A turn of division a bit at a time grows the state. -/
theorem turn_tame {ys r z : List Ir.Expr} {next : Use} {g : Lowering}
    (ry : ReadsAll g.nextVar ys) (rr : ReadsAll g.nextVar r) (rz : ReadsAll g.nextVar z)
    (tame : Tame g next) : Sat (Wide.turn ys r z next) g fun _ _ => True := by
  have lit := Wide.Reads.lit
  unfold Wide.turn
  refine code_tame ?_
  refine BSat.bind ((BSat.mapM_name r rr).mono fun r' g₁ le₁ rr' => ?_)
  refine BSat.bind ((BSat.mapM_name z (rz.mono le₁)).mono fun z' g₂ le₂ rz' => ?_)
  refine BSat.bind ((BSat.mapM_name _ (moved_reads (rr'.mono le₂)
    (headD_reads (lit _ _) z' rz'))).mono fun r'' g₃ le₃ rr'' => ?_)
  refine BSat.bind ((BSat.mapM_name _ (moved_reads (rz'.mono le₃) (lit _ _))).mono
    fun z'' g₄ le₄ rz'' => ?_)
  have ry₄ : ReadsAll g₄.nextVar ys :=
    ry.mono (Nat.le_trans le₁ (Nat.le_trans le₂ (Nat.le_trans le₃ le₄)))
  refine BSat.bind (BSat.name (Wide.Reads.un.2 (Wide.less_reads _ _ (rr''.mono le₄) ry₄))
    fun taken g₅ le₅ rt => ?_)
  refine BSat.pure' fun le => ?_
  have rr₅ := (rr''.mono le₄).mono le₅
  have rz₅ := rz''.mono le₅
  have bottom := getLastD_reads (d := Compile.lit 0) (lit _ _) _ rz₅
  refine Sat.bind (Sat.le ((code_tame ((difference_bsat _ _ _ rr₅.reverse (ry₄.mono le₅).reverse
    (lit _ _)).mono fun ⟨rem, _⟩ g₆ le₆ ⟨rrem, _⟩ le' => tame _ g₆ (le.trans le') ?_)).mono
      fun _ g₇ _ le₇ => ?_))
  · exact Sat.then (tame _ g₇ (le.trans le₇) ((rr₅.append rz₅).mono le₇.vars))
  · exact (rrem.reverse.append ((rz₅.sub (List.dropLast_subset _)).mono le₆)).append
      (ReadsAll.one (Wide.Reads.bin.2 ⟨bottom.mono le₆, lit _ _⟩))

/-- Division a bit at a time grows the state. -/
theorem bitwise_tame {quotient : Bool} {xs ys : List Ir.Expr} {use : Use} {g : Lowering}
    (ry : ReadsAll g.nextVar ys) (tame : Tame g use) :
    Sat (Wide.bitwise quotient xs ys use) g fun _ _ => True := by
  unfold Wide.bitwise
  refine repeated_tame (fun g₁ _ state le₁ _ rs => turn_tame (ry.mono le₁.vars)
    (ReadsAll.sub rs (List.take_subset _ _)) (ReadsAll.sub rs (List.drop_subset _ _))
    fun _ _ _ _ => Sat.pure' trivial) fun ws g₁ le₁ rws => tame _ g₁ le₁ ?_
  split
  · exact ReadsAll.sub rws (List.drop_subset _ _)
  · exact ReadsAll.sub rws (List.take_subset _ _)

/-- Division by the lowest limb grows the state, for any continuation of
its quotient and remainder that keeps their reads. -/
theorem byLimb_tame {quotient : Bool} {xs : List Ir.Expr} {d : Ir.Expr} {g : Lowering}
    (rx : ReadsAll g.nextVar xs) (rd : Wide.Reads g.nextVar d)
    (k : List Ir.Expr → Ir.Expr → List Ir.Expr)
    (rk : ∀ n qs r, ReadsAll n qs → Wide.Reads n r → Reads n (k qs r)) {use : Use}
    (tame : Tame g use) :
    Sat ((Wide.byWord quotient xs d).code fun (qs, r) => use (k qs r)) g fun _ _ => True :=
  code_tame ((byWord_bsat rx rd).mono fun ⟨qs, r⟩ g₁ _ ⟨rq, rr⟩ le =>
    tame _ g₁ le (rk _ qs r rq rr))

/-- The quotient or remainder of wide integers grows the state. -/
theorem divide_tame {quotient : Bool} {xs ys : List Ir.Expr} {use : Use} {g : Lowering}
    (rx : ReadsAll g.nextVar xs) (ry : ReadsAll g.nextVar ys) (tame : Tame g use) :
    Sat (Wide.divide quotient xs ys use) g fun _ _ => True := by
  unfold Wide.divide
  refine namedAll_tame xs rx fun xs' g₁ le₁ rxs => namedAll_tame ys (ry.mono le₁.vars)
    fun ys' g₂ le₂ rys => ?_
  have rxs₂ : ReadsAll g₂.nextVar xs' := ReadsAll.mono rxs le₂.vars
  have rd : Wide.Reads g₂.nextVar (ys'.getLastD (Compile.lit 0)) :=
    getLastD_reads (Wide.Reads.lit _ _) _ rys
  have rk : ∀ n qs r, ReadsAll n qs → Wide.Reads n r → Reads n (if quotient then qs
      else List.replicate (xs'.length - 1) (Compile.lit 0) ++ [r]) := by
    intro n qs r rq rr
    split
    · exact rq
    · exact (ReadsAll.replicate (Wide.Reads.lit _ _)).append (ReadsAll.one rr)
  have byLimb : ∀ (u : Use) (g₃ : Lowering), g₂.Le g₃ → Tame g₃ u →
      Sat ((Wide.byWord quotient xs' (ys'.getLastD (Compile.lit 0))).code fun (qs, r) =>
        u (if quotient then qs else List.replicate (xs'.length - 1) (Compile.lit 0) ++ [r]))
        g₃ fun _ _ => True :=
    fun u g₃ le₃ t => byLimb_tame (rxs₂.mono le₃.vars) (rd.mono le₃.vars) (fun qs r =>
      if quotient then qs else List.replicate (xs'.length - 1) (Compile.lit 0) ++ [r]) rk t
  have tame₂ : Tame g₂ use := tame.mono (le₁.trans le₂)
  simp only []
  split
  · exact Sat.then (byLimb use g₂ (.refl _) tame₂)
  · refine Sat.then (merge_tame tame₂ fun j g₃ le₃ => ?_)
    refine Sat.bind (Sat.le ((bitwise_tame (ReadsAll.mono rys le₃.vars) (jump_tame _ j)).mono
      fun _ g₄ _ le₄ => ?_))
    exact Sat.then (byLimb _ g₄ (le₃.trans le₄) (jump_tame _ j))

/-- The quotient of a wide integer by a word grows the state. -/
theorem byOne_tame {xs : List Ir.Expr} {d : Ir.Expr} {use : Use} {g : Lowering}
    (rx : ReadsAll g.nextVar xs) (rd : Wide.Reads g.nextVar d) (tame : Tame g use) :
    Sat (Wide.byOne xs d use) g fun _ _ => True := by
  have lit := Wide.Reads.lit
  unfold Wide.byOne
  refine namedAll_tame xs rx fun xs' g₁ le₁ rxs =>
    named_tame (rd.mono le₁.vars) fun d' g₂ le₂ rd' => ?_
  have rxs₂ : ReadsAll g₂.nextVar xs' := ReadsAll.mono rxs le₂.vars
  have high := Wide.Shift.getD_reads (dflt := Compile.lit 0) (lit _ _) _ rxs₂ (xs'.length - 2)
  have low := getLastD_reads (d := Compile.lit 0) (lit _ _) _ rxs₂
  refine Sat.then (merge_tame (tame.mono (le₁.trans le₂)) fun j g₃ le₃ => ?_)
  have v := le₃.vars
  refine Sat.bind (Sat.le ((code_tame ?_).mono fun _ g₄ _ le₄ => ?_))
  · refine BSat.bind ((wrapped_bsat (rd'.mono v)).mono fun base g₅ le₅ rb => ?_)
    refine BSat.bind ((exact_bsat ((rd'.mono v).mono le₅)).mono fun e g₆ le₆ re => ?_)
    have v₆ := Nat.le_trans v (Nat.le_trans le₅ le₆)
    refine BSat.bind ((remainder_bsat (rb.mono le₆) (rd'.mono v₆) (high.mono v₆)
      (low.mono v₆)).mono fun rem g₇ le₇ rr => ?_)
    have v₇ := Nat.le_trans v₆ le₇
    exact (step_bsat (re.mono le₇) (high.mono v₇) (low.mono v₇) rr).mono fun _ g₈ _ rq le' =>
      jump_tame _ j _ g₈ le' (ReadsAll.one rq)
  · exact Sat.then (jump_tame _ j _ g₄ (le₃.trans le₄) (ReadsAll.one (Wide.Reads.bin.2
      ⟨(low.mono v).mono le₄.vars, (rd'.mono v).mono le₄.vars⟩)))

/-- The code of every operation on wide integers grows the state, whatever
the leaves of its operands. -/
theorem wideOp_tame {k : Nat} {β γ : Ty} (op : WideOp k β γ) {xs ys : List Ir.Expr}
    {g : Lowering} (rx : ReadsAll g.nextVar xs) (ry : ReadsAll g.nextVar ys) {use : Use}
    (tame : Tame g use) : Sat (Wide.lower op xs ys use) g fun _ _ => True := by
  unfold Wide.lower
  refine Sat.ite' (fun _ => ?_) fun _ => Sat.throw'
  cases h : joinFree op
  · cases op <;> simp only [joinFree, Bool.true_eq_false] at h <;> simp only [Wide.binOp]
    · exact divide_tame rx ry tame
    · exact divide_tame rx ry tame
    · exact Sat.bind (oneWord_sat fun a same =>
        byOne_tame rx (by subst same; exact ry a List.mem_cons_self) tame)
  · exact joinFree_tame op h rx ry tame

end Omegyu.Compile.Sim
