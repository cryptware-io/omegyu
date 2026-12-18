import Omegyu.Compile.Law.Lower.OpsSigned
import Omegyu.Compile.Law.Wide

/-!
# Code under construction that only grows the state

`Lower/Wide` builds straight-line code in `Wide.Build`.  `BSat m g Q`:
from the state `g`, the step `m`, when it runs, binds fresh variables only
(`Wide.Grew`), and its result and end satisfy `Q`.  The laws below give the
words of each step's result as reading only variables named by its end, for
any operands that read variables named by its start.  So the code of an
operation on wide integers without a join point (`joinFree`) grows the
state whatever the leaves of its operands (`joinFree_tame`), which
`Wide.*_lands` does not say on a path that panics.

Mutation the proof rejects, on 2026-12-13, made to a copy of
`Wide.ending` with the proof's text unchanged (the copy unchanged passes):

| Change | Rejected by |
|---|---|
| an unchecked ending hands on the overflow word before the limbs | `ending_tame` |

Reads (`v < nextVar`) do not see a word that escapes the scope of its
binding, as from one branch into the other: `Wide.*_lands` rejects that.
-/

namespace Omegyu.Compile.Sim

open LowerM

/-- Words that read only variables below `n`, one by one. -/
def ReadsAll (n : Nat) (es : List Ir.Expr) : Prop := ∀ e ∈ es, Wide.Reads n e

theorem ReadsAll.mono {n n' : Nat} {es : List Ir.Expr} (r : ReadsAll n es) (le : n ≤ n') :
    ReadsAll n' es :=
  fun e mem => (r e mem).mono le

theorem ReadsAll.tail {n : Nat} {e : Ir.Expr} {es : List Ir.Expr} (r : ReadsAll n (e :: es)) :
    ReadsAll n es :=
  fun e' mem => r e' (.tail _ mem)

theorem ReadsAll.cons {n : Nat} {e : Ir.Expr} {es : List Ir.Expr} (r : Wide.Reads n e)
    (rs : ReadsAll n es) : ReadsAll n (e :: es) := by
  intro e' mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact r
  · exact rs e' mem

theorem ReadsAll.reverse {n : Nat} {es : List Ir.Expr} (r : ReadsAll n es) :
    ReadsAll n es.reverse :=
  fun e mem => r e (List.mem_reverse.mp mem)

/-- What holds after a step of code under construction from a state, when
it runs: it bound only fresh variables, and its result and end satisfy
`Q`. -/
def BSat {α : Type} (m : Wide.Build α) (g : Lowering) (Q : α → Lowering → Prop) : Prop :=
  ∀ bs a bs' g', Wide.Ran m bs g a bs' g' → Wide.Grew bs g bs' g' ∧ Q a g'

namespace BSat

variable {α β : Type} {g : Lowering}

theorem mono {m : Wide.Build α} {Q Q' : α → Lowering → Prop}
    (weaker : ∀ a g', g.nextVar ≤ g'.nextVar → Q a g' → Q' a g') (sat : BSat m g Q) :
    BSat m g Q' := fun bs a bs' g' run => by
  obtain ⟨grew, q⟩ := sat bs a bs' g' run
  exact ⟨grew, weaker a g' grew.1 q⟩

theorem pure' {a : α} {Q : α → Lowering → Prop} (q : Q a g) : BSat (Pure.pure a) g Q :=
  fun bs a' bs' g' run => by
    obtain ⟨rfl, rfl, rfl⟩ := Wide.Ran.pure run
    exact ⟨Wide.Grew.refl _ _, q⟩

theorem bind {m : Wide.Build α} {f : α → Wide.Build β} {Q : β → Lowering → Prop}
    (sat : BSat m g fun a g₁ => BSat (f a) g₁ Q) : BSat (m >>= f) g Q :=
  fun bs b bs'' g'' run => by
    obtain ⟨a, bs₁, g₁, first, rest⟩ := Wide.Ran.bind run
    obtain ⟨grew₁, sat₁⟩ := sat bs a bs₁ g₁ first
    obtain ⟨grew₂, q⟩ := sat₁ bs₁ b bs'' g'' rest
    exact ⟨grew₁.trans grew₂, q⟩

/-- A name of an expression reads what it reads, or is fresh. -/
theorem name {e : Ir.Expr} (r : Wide.Reads g.nextVar e) {Q : Ir.Expr → Lowering → Prop}
    (q : ∀ a g', g.nextVar ≤ g'.nextVar → Wide.Reads g'.nextVar a → Q a g') :
    BSat (Wide.name e) g Q := fun bs a bs' g' run => by
  rcases Wide.Ran.name run with ⟨_, rfl, rfl, rfl⟩ | ⟨_, rfl, rfl, rfl⟩
  · exact ⟨Wide.Grew.refl _ _, q _ _ (Nat.le_refl _) r⟩
  · exact ⟨⟨Nat.le_succ _, rfl, [(g.nextVar, e)], by simp, by simp⟩,
      q _ _ (Nat.le_succ _) (Wide.Reads.var (Nat.lt_succ_self _))⟩

/-- Names of expressions in turn read what they read, or are fresh. -/
theorem mapM_name : (es : List Ir.Expr) → {g : Lowering} → ReadsAll g.nextVar es →
    BSat (es.mapM Wide.name) g fun as g' => ReadsAll g'.nextVar as
  | [], g, _ => by
    rw [List.mapM_nil]
    exact pure' fun _ mem => nomatch mem
  | e :: es, g, r => by
    rw [List.mapM_cons]
    refine bind (name (r e List.mem_cons_self) fun a g₁ le₁ ra => ?_)
    refine bind ((mapM_name es (r.tail.mono le₁)).mono fun as g₂ le₂ ras => ?_)
    exact pure' (ReadsAll.cons (ra.mono le₂) ras)

/-- Steps in turn, each giving a word that reads variables named by its end
from any later state. -/
theorem mapM {γ : Type} {f : γ → Wide.Build Ir.Expr} : (l : List γ) → {g : Lowering} →
    (∀ x ∈ l, ∀ g' : Lowering, g.nextVar ≤ g'.nextVar →
      BSat (f x) g' fun a g'' => Wide.Reads g''.nextVar a) →
    BSat (l.mapM f) g fun as g' => ReadsAll g'.nextVar as
  | [], g, _ => by
    rw [List.mapM_nil]
    exact pure' fun _ mem => nomatch mem
  | x :: l, g, each => by
    rw [List.mapM_cons]
    refine bind ((each x List.mem_cons_self g (Nat.le_refl _)).mono fun a g₁ le₁ ra => ?_)
    refine bind ((mapM l fun y hy g' le' => each y (.tail _ hy) g' (Nat.le_trans le₁ le')).mono
      fun as g₂ le₂ ras => ?_)
    exact pure' (ReadsAll.cons (ra.mono le₂) ras)

/-- A name of an expression that reads variables named by then. -/
theorem name_reads {e : Ir.Expr} (r : Wide.Reads g.nextVar e) :
    BSat (Wide.name e) g fun a g' => Wide.Reads g'.nextVar a :=
  name r fun _ _ _ ra => ra

/-- A loop whose every turn keeps an invariant. -/
theorem forIn {σ γ : Type} (xs : List γ) (f : γ → σ → Wide.Build (ForInStep σ))
    (I : Nat → σ → Lowering → Prop)
    (step : ∀ i (hi : i < xs.length) b g, I i b g →
      BSat (f xs[i] b) g fun r g' => ∃ b', r = .yield b' ∧ I (i + 1) b' g')
    {init : σ} (start : I 0 init g) :
    BSat (ForIn.forIn xs init f) g fun b g' => I xs.length b g' := fun bs b bs' g' run =>
  Wide.Ran.forIn xs f (fun i b bs₁ g₁ => Wide.Grew bs g bs₁ g₁ ∧ I i b g₁)
    (fun i hi b bs₁ g₁ r bs₂ g₂ ⟨grew, inv⟩ h => by
      obtain ⟨grew', b', rfl, inv'⟩ := step i hi b g₁ inv bs₁ r bs₂ g₂ h
      exact ⟨b', rfl, grew.trans grew', inv'⟩)
    ⟨Wide.Grew.refl _ _, start⟩ run

end BSat

/-- The code of bindings, then of the continuation, grows the state when
both do. -/
theorem code_tame {α : Type} {m : Wide.Build α} {rest : α → LowerM Ir.Code} {g : Lowering}
    (sat : BSat m g fun a g₁ => g.Le g₁ → Sat (rest a) g₁ fun _ _ => True) :
    Sat (Wide.Build.code m rest) g fun _ _ => True := by
  intro code g' run
  unfold Wide.Build.code at run
  obtain ⟨⟨a, bs⟩, g₁, hm, run⟩ := Wide.bind_ok run
  obtain ⟨k, g₂, hk, run⟩ := Wide.bind_ok run
  obtain ⟨rfl, rfl⟩ := Wide.pure_ok run
  obtain ⟨grew, rest⟩ := sat #[] a bs g₁ hm
  have grows := grew.grows
  have le₁ : g.Le g₁ := ⟨grows.1, grows.2.1, Nat.le_of_eq grows.2.2.2.symm, grows.2.2.1⟩
  obtain ⟨le₂, -⟩ := rest le₁ k _ hk
  exact ⟨le₁.trans le₂, trivial⟩

theorem ending_tame {checked : Bool} {limbs : List Ir.Expr} {overflow : Ir.Expr} {g : Lowering}
    (reads : ReadsAll g.nextVar limbs) {use : Use} (tame : Tame g use) :
    Sat (Wide.ending checked limbs overflow use) g fun _ _ => True := by
  unfold Wide.ending
  split
  · exact Sat.then (tame _ g (.refl g) reads.reverse)
  · exact tame _ g (.refl g) reads.reverse

/-- The limbs of a sum and its carry read variables named by its end. -/
theorem sum_bsat : (xs ys : List Ir.Expr) → (carry : Ir.Expr) → {g : Lowering} →
    ReadsAll g.nextVar xs → ReadsAll g.nextVar ys → Wide.Reads g.nextVar carry →
    BSat (Wide.sum carry xs ys) g fun r g' => ReadsAll g'.nextVar r.1 ∧ Wide.Reads g'.nextVar r.2
  | [], ys, carry, g, _, _, rc => by
    unfold Wide.sum
    exact BSat.pure' ⟨(fun _ mem => nomatch mem), rc⟩
  | x :: xs, [], carry, g, _, _, rc => by
    unfold Wide.sum
    exact BSat.pure' ⟨(fun _ mem => nomatch mem), rc⟩
  | x :: xs, y :: ys, carry, g, rx, ry, rc => by
    rw [Wide.sum]
    refine BSat.bind (BSat.name (rx x List.mem_cons_self) fun x' g₁ le₁ rx' => ?_)
    refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨rx', (ry y List.mem_cons_self).mono le₁⟩)
      fun t g₂ le₂ rt => ?_)
    refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨rt, rx'.mono le₂⟩) fun c g₃ le₃ rc' => ?_)
    have rxs : ReadsAll g₃.nextVar xs := rx.tail.mono (Nat.le_trans le₁ (Nat.le_trans le₂ le₃))
    have rys : ReadsAll g₃.nextVar ys := ry.tail.mono (Nat.le_trans le₁ (Nat.le_trans le₂ le₃))
    split
    · refine BSat.bind ((sum_bsat xs ys c rxs rys rc').mono fun ⟨_, _⟩ g₄ le₄ ⟨rr, ro⟩ => ?_)
      exact BSat.pure' ⟨ReadsAll.cons (rt.mono (Nat.le_trans le₃ le₄)) rr, ro⟩
    · have rc₃ : Wide.Reads g₃.nextVar carry := rc.mono (Nat.le_trans le₁ (Nat.le_trans le₂ le₃))
      have rt₃ : Wide.Reads g₃.nextVar t := rt.mono le₃
      refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨rt₃, rc₃⟩) fun s g₄ le₄ rs => ?_)
      refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨rc'.mono le₄,
        Wide.Reads.bin.2 ⟨rs, rt₃.mono le₄⟩⟩) fun c' g₅ le₅ rc'' => ?_)
      refine BSat.bind ((sum_bsat xs ys c' (rxs.mono (Nat.le_trans le₄ le₅))
        (rys.mono (Nat.le_trans le₄ le₅)) rc'').mono fun ⟨_, _⟩ g₆ le₆ ⟨rr, ro⟩ => ?_)
      exact BSat.pure' ⟨ReadsAll.cons (rs.mono (Nat.le_trans le₅ le₆)) rr, ro⟩

/-- The limbs of a difference and its borrow read variables named by its
end. -/
theorem difference_bsat : (xs ys : List Ir.Expr) → (borrow : Ir.Expr) → {g : Lowering} →
    ReadsAll g.nextVar xs → ReadsAll g.nextVar ys → Wide.Reads g.nextVar borrow →
    BSat (Wide.difference borrow xs ys) g fun r g' =>
      ReadsAll g'.nextVar r.1 ∧ Wide.Reads g'.nextVar r.2
  | [], ys, borrow, g, _, _, rb => by
    unfold Wide.difference
    exact BSat.pure' ⟨(fun _ mem => nomatch mem), rb⟩
  | x :: xs, [], borrow, g, _, _, rb => by
    unfold Wide.difference
    exact BSat.pure' ⟨(fun _ mem => nomatch mem), rb⟩
  | x :: xs, y :: ys, borrow, g, rx, ry, rb => by
    rw [Wide.difference]
    refine BSat.bind (BSat.name (rx x List.mem_cons_self) fun x' g₁ le₁ rx' => ?_)
    refine BSat.bind (BSat.name ((ry y List.mem_cons_self).mono le₁) fun y' g₂ le₂ ry' => ?_)
    have rx₂ : Wide.Reads g₂.nextVar x' := rx'.mono le₂
    refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨rx₂, ry'⟩) fun d g₃ le₃ rd => ?_)
    refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨rx₂.mono le₃, ry'.mono le₃⟩)
      fun b g₄ le₄ rb' => ?_)
    have le : g.nextVar ≤ g₄.nextVar :=
      Nat.le_trans le₁ (Nat.le_trans le₂ (Nat.le_trans le₃ le₄))
    have rxs : ReadsAll g₄.nextVar xs := rx.tail.mono le
    have rys : ReadsAll g₄.nextVar ys := ry.tail.mono le
    have rd₄ : Wide.Reads g₄.nextVar d := rd.mono le₄
    split
    · refine BSat.bind ((difference_bsat xs ys b rxs rys rb').mono
        fun ⟨_, _⟩ g₅ le₅ ⟨rr, ro⟩ => ?_)
      exact BSat.pure' ⟨ReadsAll.cons (rd₄.mono le₅) rr, ro⟩
    · have rb₄ : Wide.Reads g₄.nextVar borrow := rb.mono le
      refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨rd₄, rb₄⟩) fun e g₅ le₅ re => ?_)
      refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨rb'.mono le₅,
        Wide.Reads.bin.2 ⟨rd₄.mono le₅, rb₄.mono le₅⟩⟩) fun b' g₆ le₆ rb'' => ?_)
      refine BSat.bind ((difference_bsat xs ys b' (rxs.mono (Nat.le_trans le₅ le₆))
        (rys.mono (Nat.le_trans le₅ le₆)) rb'').mono fun ⟨_, _⟩ g₇ le₇ ⟨rr, ro⟩ => ?_)
      exact BSat.pure' ⟨ReadsAll.cons (re.mono (Nat.le_trans le₆ le₇)) rr, ro⟩

/-- Straight-line limbs, then their ending, grow the state. -/
theorem chain_tame {checked : Bool} {m : Wide.Build (List Ir.Expr × Ir.Expr)} {g : Lowering}
    (sat : BSat m g fun r g' => ReadsAll g'.nextVar r.1 ∧ Wide.Reads g'.nextVar r.2)
    {use : Use} (tame : Tame g use) :
    Sat (Wide.Build.code m fun (r, o) => Wide.ending checked r o use) g fun _ _ => True :=
  code_tame (sat.mono fun ⟨_, _⟩ _ _ ⟨rr, _⟩ le => ending_tame rr (tame.mono le))

/-- The limbs of a shift read variables named by its end. -/
theorem shift_bsat {left : Bool} {xs : List Ir.Expr} {amount : Ir.Expr} {g : Lowering}
    (rx : ReadsAll g.nextVar xs) (ra : Wide.Reads g.nextVar amount) :
    BSat (Wide.shift left xs amount) g fun rs g' => ReadsAll g'.nextVar rs := by
  have lit : ∀ n w, Wide.Reads n (.lit w) := fun n w => Wide.Reads.lit n w
  unfold Wide.shift
  refine BSat.bind ((BSat.mapM_name xs rx).mono fun xs' g₁ le₁ rxs => ?_)
  refine BSat.bind (BSat.name (ra.mono le₁) fun am g₂ le₂ ram => ?_)
  refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨lit _ _, ram⟩) fun lm g₃ le₃ rlm => ?_)
  refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨ram.mono le₃, lit _ _⟩) fun bt g₄ le₄ rbt => ?_)
  refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨lit _ _, rbt⟩) fun bk g₅ le₅ rbk => ?_)
  have rlm₅ : Wide.Reads g₅.nextVar lm := rlm.mono (Nat.le_trans le₄ le₅)
  refine BSat.bind ((BSat.mapM _ fun d _ g' le' =>
    BSat.name_reads (Wide.Reads.bin.2 ⟨rlm₅.mono le', lit _ _⟩)).mono fun at' g₆ le₆ rat => ?_)
  have rxs₆ : ReadsAll g₆.nextVar xs' :=
    rxs.mono (Nat.le_trans le₂ (Nat.le_trans le₃ (Nat.le_trans le₄ (Nat.le_trans le₅ le₆))))
  have item : ∀ (g' : Lowering), g₆.nextVar ≤ g'.nextVar → ∀ (p : Nat × Nat),
      Wide.Reads g'.nextVar
        (.bin .mul (at'.getD p.1 (Compile.lit 0)) (xs'.getD p.2 (Compile.lit 0))) :=
    fun g' le' p => Wide.Reads.bin.2 ⟨Wide.Shift.getD_reads (lit _ _) _ (rat.mono le') _,
      Wide.Shift.getD_reads (lit _ _) _ (rxs₆.mono le') _⟩
  refine BSat.bind ((BSat.mapM _ fun i _ g' le' => BSat.name_reads (Wide.anyOf_reads _
    fun e he => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
      exact item g' le' p)).mono fun moved g₇ le₇ rmv => ?_)
  have rbt₇ : Wide.Reads g₇.nextVar bt := rbt.mono (Nat.le_trans le₅ (Nat.le_trans le₆ le₇))
  have rbk₇ : Wide.Reads g₇.nextVar bk := rbk.mono (Nat.le_trans le₆ le₇)
  refine BSat.mapM _ fun i _ g' le' => ?_
  have limb : ∀ j, Wide.Reads g'.nextVar (moved.getD j (Compile.lit 0)) :=
    fun j => Wide.Shift.getD_reads (lit _ _) _ (rmv.mono le') j
  split
  · refine BSat.name_reads (Wide.Reads.bin.2 ⟨Wide.Reads.bin.2 ⟨rbt₇.mono le', limb _⟩, ?_⟩)
    split
    · exact lit _ _
    · exact Wide.Reads.bin.2 ⟨rbk₇.mono le', limb _⟩
  · refine BSat.name_reads (Wide.Reads.bin.2 ⟨Wide.Reads.bin.2 ⟨rbt₇.mono le', limb _⟩, ?_⟩)
    split
    · exact lit _ _
    · exact Wide.Reads.bin.2 ⟨rbk₇.mono le', limb _⟩

/-- A column's word and its carries read variables named by its end. -/
theorem column_bsat : (ts : List Ir.Expr) → (acc carries : Ir.Expr) → {g : Lowering} →
    ReadsAll g.nextVar ts → Wide.Reads g.nextVar acc → Wide.Reads g.nextVar carries →
    BSat (Wide.column acc carries ts) g fun r g' =>
      Wide.Reads g'.nextVar r.1 ∧ Wide.Reads g'.nextVar r.2
  | [], acc, carries, g, _, ra, rc => by
    unfold Wide.column
    exact BSat.pure' ⟨ra, rc⟩
  | t :: ts, acc, carries, g, rt, ra, rc => by
    unfold Wide.column
    split
    · exact column_bsat ts t carries rt.tail (rt t List.mem_cons_self) rc
    · refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨ra, rt t List.mem_cons_self⟩)
        fun s g₁ le₁ rs => ?_)
      have carry : Wide.Reads g₁.nextVar (.bin .lt s acc) := Wide.Reads.bin.2 ⟨rs, ra.mono le₁⟩
      refine BSat.bind (BSat.name (e := if Wide.isZero carries then .bin .lt s acc
        else .bin .add carries (.bin .lt s acc)) ?_ fun c g₂ le₂ rc' => ?_)
      · split
        · exact carry
        · exact Wide.Reads.bin.2 ⟨rc.mono le₁, carry⟩
      · exact column_bsat ts s c (rt.tail.mono (Nat.le_trans le₁ le₂)) (rs.mono le₂) rc'

/-- The words of a product read variables named by its end. -/
theorem product_bsat {a b : Ir.Expr} {high : Bool} {g : Lowering} (ra : Wide.Reads g.nextVar a)
    (rb : Wide.Reads g.nextVar b) :
    BSat (Wide.product a b high) g fun r g' =>
      Wide.Reads g'.nextVar r.1 ∧ Wide.Reads g'.nextVar r.2 := by
  unfold Wide.product
  refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨ra, rb⟩) fun lo g₁ le₁ rlo => ?_)
  split
  · exact BSat.pure' ⟨rlo, Wide.Reads.lit _ _⟩
  · refine BSat.bind (BSat.name (Wide.Reads.tern.2 ⟨ra.mono le₁, rb.mono le₁,
      Wide.Reads.lit _ _⟩) fun mm g₂ le₂ rmm => ?_)
    refine BSat.bind (BSat.name (Wide.Reads.bin.2 ⟨Wide.Reads.bin.2 ⟨rmm, rlo.mono le₂⟩,
      Wide.Reads.bin.2 ⟨rmm, rlo.mono le₂⟩⟩) fun hi g₃ le₃ rhi => ?_)
    exact BSat.pure' ⟨rlo.mono (Nat.le_trans le₂ le₃), rhi⟩

/-- A column with a word added reads what the column and the word read. -/
theorem reads_modify {N i : Nat} {terms : Array (List Ir.Expr)} {e : Ir.Expr}
    (reads : ∀ c, ∀ e ∈ Wide.Product.col terms c, Wide.Reads N e) (he : Wide.Reads N e) :
    ∀ c, ∀ e' ∈ Wide.Product.col (terms.modify i (· ++ [e])) c, Wide.Reads N e' := by
  intro c e' h'
  rw [Wide.Product.col, Array.getElem?_modify] at h'
  split at h'
  · cases h : terms[c]? with
    | none => simp [h] at h'
    | some l =>
      simp only [h, Option.map_some, Option.getD_some] at h'
      rcases List.mem_append.1 h' with h' | h'
      · exact reads c e' (by rw [Wide.Product.col, h]; exact h')
      · rw [List.mem_singleton.1 h']
        exact he
  · exact reads c e' h'

/-- The limbs of a product and its overflow word read variables named by
its end. -/
theorem multiply_bsat {checked : Bool} {xs ys : List Ir.Expr} {g : Lowering}
    (rx : ReadsAll g.nextVar xs) (ry : ReadsAll g.nextVar ys) :
    BSat (Wide.multiply checked xs ys) g fun r g' =>
      ReadsAll g'.nextVar r.1 ∧ Wide.Reads g'.nextVar r.2 := by
  have lit := Wide.Reads.lit
  unfold Wide.multiply
  refine BSat.bind ((BSat.mapM_name xs rx).mono fun xs' g₁ le₁ rxs => ?_)
  refine BSat.bind ((BSat.mapM_name ys (ry.mono le₁)).mono fun ys' g₂ le₂ rys => ?_)
  refine BSat.bind ((BSat.forIn _ _ (fun _ st g' => g₂.nextVar ≤ g'.nextVar ∧
      (∀ c, ∀ e ∈ Wide.Product.col st.1 c, Wide.Reads g'.nextVar e) ∧
      ReadsAll g'.nextVar st.2) ?_ ?_).mono fun st g₃ _ inv => ?_)
  · intro i _ st g' ⟨le', rc, ro⟩
    simp only [List.getElem_range]
    have ra : Wide.Reads g'.nextVar (xs'.getD i (Compile.lit 0)) :=
      Wide.Shift.getD_reads (lit _ _) _ (rxs.mono (Nat.le_trans le₂ le')) i
    refine BSat.bind ((BSat.forIn _ _ (fun _ st g'' => g'.nextVar ≤ g''.nextVar ∧
        (∀ c, ∀ e ∈ Wide.Product.col st.1 c, Wide.Reads g''.nextVar e) ∧
        ReadsAll g''.nextVar st.2) ?_ ⟨Nat.le_refl _, rc, ro⟩).mono
      fun _ g'' _ ⟨le'', rc', ro'⟩ => BSat.pure' ⟨_, rfl, Nat.le_trans le' le'', rc', ro'⟩)
    intro j _ st₁ g₄ ⟨le₄, rc₄, ro₄⟩
    simp only [List.getElem_range]
    have ra₄ := ra.mono le₄
    have rb₄ : Wide.Reads g₄.nextVar (ys'.getD j (Compile.lit 0)) :=
      Wide.Shift.getD_reads (lit _ _) _ (rys.mono (Nat.le_trans le' le₄)) j
    split
    · exact BSat.pure' ⟨_, rfl, le₄, rc₄, ro₄⟩
    · split
      · split
        · refine BSat.pure' ⟨_, rfl, le₄, rc₄, ReadsAll.cons ?_ ro₄⟩
          exact Wide.Reads.un.2 (Wide.Reads.bin.2 ⟨Wide.Reads.un.2 ra₄, Wide.Reads.un.2 rb₄⟩)
        · exact BSat.pure' ⟨_, rfl, le₄, rc₄, ro₄⟩
      · refine BSat.bind ((product_bsat ra₄ rb₄).mono fun ⟨_, _⟩ g₅ le₅ ⟨rlo, rhi⟩ => ?_)
        have rc₅ : ∀ c, ∀ e ∈ Wide.Product.col st₁.1 c, Wide.Reads g₅.nextVar e :=
          fun c e he => (rc₄ c e he).mono le₅
        have le := Nat.le_trans le₄ le₅
        split
        · exact BSat.pure' ⟨_, rfl, le, reads_modify (reads_modify rc₅ rlo) rhi, ro₄.mono le₅⟩
        · split
          · exact BSat.pure' ⟨_, rfl, le, reads_modify rc₅ rlo, ReadsAll.cons rhi (ro₄.mono le₅)⟩
          · exact BSat.pure' ⟨_, rfl, le, reads_modify rc₅ rlo, ro₄.mono le₅⟩
  · refine ⟨Nat.le_refl _, fun c e he => ?_, fun _ mem => nomatch mem⟩
    rw [Wide.Product.col_replicate] at he
    nomatch he
  · obtain ⟨_, rc, ro⟩ := inv
    refine BSat.bind ((BSat.forIn _ _ (fun _ st' g' => g₃.nextVar ≤ g'.nextVar ∧
        Wide.Reads g'.nextVar st'.1 ∧ ReadsAll g'.nextVar st'.2) ?_
      ⟨Nat.le_refl _, lit _ _, fun _ mem => by cases mem⟩).mono fun _ g₄ _ ⟨le₄, rcy, rl⟩ => ?_)
    · intro c _ st' g' ⟨le', rcy, rl⟩
      simp only [List.getElem_range, Wide.Product.col_get]
      refine BSat.bind ((column_bsat _ _ _ (fun e he => (rc c e he).mono le') rcy (lit _ _)).mono
        fun ⟨_, _⟩ g'' le'' ⟨rw, rcs⟩ => ?_)
      refine BSat.pure' ⟨_, rfl, Nat.le_trans le' le'', rcs, fun e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact (rl e he).mono le''
      · rw [List.mem_singleton.1 he]
        exact rw
    · refine BSat.pure' ⟨rl, Wide.anyOf_reads _ fun e he => ?_⟩
      rcases List.mem_cons.1 he with rfl | he
      · exact rcy
      · exact (ro e he).mono le₄

/-- The operations on wide integers whose code has no join point. -/
def joinFree : WideOp k b c → Bool
  | .div | .mod | .quotient => false
  | _ => true

/-- The code of an operation on wide integers without a join point grows
the state, whatever its operands' leaves. -/
theorem joinFree_tame {k : Nat} {β γ : Ty} (op : WideOp k β γ) (straight : joinFree op = true)
    {xs ys : List Ir.Expr} {g : Lowering} (rx : ReadsAll g.nextVar xs)
    (ry : ReadsAll g.nextVar ys) {use : Use} (tame : Tame g use) :
    Sat (Wide.binOp op xs ys use) g fun _ _ => True := by
  have lit := Wide.Reads.lit g.nextVar 0
  cases op <;> simp only [Wide.binOp]
  · exact chain_tame (sum_bsat _ _ _ rx.reverse ry.reverse lit) tame
  · exact chain_tame (difference_bsat _ _ _ rx.reverse ry.reverse lit) tame
  · exact chain_tame (multiply_bsat rx.reverse ry.reverse) tame
  · cases straight
  · cases straight
  · exact chain_tame (sum_bsat _ _ _ rx.reverse ry.reverse lit) tame
  · exact chain_tame (difference_bsat _ _ _ rx.reverse ry.reverse lit) tame
  · exact chain_tame (multiply_bsat rx.reverse ry.reverse) tame
  · exact tame _ g (.refl g) (Wide.zipWith_reads xs ys rx ry)
  · exact tame _ g (.refl g) (Wide.zipWith_reads xs ys rx ry)
  · exact tame _ g (.refl g) (Wide.zipWith_reads xs ys rx ry)
  · exact Sat.bind (oneWord_sat fun a same => code_tame ((shift_bsat rx.reverse
      (by subst same; exact ry a List.mem_cons_self)).mono fun _ g₁ _ rr le =>
        tame _ g₁ le rr.reverse))
  · exact Sat.bind (oneWord_sat fun a same => code_tame ((shift_bsat rx.reverse
      (by subst same; exact ry a List.mem_cons_self)).mono fun _ g₁ _ rr le =>
        tame _ g₁ le rr.reverse))
  · exact namedAll_tame xs rx fun xs' g₁ le₁ rxs => namedAll_tame ys (ry.mono le₁.vars)
      fun ys' g₂ le₂ rys => tame _ g₂ (le₁.trans le₂)
        (Signed.one_reads (Wide.less_reads xs' ys'
          (fun e he => Wide.Reads.mono (rxs e he) le₂.vars) rys))
  · exact namedAll_tame xs rx fun xs' g₁ le₁ rxs => namedAll_tame ys (ry.mono le₁.vars)
      fun ys' g₂ le₂ rys => tame _ g₂ (le₁.trans le₂) (Signed.one_reads (Wide.Reads.un.2
        (Wide.less_reads ys' xs' rys fun e he => Wide.Reads.mono (rxs e he) le₂.vars)))
  · cases straight

end Omegyu.Compile.Sim
