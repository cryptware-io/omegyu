import Omegyu.Lang.Effect
import Omegyu.Logic.Result

/-!
# A read-only statement leaves the state as it was
-/

namespace Omegyu

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (ok : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  (Except.bind_eq_ok x f b).mp ok

/-- A loop whose steps keep the state computes a fold over its indices. -/
theorem iterate_fold {α : Type} {f : Nat → α × State → Except Failure (α × State)}
    {g : α → Nat → α} {s : State} {stop : Nat}
    (step : ∀ i acc, i < stop → f i (acc, s) = .ok (g acc i, s)) :
    ∀ (n i : Nat) (acc : α), i + n ≤ stop →
      iterate f n i (acc, s) = .ok ((List.range' i n).foldl g acc, s)
  | 0, _, acc, _ => by simp [iterate, Except.pure_eq]
  | n + 1, i, acc, le => by
    simp only [iterate, step i acc (by omega), Except.ok_bind,
      iterate_fold step n (i + 1) (g acc i) (by omega), List.range'_succ, List.foldl_cons]

/-- Iterating a step that keeps the state keeps the state. -/
theorem iterate_state {σ : Type} {f : Nat → σ × State → Except Failure (σ × State)}
    (keeps : ∀ i acc s acc' s', f i (acc, s) = .ok (acc', s') → s' = s) :
    ∀ (n i : Nat) (acc : σ) (s : State) (acc' : σ) (s' : State),
      iterate f n i (acc, s) = .ok (acc', s') → s' = s
  | 0, _, _, _, _, _, ok => by
    cases ok
    rfl
  | n + 1, i, acc, s, acc', s', ok => by
    simp only [iterate] at ok
    obtain ⟨⟨acc₁, s₁⟩, step, ok⟩ := bind_ok ok
    exact (iterate_state keeps n (i + 1) acc₁ s₁ acc' s' ok).trans (keeps i acc s acc₁ s₁ step)

namespace Stmt

variable {ι : Operand}

/-- A declared view produces the same value, effects and failure data when
the frame disallows writes. This includes calls and loops on the executed path.
The proof rejected crediting the static frame with one extra wei. -/
theorem ReadOnly.static_eq {τ : Ty} {st : Stmt Ty.denote ι τ} (quiet : st.ReadOnly)
    (c : Context) (s : State) : st.run c s true = st.run c s false := by
  induction quiet generalizing s with
  | bind _ _ first rest => simp only [run, first, rest]
  | ite _ _ yes no => simp only [run, yes, no]
  | loop _ step => simp only [run, step]
  | call target sig ether xs view =>
    cases ether with
    | none => simp only [run, Ether.eval, Except.pure_eq, Except.ok_bind]; rfl
    | some _ payable => simp [Sig.view, payable] at view
  | _ => rfl

/-- A read-only statement that ends well ends in the state it started
from. -/
theorem ReadOnly.state {τ : Ty} {st : Stmt Ty.denote ι τ} (quiet : st.ReadOnly) :
    ∀ (c : Context) (s : State) (v : τ.denote) (s' : State),
      st.run c s = .ok (v, s') → s' = s := by
  induction quiet with
  | ret e =>
    intro c s v s' ok
    simp only [run] at ok
    obtain ⟨x, _, ok⟩ := bind_ok ok
    cases ok
    rfl
  | @bind σ τ x k _ _ first rest =>
    intro c s v s' ok
    simp only [run] at ok
    obtain ⟨⟨x₁, s₁⟩, step, ok⟩ := bind_ok ok
    exact (rest x₁ c s₁ v s' ok).trans (first c s x₁ s₁ step)
  | @ite τ b t e _ _ onTrue onFalse =>
    intro c s v s' ok
    simp only [run] at ok
    obtain ⟨flag, _, ok⟩ := bind_ok ok
    cases flag
    · exact onFalse c s v s' ok
    · exact onTrue c s v s' ok
  | load r =>
    intro c s v s' ok
    simp only [run] at ok
    obtain ⟨keys, _, ok⟩ := bind_ok ok
    cases ok
    rfl
  | revert e xs =>
    intro c s v s' ok
    simp only [run] at ok
    obtain ⟨words, _, ok⟩ := bind_ok ok
    cases ok
  | panic code =>
    intro c s v s' ok
    simp only [run] at ok
    cases ok
  | @loop σ n init body _ step =>
    intro c s v s' ok
    simp only [run] at ok
    obtain ⟨count, _, ok⟩ := bind_ok ok
    obtain ⟨start, _, ok⟩ := bind_ok ok
    exact iterate_state (f := fun i p => (body (BitVec.ofNat 256 i) p.1).run c p.2)
      (fun i acc s acc' s' ok => step (BitVec.ofNat 256 i) acc c s acc' s' ok)
      count.toNat 0 start s v s' ok
  | call target sig ether xs view =>
    intro c s v s' ok
    simp only [run, view, ite_true] at ok
    obtain ⟨to, _, ok⟩ := bind_ok ok
    obtain ⟨sent, _, ok⟩ := bind_ok ok
    obtain ⟨words, _, ok⟩ := bind_ok ok
    obtain ⟨made, _, ok⟩ := bind_ok ok
    obtain ⟨answer, _, ok⟩ := bind_ok ok
    obtain ⟨value, _, ok⟩ := bind_ok ok
    cases ok
    rfl
  | immutable | calldata =>
    intro c s v s' ok
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at ok
    exact ok.2.symm
  | staticCall xs =>
    intro c s v s' ok
    simp only [run] at ok
    obtain ⟨⟨_, _, _⟩, _, ok⟩ := bind_ok ok
    cases ok
    rfl
  | balance account | hasCode account =>
    intro c s v s' ok
    simp only [run] at ok
    obtain ⟨holder, _, ok⟩ := bind_ok ok
    cases ok
    rfl

/-- A read-only prefix leading into a continuation. Every successful
path reaches the continuation. Reverts need no successful remainder. -/
inductive ReadsTo {α : Type} {τ : Ty} (k : α → Stmt Ty.denote ι τ) :
    Stmt Ty.denote ι τ → Prop where
  | done (x : α) : ReadsTo k (k x)
  | bind {σ : Ty} {st : Stmt Ty.denote ι σ} {next : σ.denote → Stmt Ty.denote ι τ}
      (quiet : st.ReadOnly) (rest : ∀ v, ReadsTo k (next v)) : ReadsTo k (.bind st next)
  | ite {cond : Expr Ty.denote .bool} {yes no : Stmt Ty.denote ι τ}
      (t : ReadsTo k yes) (e : ReadsTo k no) : ReadsTo k (.ite cond yes no)
  | panic (code : Nat) : ReadsTo k (.panic code)
  | revert (e : ErrorDecl) (args : Args Ty.denote e.params) : ReadsTo k (.revert e args)

/-- Resume from the original state, even for a prefix with guards and loops. -/
theorem ReadsTo.resume {α : Type} {τ : Ty} {k : α → Stmt Ty.denote ι τ}
    {st : Stmt Ty.denote ι τ} (prefix_: ReadsTo k st) {c : Context} {s : State}
    {out : τ.denote × State} (ok : st.run c s = .ok out) :
    ∃ x, (k x).run c s = .ok out := by
  induction prefix_ generalizing s with
  | done x => exact ⟨x, ok⟩
  | bind quiet _ rest =>
    rw [run] at ok
    obtain ⟨⟨v, mid⟩, read, after⟩ := (Except.bind_eq_ok ..).mp ok
    obtain rfl := quiet.state c s v mid read
    exact rest v after
  | ite _ _ yes no =>
    rw [run] at ok
    obtain ⟨b, _, after⟩ := (Except.bind_eq_ok ..).mp ok
    cases b
    · exact no after
    · exact yes after
  | panic => rw [run] at ok; cases ok
  | revert =>
    rw [run] at ok
    obtain ⟨_, _, bad⟩ := (Except.bind_eq_ok ..).mp ok
    cases bad

end Stmt
end Omegyu
