import Omegyu.Lang.Effect
import Omegyu.Logic.Result
import Omegyu.Logic.Storage

/-!
# The frame law of calls to other accounts

A statement that writes no place of a root cannot break a property of
states that only writes of that root can break.  So if the property holds
when the statement starts, and the world outside keeps it, it holds in
every state the statement calls out from, and the statement does the same
in any two worlds that answer alike from the states where it holds.

This is what a guard needs of the code it protects.  With the property
"the lock is held", it says that code under the lock never calls out with
the lock free, so what the world would do to a contract whose lock is free
does not matter to it.

`Oracle.Keeps` requires ordinary calls to preserve the property.
`Omegyu/Logic/World.lean` proves it from the account's entry points.
Delegated code runs in the host's frame and can write the lock directly.
There is no `Avoids` rule for delegation.
-/

namespace Omegyu

/-- The context with another world outside. -/
def Context.within (c : Context) (o : Oracle) : Context := { c with oracle := o }

@[simp] theorem Context.within_oracle (c : Context) (o : Oracle) : (c.within o).oracle = o := rfl

@[simp] theorem Context.within_toEnv (c : Context) (o : Oracle) :
    (c.within o).toEnv = c.toEnv := rfl

theorem EnvVar.eval_within {τ : Ty} (v : EnvVar τ) (c : Context) (o : Oracle) :
    v.eval (c.within o) = v.eval c := by
  cases v <;> rfl

/-- An expression means the same in every world: it reads the facts of the
call and nothing else. -/
theorem Expr.eval_within {τ : Ty} (e : Expr Ty.denote τ) (c : Context) (o : Oracle) :
    e.eval (c.within o) = e.eval c := by
  induction e <;> simp_all [Expr.eval, EnvVar.eval_within]

theorem Args.eval_within : {τs : List Ty} → (xs : Args Ty.denote τs) → (c : Context) →
    (o : Oracle) → xs.eval (c.within o) = xs.eval c
  | [], _, _, _ => rfl
  | _ :: _, (x, xs), c, o => by
    simp only [Args.eval, Expr.eval_within, Args.eval_within xs c o]

theorem Args.values_within : {τs : List Ty} → (xs : Args Ty.denote τs) → (c : Context) →
    (o : Oracle) → xs.values (c.within o) = xs.values c
  | [], _, _, _ => rfl
  | _ :: _, (x, xs), c, o => by
    show (do
        let v ← x.eval (c.within o)
        let rest ← Args.values xs (c.within o)
        pure (v, rest)) = _
    rw [Expr.eval_within, Args.values_within xs c o]
    rfl

theorem Args.encoded_within {τs : List Ty} (xs : Args Ty.denote τs) (c : Context) (o : Oracle) :
    xs.encoded (c.within o) = xs.encoded c := by
  simp only [Args.encoded, Args.eval_within, Args.values_within]

theorem Path.eval_within {top : Shape} : {shape : Shape} → (p : Path Ty.denote top shape) →
    (c : Context) → (o : Oracle) → p.eval (c.within o) = p.eval c
  | _, .here, _, _ => rfl
  | _, .key p k, c, o => by simp only [Path.eval, Expr.eval_within, Path.eval_within p c o]
  | _, .fst p, c, o => by simp only [Path.eval, Path.eval_within p c o]
  | _, .snd p, c, o => by simp only [Path.eval, Path.eval_within p c o]
  | _, .count p, c, o => by simp only [Path.eval, Path.eval_within p c o]
  | _, .item p i, c, o => by simp only [Path.eval, Expr.eval_within, Path.eval_within p c o]
  | _, .tag p, c, o => by simp only [Path.eval, Path.eval_within p c o]
  | _, .alt p _, c, o => by simp only [Path.eval, Path.eval_within p c o]

/-- A property of states that only a write of a root can break. -/
structure Framed (region : Region) (name : String) (I : State → Prop) : Prop where
  write : ∀ {s : State} (r : Region) (root : String) (keys : List Step) (τ : Ty) (v : τ.denote),
    r ≠ region ∨ root ≠ name → I s → I (s.write r root keys τ v)
  log : ∀ {s : State} (e : Emitted), I s → I (s.log e)
  record : ∀ {s : State} (i : CallRecord), I s → I (s.record i)
  pay : ∀ {s paid : State} (self to : Address) (amount : U256),
    s.pay self to amount = .ok paid → I s → I paid

/-- The state another account is asked from keeps a framed property. -/
theorem Framed.calling {region : Region} {name : String} {I : State → Prop}
    (framed : Framed region name I) {s made : State} {static : Bool} {self : Address}
    {asked : Interaction} {gas : CallGas} (ok : s.calling static self asked gas = .ok made) (holds : I s) : I made := by
  unfold State.calling at ok
  split at ok
  · cases ok
    exact holds
  · exact framed.pay _ _ _ ok (framed.record _ holds)

namespace Oracle

/-- The world keeps a property for the contract at an address: a call
that contract makes from a state where the property holds leaves a state
where it holds.  Calls made by other contracts start from their own
accounts, where the property says nothing. -/
def Keeps (o : Oracle) (self : Address) (I : State → Prop) : Prop :=
  ∀ (env : Dispatch) (asked : Interaction) (out : List U256) (s s' : State),
    env.self = self → I s → o.respond env asked s = .ok (out, s') → I s'

/-- Two worlds that answer alike the calls of the contract at an address
made from the states where a property holds. -/
def AgreeOn (o o' : Oracle) (self : Address) (I : State → Prop) : Prop :=
  (∀ (env : Dispatch) (asked : Interaction) (s : State),
    env.self = self → I s → o'.respond env asked s = o.respond env asked s) ∧
  (∀ (env : Dispatch) target data (s : State),
    env.self = self → I s → o'.staticCall env target data s = o.staticCall env target data s) ∧
  o'.hasCode = o.hasCode

end Oracle

theorem Ether.eval_within {m : Mutability} (e : Ether Ty.denote m) (c : Context) (o : Oracle) :
    e.eval (c.within o) = e.eval c := by
  cases e <;> simp only [Ether.eval, Expr.eval_within]

/-- Proves that a statement writes no place of a root, by following its
statements and deciding, at each write, that the root is another. -/
macro "avoids_root" : tactic => `(tactic| repeat' (first | decide | intro _ | constructor))

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (ok : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b :=
  (Except.bind_eq_ok x f b).mp ok

/-- Iterating steps that do the same from the states where a property
holds, and keep it, does the same and keeps it. -/
theorem iterate_frame {σ : Type} {I : State → Prop}
    {f f' : Nat → σ × State → Except Failure (σ × State)}
    (same : ∀ i acc s, I s → f' i (acc, s) = f i (acc, s))
    (keeps : ∀ i acc s acc' s', I s → f i (acc, s) = .ok (acc', s') → I s') :
    ∀ (n i : Nat) (acc : σ) (s : State), I s →
      iterate f' n i (acc, s) = iterate f n i (acc, s) ∧
      ∀ acc' s', iterate f n i (acc, s) = .ok (acc', s') → I s'
  | 0, _, _, _, holds => ⟨rfl, fun _ _ ok => by cases ok; exact holds⟩
  | n + 1, i, acc, s, holds => by
    simp only [iterate, same i acc s holds]
    cases step : f i (acc, s) with
    | error failure => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok mid =>
      obtain ⟨acc₁, s₁⟩ := mid
      exact iterate_frame same keeps n (i + 1) acc₁ s₁ (keeps i acc s acc₁ s₁ holds step)

/-- Observing the flag preserves a frame property on refusal, too:
execution resumes from the original state. -/
theorem CallStatus.keeps {status : CallStatus} {I : State → Prop} {s s' : State}
    {r : Except Failure (List U256 × State)} {v : status.result.denote}
    (before : I s) (after : ∀ out, r = .ok (out, s') → I s')
    (ok : status.finish s r = .ok (v, s')) : I s' := by
  cases r with
  | error f => cases status <;> cases ok; exact before
  | ok result =>
    obtain ⟨out, last⟩ := result
    cases status <;> cases ok <;> exact after out rfl

namespace Stmt

/-- The frame law.  A statement that avoids a root, started where a
property framed by that root holds, in a world that keeps the property for
the statement's contract: it does the same in any world that answers that
contract alike where the property holds, and it ends where the property
holds. -/
theorem Avoids.frame {region : Region} {name : String} {I : State → Prop}
    (framed : Framed region name I) {o o' : Oracle} (c : Context) (keeps : o.Keeps c.self I)
    (agree : o.AgreeOn o' c.self I) {ι : Operand} {τ : Ty} {st : Stmt Ty.denote ι τ}
    (avoids : st.Avoids region name) :
    ∀ (s : State), I s →
      st.run (c.within o') s = st.run (c.within o) s ∧
      ∀ (v : τ.denote) (s' : State), st.run (c.within o) s = .ok (v, s') → I s' := by
  induction avoids with
  | ret e =>
    intro s holds
    simp only [run, Expr.eval_within]
    refine ⟨trivial, fun v s' ok => ?_⟩
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact holds
  | @bind σ τ x k _ _ first rest =>
    intro s holds
    obtain ⟨same, kept⟩ := first s holds
    simp only [run, same]
    cases step : x.run (c.within o) s with
    | error failure => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok mid =>
      obtain ⟨x₁, s₁⟩ := mid
      exact rest x₁ s₁ (kept x₁ s₁ step)
  | @ite τ b t e _ _ onTrue onFalse =>
    intro s holds
    simp only [run, Expr.eval_within]
    cases b.eval c with
    | error failure => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok flag =>
      cases flag
      · exact onFalse s holds
      · exact onTrue s holds
  | load r =>
    intro s holds
    simp only [run, Path.eval_within]
    refine ⟨trivial, fun v s' ok => ?_⟩
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact holds
  | store r v apart =>
    intro s holds
    simp only [run, Path.eval_within, Expr.eval_within]
    refine ⟨trivial, fun x s' ok => ?_⟩
    obtain ⟨keys, _, ok⟩ := bind_ok ok
    obtain ⟨value, _, ok⟩ := bind_ok ok
    cases ok
    exact framed.write _ _ _ _ _ apart holds
  | revert e xs =>
    intro s holds
    simp only [run, Args.encoded_within]
    refine ⟨trivial, fun v s' ok => ?_⟩
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
  | panic code =>
    intro s holds
    simp only [run]
    exact ⟨trivial, fun v s' ok => nomatch ok⟩
  | emit e xs =>
    intro s holds
    simp only [run, Args.values_within]
    refine ⟨trivial, fun v s' ok => ?_⟩
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact framed.log _ holds
  | @loop σ n init body _ step =>
    intro s holds
    simp only [run, Expr.eval_within]
    cases n.eval c with
    | error failure => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok count =>
      cases init.eval c with
      | error failure => exact ⟨rfl, fun _ _ ok => by cases ok⟩
      | ok start =>
        exact iterate_frame
          (f := fun i p => (body (BitVec.ofNat 256 i) p.1).run (c.within o) p.2)
          (f' := fun i p => (body (BitVec.ofNat 256 i) p.1).run (c.within o') p.2)
          (fun i acc s holds => (step (BitVec.ofNat 256 i) acc s holds).1)
          (fun i acc s acc' s' holds ok => (step (BitVec.ofNat 256 i) acc s holds).2 acc' s' ok)
          count.toNat 0 start s holds
  | @call gas target sig ether xs =>
    intro s holds
    simp only [run, Expr.eval_within, Args.encoded_within, Ether.eval_within,
      Context.within_oracle, Context.within_toEnv]
    cases target.eval c with
    | error failure => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok to =>
    cases ether.eval c with
    | error failure => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok sent =>
    cases xs.encoded c with
    | error failure => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok words =>
    simp only [Except.ok_bind]
    cases paid : s.calling sig.view c.self ⟨to, sent, .method sig words⟩ gas with
    | error failure => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok made =>
      have kept : I made := framed.calling paid holds
      refine ⟨?_, fun v s' ok => ?_⟩
      · show (o'.respond ⟨c.toEnv, gas⟩ _ made >>= _) = (o.respond ⟨c.toEnv, gas⟩ _ made >>= _)
        rw [agree.1 ⟨c.toEnv, gas⟩ _ made rfl kept]
      · simp only [Except.ok_bind] at ok
        obtain ⟨⟨out, after⟩, answered, ok⟩ := bind_ok ok
        obtain ⟨_, _, ok⟩ := bind_ok ok
        cases ok
        split
        · exact holds
        · exact keeps ⟨c.toEnv, gas⟩ _ out made after rfl kept answered
  | @staticCall gas xs =>
    intro s holds
    simp only [run, Args.values_within, Context.within_oracle, Context.within_toEnv]
    cases xs.values c with
    | error _ => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok args =>
      obtain ⟨to, data, _⟩ := args
      simp only [Except.ok_bind, agree.2.1 ⟨c.toEnv, gas⟩ to data s rfl holds]
      exact ⟨trivial, fun _ _ ok => by cases ok; exact holds⟩
  | @rawCall gas xs =>
    intro s holds
    simp only [run, Args.values_within, Context.within_oracle, Context.within_toEnv]
    cases xs.values c with
    | error f => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok args =>
      obtain ⟨to, sent, data, _⟩ := args
      simp only [Except.ok_bind, pure, Except.pure, rawResult]
      cases paid : s.calling false c.self ⟨to, sent, .raw data⟩ gas with
      | error f => exact ⟨rfl, fun _ _ ok => by cases ok; exact holds⟩
      | ok made =>
        have kept : I made := framed.calling paid holds
        dsimp only
        rw [agree.1 ⟨c.toEnv, gas⟩ _ made rfl kept]
        refine ⟨rfl, fun v s' ok => ?_⟩
        cases answered : o.respond ⟨c.toEnv, gas⟩ ⟨to, sent, .raw data⟩ made with
        | error f => rw [answered] at ok; cases ok; exact holds
        | ok result =>
          rw [answered] at ok
          cases ok
          exact keeps ⟨c.toEnv, gas⟩ _ result.1 made _ rfl kept answered
  | @transfer gas status target amount =>
    intro s holds
    simp only [run, Expr.eval_within, Context.within_oracle, Context.within_toEnv]
    cases target.eval c with
    | error failure => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok to =>
    cases amount.eval c with
    | error failure => exact ⟨rfl, fun _ _ ok => by cases ok⟩
    | ok sent =>
    simp only [Except.ok_bind]
    cases paid : s.calling false c.self ⟨to, sent, .ether⟩ gas with
    | error failure =>
      exact ⟨rfl, fun _ _ ok => CallStatus.keeps holds (by intros; contradiction) ok⟩
    | ok made =>
      have kept : I made := framed.calling paid holds
      simp only [Except.ok_bind, agree.1 ⟨c.toEnv, gas⟩ _ made rfl kept]
      exact ⟨trivial, fun _ _ ok => CallStatus.keeps holds
        (fun out h => keeps ⟨c.toEnv, gas⟩ _ out made _ rfl kept h) ok⟩
  | immutable | calldata =>
    intro s holds
    refine ⟨rfl, fun v s' ok => ?_⟩
    simp only [run, Except.ok.injEq, Prod.mk.injEq] at ok
    exact ok.2 ▸ holds
  | hasCode account =>
    intro s holds
    simp only [run, Expr.eval_within, Context.within_toEnv, Context.within_oracle, agree.2.2]
    refine ⟨trivial, fun v s' ok => ?_⟩
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact holds
  | balance account =>
    intro s holds
    simp only [run, Expr.eval_within, Context.within_toEnv]
    refine ⟨trivial, fun v s' ok => ?_⟩
    obtain ⟨_, _, ok⟩ := bind_ok ok
    cases ok
    exact holds

end Stmt
end Omegyu
