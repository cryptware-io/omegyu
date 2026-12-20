import Omegyu.Logic.Create3
import Omegyu.Logic.World
import Omegyu.Logic.Creation

/-! # Construction through the fixed CREATE3 relay in the DSL world -/

namespace Omegyu.Create3

open Dsl

def forward : Action [] Unit := do
  let _ ← create (← msgData) callvalue
  return ()

def shell := (Module.ofMethods []).deployed "Relay" Module.noInit

def image := ContractImage.withFallback shell .empty forward.toUnit

def Registered (w : World) := w.image ⟨relay.toArray⟩ = some image

variable {w : World} {c : Context} {s post : State} {a r : Address} {d : Nat}
  {salt value : U256} {data : Bytes}

private theorem start (known : Registered w)
    (made : w.create (w.oracle d) c.toEnv (request salt) s = (r, post)) (live : r ≠ 0)
    (host : (w.code c.self).isSome) :
    r = proxy c.self salt ∧ c.self ≠ r ∧ w.code r = none ∧
      (post.account c.self r).created = some ⟨relay.toArray⟩ ∧
      (post.account c.self r).nonce = 1 ∧ post.storage = s.storage := by
  simp only [World.create] at made
  split at made
  · cases made; contradiction
  split at made
  · cases made; contradiction
  rename_i fresh
  split at made
  · cases made; contradiction
  rename_i result created
  cases made
  let target := (request salt).target c.self s.nonce
  have clear : w.code target = none := by
    simp only [Bool.false_or, Bool.or_eq_true, Option.isSome_iff_ne_none] at fresh
    change w.code ((request salt).target c.self s.nonce) = _
    apply Classical.byContradiction
    intro fail
    exact fresh (.inl (.inl fail))
  have apart : c.self ≠ target := by
    intro eq
    rw [eq, clear] at host
    contradiction
  have recognized : w.image (request salt).bytes = some image := known
  have present : (request salt).bytes.size ≠ 0 := by exact of_decide_eq_true rfl
  rw [World.construct, ite_eq_right present] at created
  simp only [recognized, bind, Except.bind, pure, Except.pure] at created
  cases created
  refine ⟨rfl, apart, clear, ?_, ?_, ?_⟩
  · rw [State.account_enter, State.account_self]; rfl
  · rw [State.account_enter, State.account_self]; rfl
  · change ((State.enter _ target c.self).storage) = _
    simp only [State.enter, State.account, World.initial, Contract.finish]
    erw [ite_eq_right apart]
    rfl

private theorem paid {origin : Address} {t : State}
    (apart : origin ≠ r) (moved : s.calling false origin ⟨r, value, .raw data⟩ = .ok t) :
    t.storage = s.storage ∧ ∀ x, (t.account origin x).created = (s.account origin x).created ∧
      (t.account origin x).nonce = (s.account origin x).nonce := by
  simp only [State.calling, State.pay, State.record, Bool.false_eq_true, Ne.symm apart,
    ↓reduceIte] at moved
  split at moved
  · cases moved
    refine ⟨rfl, fun x => ?_⟩
    simp only [State.account]
    split <;> exact ⟨rfl, rfl⟩
  split at moved
  · contradiction
  cases moved
  refine ⟨rfl, fun x => ?_⟩
  simp only [State.account]
  split <;> try exact ⟨rfl, rfl⟩
  split <;> exact ⟨rfl, rfl⟩

private theorem forwarded (known : Registered w) (apart : c.self ≠ r) (clear : w.code r = none)
    (fresh : (s.account c.self r).created = some ⟨relay.toArray⟩)
    (nonce : (s.account c.self r).nonce = 1)
    (sent : Stmt.rawResult c.toEnv (w.oracle (d + 2)) s (r, value, data, ()) = (true, post)) :
    ∃ (before : State) (env : Env) (addr : Address) (after : State),
      env.self = r ∧ before.nonce = 1 ∧
      (before.account r c.self).storage = s.storage ∧
      (∀ x, (before.account r x).created = (s.account c.self x).created) ∧
      w.create (w.oracle d) env ⟨value, data, none⟩ before = (addr, after) ∧
      post = after.enter r c.self := by
  simp only [Stmt.rawResult] at sent
  split at sent
  · cases sent
  rename_i t moved
  obtain ⟨stored, frame⟩ := paid apart moved
  have found : w.lookup r (t.account c.self r) = some image.run := by
    simp only [World.lookup, clear, (frame r).1, fresh, Option.bind_some,
      show w.image ⟨relay.toArray⟩ = some image from known]
    rfl
  rw [World.oracle] at sent
  simp only [World.child, World.run, State.account_enter, found] at sent
  split at sent
  · cases sent
  rename_i out done sent'
  cases sent
  split at sent'
  · rename_i words after run
    cases sent'
    simp only [image, ContractImage.withFallback, Behaviour.fallback, forward, msgData,
      Request.data, Schedule.resume, evm_simp, List.toList_toArray] at run
    simp at run
    split at run
    · contradiction
    let env : Env := {c.toEnv with self := r, caller := c.self, callvalue := value}
    let before := (t.enter c.self r).record (.create ⟨value, data, none⟩)
    let result := w.create (w.oracle d) env ⟨value, data, none⟩ before
    change Except.ok ([], result.2) = Except.ok (out, after) at run
    cases run
    refine ⟨before, env, result.1, result.2, rfl, (frame r).2.trans nonce, ?_, ?_, rfl, rfl⟩
    · simp [before, State.record, State.account, State.enter, apart, stored]
    · intro x
      rw [← (frame x).1]
      unfold before
      simp only [State.record, State.account, State.enter]
      split <;> simp_all only <;> rfl
  · cases sent'

/-- A successful deployment actually ran a registered constructor.
The constructor observes a fresh account, the relay as caller, and
the exact chosen endowment. Its effects on its own storage and the
host are visible in the final state. -/
structure Installed (w : World) (c : Context) (s : State) (data : Bytes) (salt value : U256)
    (a : Address) (post : State) : Prop where
  predicted : a = predict c.self salt
  apart : c.self ≠ a
  ran : ∃ (found : ContractImage) (ctx : Context) (before after : State),
    w.image ⟨data.toArray⟩ = some found ∧ ctx.self = a ∧ ctx.caller = proxy c.self salt ∧
    ctx.callvalue = value ∧ before.nonce = 1 ∧ before.storage = ({} : State).storage ∧
    (before.account a c.self).storage = s.storage ∧
    found.deploy ctx before .plain = .ok after ∧
    post.storage = (after.account a c.self).storage ∧
    post.others a = {after.toAccount with created := some ⟨data.toArray⟩}

theorem Deployment.installed (dep : Deployment c s data salt value a post)
    (oracle : c.oracle = w.oracle (d + 2)) (host : (w.code c.self).isSome)
    (known : Registered w) : Installed w c s data salt value a post := by
  obtain ⟨live, code, r, middle, made, valid, where_, free, sent⟩ := dep
  rw [oracle] at made sent free code
  obtain ⟨address, apart, clear, fresh, nonce, same⟩ :=
    start (d := d + 1) (c := c) known made valid host
  obtain ⟨before, env, target, after, self, first, frame, kept, ran, rfl⟩ :=
    forwarded (c := c) known apart clear fresh nonce sent
  change (w.lookup a _).isSome = false at free
  change (w.lookup a _).isSome = true at code
  rw [State.account_enter] at code
  have changes : (after.account r a).created ≠ (before.account r a).created := by
    intro h
    simp only [World.lookup, h, kept] at code
    exact Bool.false_ne_true (free.symm.trans code)
  have toChild : (CreationRequest.mk value data none).target env.self before.nonce = a := by
    rw [self, first, where_]
    rfl
  simp only [World.create, Bool.false_or, toChild] at ran
  have noChange : (({before with nonce := before.nonce + 1} : State).account r a).created =
      (before.account r a).created := by
    simp only [State.account]
    split <;> rfl
  split at ran
  · cases ran; exact absurd rfl changes
  split at ran
  · cases ran; exact absurd noChange changes
  rename_i unoccupied
  split at ran
  · cases ran; exact absurd noChange changes
  rename_i installed built
  cases ran
  have different : c.self ≠ a := by
    intro eq
    apply unoccupied
    exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl (eq ▸ host))))
  have other : a ≠ r := by
    intro eq
    apply unoccupied
    rw [self, eq, State.account_self, first]
    simp
  rw [self] at built changes unoccupied ⊢
  simp only [World.construct] at built
  split at built
  · cases built
    apply False.elim
    apply changes
    rw [State.account_enter, State.account_self]
    have absent : (before.account r a).created = none := by
      cases h : (before.account r a).created with
      | none => rfl
      | some bytes => simp [h] at unoccupied
    exact absent.symm
  split at built
  · contradiction
  rename_i image seen
  simp only [evm_simp] at built
  simp at built
  obtain ⟨done, ran, rfl⟩ := built
  refine ⟨by rw [where_, address]; rfl, different,
    image, {env with self := a, caller := r, callvalue := value, oracle := w.oracle d},
    World.initial { before with nonce := before.nonce + 1 } r a value, done, seen,
    rfl, address, rfl, rfl, rfl, ?_, ran, ?_, ?_⟩
  · simp [World.initial, State.account, different, apart] at frame ⊢
    exact frame.trans same
  · simp [State.enter, State.account, different, apart]
  · simp [State.enter, State.account, other]
    rfl

end Omegyu.Create3
