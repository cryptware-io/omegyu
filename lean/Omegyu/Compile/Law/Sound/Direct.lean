import Omegyu.Compile.Law.Sound.Invocation

/-!
# Direct calls between installed contracts

An implementation is selected by the source world's lookup and the
network's code address. The caller need not assume an answer from a
registered target. A typed request must agree on the ABI and read mode.
-/

namespace Omegyu.Compile.Network.Invocation

variable {calls : Calls} {net : Network calls} {used : Domain}
  {x : Invocation calls} {e : Endpoint calls} {s : State} {m : Ir.Machine}
  {i : Interaction} {gas : CallGas} {w : World} {n : Nat} {static : Bool}

/-- The entry environment of an ordinary call or a typed view. -/
def direct (x : Invocation calls) (i : Interaction) (e : Endpoint calls) (inner : Oracle) :
    Context :=
  { x.ctx.toEnv with
    self := i.target, caller := x.msg.self, callvalue := i.value
    immutables := e.words, oracle := inner }

def Send.direct (i : Interaction) (gas : CallGas) : Send :=
  ⟨⟨Sim.mode i.request, gas⟩, i.target, i.value, i.request.data⟩

theorem mode_cases (req : Request) :
    Sim.mode req = .ordinary ∨ Sim.mode req = .static := by
  cases req <;> simp [Sim.mode, Ir.CallKind.ofView] <;> split <;> simp

private theorem direct_self (x : Invocation calls) (m : Ir.Machine) (i : Interaction)
    (gas : CallGas) (e : Endpoint calls) (inner : Oracle) :
    (x.via m (.direct i gas) e inner).msg.self = i.target := by
  rcases mode_cases i.request with h | h <;> simp [via, Send.direct, Emit.calleeMessage, h]

private theorem direct_ctx (x : Invocation calls) (m : Ir.Machine) (gas : CallGas)
    (e : Endpoint calls) (inner : Oracle)
    (zero : (Sim.mode i.request).noTransfer → i.value = 0) :
    (x.via m (.direct i gas) e inner).ctx = x.direct i e inner := by
  rcases mode_cases i.request with h | h
  · simp [via, ctx, Send.direct, Emit.calleeMessage, direct, h]
  · have noValue := zero (by rw [h]; rfl)
    simp [via, ctx, Send.direct, Emit.calleeMessage, direct, h, noValue]

/-- A source binding, independent of the machine or any proposed reply. -/
structure Binding (x : Invocation calls) (s : State) (target : Address)
    (e : Endpoint calls) (w : World) (n : Nat) (static : Bool) : Prop where
  oracle : x.oracle = w.oracle (n + 1) static
  inherited : static → x.msg.static
  lookup : w.lookup target (s.account x.msg.self target) = some e.contract.respond
  words : (s.account x.msg.self target).immutables = e.words

theorem Binding.respond (link : x.Binding s i.target e w n static) (gas : CallGas) :
    x.oracle.respond ⟨x.ctx.toEnv, gas⟩ i s =
      (e.contract.respond static .plain i.request (x.direct i e (w.oracle n static)) (s.enter x.msg.self i.target)).map
        (fun (ws, post) => (ws, post.enter i.target x.msg.self)) := by
  rw [link.oracle]
  simp only [World.oracle, World.child, Option.map, Option.or, World.run, ctx, State.account_enter, link.lookup, link.words]
  cases h : e.contract.respond static .plain i.request (x.direct i e (w.oracle n static)) (s.enter x.msg.self i.target)
    <;> simp [direct, ctx] at h ⊢ <;> rw [h] <;> rfl

private theorem view_unchanged {c : Contract} {req : Request} {ctx : Context}
    {ws : List U256} {post : State} (view : (Sim.mode req).noTransfer)
    (ran : c.respond static .plain req ctx s = .ok (ws, post)) : post = s := by
  cases req with
  | ether | raw => contradiction
  | method sig args =>
    have read : sig.view := by
      cases h : sig.view <;> simp [Sim.mode, Ir.CallKind.ofView, h, Ir.CallKind.noTransfer] at view ⊢
    simp only [Contract.respond, Contract.answer, read, Bool.true_and] at ran
    split at ran
    · contradiction
    rename_i method found
    split at ran
    · contradiction
    split at ran
    · contradiction
    rename_i ok
    split at ran
    · contradiction
    rename_i values _
    split at ran
    · rename_i result after success
      cases ran
      have isView : method.mutability = .view := by simpa using ok
      cases static
      · exact method.view_state isView success
      · have h := ((method.reads isView).apply values).indexed
        exact h.state _ _ _ _ ((h.static_eq _ _).symm.trans success)
    · contradiction

/-- Only typed calls decode return words. Their memory limit is a
domain condition on the source value, never an assumed EVM outcome. -/
def ReplyFits (static : Bool) (e : Endpoint calls) (req : Request) (ctx : Context) (st : State) : Prop :=
  ∀ sig args, req = .method sig args → ∀ ws post, e.contract.respond static .plain req ctx st = .ok (ws, post) →
    32 * ws.length < 2 ^ 64

theorem Rel.code (rel : x.Rel net used s m) {target : Address}
    (found : net.lookup target = some e) : m.codeSize target ≠ 0 ∧ m.codeSize target < 2^256 := by
  obtain ⟨code, bound⟩ := rel.loaded _ _ found
  rw [Ir.Machine.codeSize, code]
  exact ⟨e.code_nonempty, bound⟩

theorem Rel.present (rel : x.Rel net used s m) (found : net.lookup i.target = some e) :
    ¬Sim.MissingCode x.ctx.tx i m := by
  obtain ⟨live, bound⟩ := rel.code found
  unfold Sim.MissingCode
  split
  · exact id
  · exact id
  · split
    · exact fun zero => live ((Codec.ofNat_eq_zero bound).mp zero)
    · exact fun h => live h.1

abbrev Continuation (calls : Calls) := Invocation calls → State → Prop

/-- Require a funded execution at each represented entry. A continuation
only has to cover the child invocation, never justify the child's answer. -/
def Runs (net : Network calls) (used : Domain)
    (next : Continuation calls) (x : Invocation calls) (before : State)
    (q : Send) (e : Endpoint calls) (inner : Oracle) (entry : State) : Prop :=
  ∀ m, x.Rel net used before m →
    x.Executed net m q e ∧ next (x.via m q e inner) entry

def Direct (net : Network calls) (used : Domain)
    (next : Continuation calls) (x : Invocation calls) (i : Interaction)
    (gas : CallGas) (s : State) (e : Endpoint calls) : Prop :=
  (∀ sig args, i.request = .method sig args → e.Supports sig) ∧
  ((Sim.mode i.request).noTransfer → i.value = 0) ∧
  ∃ w n static, x.Binding s i.target e w n static ∧
    ReplyFits static e i.request (x.direct i e (w.oracle n static)) (s.enter x.msg.self i.target) ∧
    x.Runs net used next s (.direct i gas) e (w.oracle n static) (s.enter x.msg.self i.target)

variable {next : Continuation calls}

def Sound (net : Network calls) (used : Domain) (parent : Invocation calls)
    (next : Continuation calls) : Prop :=
  ∀ ⦃child s⦄, parent.depth < Evm.callDepth → child.depth = parent.depth + 1 →
    next child s → child.Valid net used s

theorem Direct.answers (h : x.Direct net used next i gas s e)
    (host : x.Hosted net used) (found : net.lookup i.target = some e)
    (ih : x.Sound net used next) :
    Sim.Answers (x.Rel net used) x.active (machineChildren x.block x.msg x.depth).call i s gas := by
  obtain ⟨supports, zero, w, n, static, link, bound, runs⟩ := h
  constructor
  case noCode =>
    intro m rel missing
    exact False.elim (rel.present found missing)
  intro kind m rel mode _
  subst kind
  obtain ⟨ran, nested⟩ := runs m rel
  have agree := ran.reflects (ih ran.1 rfl nested) (by
    intro start mir
    rw [direct_self]
    exact ((host.focus mir).mpr rel).enter _)
  rw [direct_self, direct_ctx x m gas e _ zero] at agree
  change Reflects net used x.msg.self i.target (x.answer m (.direct i gas))
    (e.contract.call (x.direct i e (w.oracle n static)) i.request.data (s.enter x.msg.self i.target))
    at agree
  have checked := ran.static_eq (x.direct i e (w.oracle n static)) (s.enter x.msg.self i.target)
    static (fun restricted => .inr (link.inherited restricted))
  change e.contract.call _ i.request.data _ static = e.contract.call _ i.request.data _ false at checked
  rw [← checked, Contract.call_respond _ _ _ _
    (fun sig args eq => (supports sig args eq).wired) static] at agree
  have response : x.active.oracle.respond ⟨x.active.toEnv, gas⟩ i s = _ := link.respond gas
  rw [response]
  generalize reply : e.contract.respond static .plain i.request (x.direct i e (w.oracle n static))
    (s.enter x.msg.self i.target) = src at agree ⊢
  unfold answer Send.direct at agree
  simp only [machineChildren]
  generalize Emit.machineCall x.block x.msg x.depth ⟨Sim.mode i.request, gas⟩
    i.target i.value i.request.data m = actual at agree ⊢
  cases src with
  | error f =>
    cases actual with
    | returned => contradiction
    | reverted data =>
      have eq : data = f.data := agree
      change Sim.Reverts i.request data f.data
      cases i.request <;> first | exact eq | trivial
  | ok pair =>
    obtain ⟨ws, post⟩ := pair
    cases actual with
    | reverted => contradiction
    | returned out after =>
      obtain ⟨bytes, world, mir, held⟩ : out = wordBytes ws ∧
          ∃ world, Emit.Mirrors x.msg.self after world ∧ net.Realizes used i.target post world :=
        agree
      constructor
      · cases req : i.request with
        | ether | raw => trivial
        | method sig args => exact ⟨bytes, bound _ _ req _ _ reply⟩
      · apply (host.focus mir).mp
        split
        · rename_i view
          have same := view_unchanged view reply
          rw [same] at held
          exact ⟨held.loaded, fun a => by simpa only [State.account_enter] using held.accounts a⟩
        · exact held.enter _

end Omegyu.Compile.Network.Invocation
