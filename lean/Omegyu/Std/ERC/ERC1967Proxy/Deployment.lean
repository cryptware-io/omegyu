import Omegyu.Std.ERC.ERC1967Proxy.Law
import Omegyu.Logic.Interface

/-! # From proxy constructor calldata to the installed initializer

The world must resolve the implementation at the chosen address. The
method must be routed unambiguously. A successful deployment then implies
the actual method ran in the proxy's account with the supplied arguments.

Omitting the proxy upgrade and delegation record from the initial state
broke `delegated` with a passing control.
-/

namespace Omegyu.Std.ERC1967Proxy

def input {ι : Operand} (m : Method ι) (args : Values m.params) :=
  (Request.method m.sig (Values.encode m.params args)).data

def entry (s : State) (target : Address) (data : ByteArray) :=
  (upgraded s target).record (.delegate target data.data.toList)

/-- The contract installs what the method reads, and routes the method's
signature to it alone. -/
def Routed (impl : Contract) {ι : Operand} (m : Method ι) : Prop :=
  ∃ same : impl.immutables = ι,
    impl.methods.find? m.sig.reaches = some (same ▸ m : Method impl.immutables) ∧
      ∀ method ∈ impl.methods, method.selector = m.selector → m.sig.reaches method

private theorem called {impl : Contract} {ctx : Context} {data : ByteArray} {st post : State}
    (ran : (impl.dispatch ctx data st).map Prod.snd = .ok post) :
    ∃ out, impl.call ctx data st = .ok (out, post) := by
  unfold Contract.call
  cases h : impl.dispatch ctx data st with
  | error e => rw [h] at ran; contradiction
  | ok r => rw [h] at ran; cases ran; exact ⟨_, rfl⟩

theorem delegated (c : Context) (s post : State) (target : Address)
    (impl : Contract) (data : ByteArray) (w : World) (depth : Nat)
    (oracle : c.oracle = w.oracle (depth + 1))
    (installed : w.lookup target ((entry s target data).account c.self target) = some impl.respond)
    (small : data.data.toList.length < 2 ^ 256)
    (ok : (Fn.apply bootstrap.ctor (target, data.data.toList, ())).run c s = .ok ((), post)) :
    active post = target ∧ ∃ (ctx : Context) (out : ByteArray), ctx.self = c.self ∧
      ctx.caller = c.caller ∧ impl.call ctx data (entry s target data) = .ok (out, post) := by
  obtain ⟨-, -, ran, same⟩ := ERC1967Proxy.initialized c s target _ post small ok
  change c.oracle.delegate c.toEnv target _ (entry s target data) = _ at ran
  rw [oracle, World.delegate_implementation w depth impl _ _ _ _ installed] at ran
  let st := entry s target data
  let ctx : Context := { c with oracle := w.oracle depth
                                immutables := (st.account c.self target).immutables }
  have bytes : (⟨data.data.toList.toArray⟩ : ByteArray) = data := by simp
  rw [bytes] at ran
  change (impl.dispatch ctx data st).map Prod.snd = _ at ran
  obtain ⟨out, call⟩ := called ran
  exact ⟨same, ctx, out, rfl, rfl, call⟩

private theorem executed (impl : Contract) {ι : Operand} (m : Method ι) (args : Values m.params)
    (ctx : Context) (st : State) {out : ByteArray} {post : State}
    (routes : Routed impl m) (sized : Values.sized m.params = true)
    (bound : 32 * (Values.encode m.params args).length < 2 ^ 256)
    (call : impl.call ctx (input m args) st = .ok (out, post)) :
    ∃ (frame : Context) (result : m.result.denote),
      frame.self = ctx.self ∧ frame.caller = ctx.caller ∧
      m.call args frame st = .ok (result, post) := by
  obtain ⟨same, found, alone⟩ := routes
  subst same
  have dispatched := impl.call_method m found alone args sized bound ctx st
  change impl.call ctx (selectorBytes m.name m.params ++
    wordBytes (Values.encode m.params args)) st = _ at call
  rw [dispatched] at call
  split at call <;> try contradiction
  let frame := { ctx with input := (input m args) }
  change ((m.call args frame st).map _) = _ at call
  cases h : m.call args frame st with
  | error e => rw [h] at call; contradiction
  | ok r =>
    rw [h] at call
    cases call
    exact ⟨frame, r.1, rfl, rfl, h⟩

theorem invoked (c : Context) (s post : State) (target : Address)
    (impl : Contract) {ι : Operand} (m : Method ι) (args : Values m.params) (w : World)
    (depth : Nat)
    (oracle : c.oracle = w.oracle (depth + 1))
    (installed : w.lookup target ((entry s target (input m args)).account c.self target) =
      some impl.respond)
    (routes : Routed impl m) (sized : Values.sized m.params = true)
    (fits : 4 + 32 * (Values.encode m.params args).length < 2 ^ 256)
    (ok : (Fn.apply bootstrap.ctor (target, (input m args).data.toList, ())).run c s =
      .ok ((), post)) :
    active post = target ∧ ∃ (frame : Context) (result : m.result.denote),
      frame.self = c.self ∧ frame.caller = c.caller ∧
      m.call args frame (entry s target (input m args)) = .ok (result, post) := by
  let data := input m args
  have bound : 32 * (Values.encode m.params args).length < 2 ^ 256 := by omega
  have small : data.data.toList.length < 2 ^ 256 := by
    change (selectorBytes m.name m.params ++
      wordBytes (Values.encode m.params args)).data.toList.length < _
    rw [Array.length_toList, ByteArray.size_data, ByteArray.size_append, size_selectorBytes,
      size_wordBytes]
    exact fits
  let st := entry s target data
  obtain ⟨same, ctx, out, here, caller, call⟩ :=
    delegated c s post target impl data w depth oracle installed small ok
  obtain ⟨frame, r, self, sender, ran⟩ := executed impl m args ctx st routes sized bound call
  exact ⟨same, frame, r, self.trans here, sender.trans caller, ran⟩

end Omegyu.Std.ERC1967Proxy
