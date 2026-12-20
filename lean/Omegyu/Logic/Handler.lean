import Omegyu.Lang.Curried
import Omegyu.Logic.Wire

/-!
# Refer to installed handlers by their interface signatures

A source law can name a method without assuming its position in a module.
Use the same first match as `Contract.answer`. The result type and mutability
must agree as well. At the wire boundary, selectors must be unambiguous.

Looking up the last match instead of the first broke `route_handler`.
With passing controls, dropping parameter names broke `Module.find_handler`.
Changing the receiver broke `receiver_installed`. Substituting the default
for a parameter broke `Fn.apply_mapResult`. Setting the caller to zero
broke `Method.run_eq`. Clearing the installed name broke `handler_mem`
and `route_handler`.

Restricting membership to ABI methods broke `receiver_mem` with a
passing control.
-/

namespace Omegyu

variable {ι : Operand}

/-- Select the first method with the requested ABI name and inputs.
Require its output and mutability to agree as well. -/
private def Sig.installed (sig : Sig) (methods : List (Method ι))
    (answered : sig.AnsweredBy methods) : Method ι :=
  (methods.find? sig.reaches).get (by
    unfold Sig.AnsweredBy at answered
    simpa using congrArg Option.isSome answered)

private theorem Sig.selected (sig : Sig) (methods : List (Method ι))
    (answered : sig.AnsweredBy methods) :
    methods.find? sig.reaches = some (sig.installed methods answered) ∧
    (sig.installed methods answered).sig = sig := by
  have found : methods.find? sig.reaches = some (sig.installed methods answered) :=
    (Option.some_get _).symm
  unfold Sig.AnsweredBy at answered
  rw [found] at answered
  exact ⟨found, Option.some.inj answered⟩

/-- Evaluate a component law before assembling the full contract. -/
def Module.handler (m : Module ι) (sig : Sig)
    (answered : sig.AnsweredBy m.methods := by unfold Sig.AnsweredBy; rfl) : Method ι :=
  sig.installed m.methods answered

theorem Module.find_handler (m : Module ι) (sig : Sig) (answered : sig.AnsweredBy m.methods) :
    m.methods.find? sig.reaches = some (m.handler sig answered) ∧
    (m.handler sig answered).sig = sig :=
  sig.selected m.methods answered

namespace Contract

variable (c : Contract) (sig : Sig)

/-- Look up the installed body. Lean checks the signature at the use site. -/
def handler (answered : sig.AnsweredBy c.methods := by unfold Sig.AnsweredBy; rfl) :
    Method c.immutables :=
  sig.installed c.methods answered

/-- Apply a law for all entries to the handler named by an interface. -/
theorem handler_mem (answered : sig.AnsweredBy c.methods := by unfold Sig.AnsweredBy; rfl) :
    c.handler sig answered ∈ c.entries :=
  List.mem_append_left _ (List.mem_of_find?_eq_some (sig.selected c.methods answered).1)

/-- On a collision-free dispatch table the selector reaches this exact
handler, including any guards that the contract added during assembly. -/
theorem route_handler (answered : sig.AnsweredBy c.methods)
    (distinct : ∀ m ∈ c.methods, m.selector = selector sig.name sig.params → sig.reaches m) :
    c.route (selector sig.name sig.params) = some (c.handler sig answered) ∧
    (c.handler sig answered).sig = sig := by
  rw [route_selector c sig distinct]
  exact sig.selected c.methods answered

/-- The handler for an empty message. Its presence is part of the
contract, independent of the number of ABI methods. -/
def receiver (present : c.receive.isSome := by rfl) : Method c.immutables :=
  (c.receive.get present).method

theorem receiver_installed (present : c.receive.isSome) :
    c.receive.map Receiver.method = some (c.receiver present) := by
  exact (congrArg (Option.map Receiver.method) (Option.some_get present)).symm

/-- Entry-wide proofs cover the installed receiver as well. -/
theorem receiver_mem (present : c.receive.isSome := by rfl) :
    c.receiver present ∈ c.entries := by
  simp [entries, entered, c.receiver_installed present]

end Contract

variable {α : Type} {ts : List Ty}

/-- Transform the statement once all arguments have arrived. Preserve
the curried interface so callers can supply each value directly. -/
def Fn.mapResult {t : Ty} (k : Stmt Ty.denote ι t → α) :
    {ts : List Ty} → Fn Ty.denote ι ts t → Values.Curried ts α
  | [], body => k body
  | _ :: _, body => fun x => mapResult k (body x)

/-- Pass ordinary arguments in a source law, followed by the context and
state. A getter takes just the context and state. -/
def Method.run (m : Method ι) :
    Values.Curried m.params (Context → State → Result m.result.denote) :=
  Fn.mapResult (fun b => b.indexed.run) m.body

theorem Fn.apply_mapResult {t : Ty}
    (k : Stmt Ty.denote ι t → α) (body : Fn Ty.denote ι ts t) (args : Values ts) :
    Values.apply (Fn.mapResult k body) args = k (Fn.apply body args) := by
  induction ts with
  | nil => rfl
  | cons _ _ ih =>
    obtain ⟨x, xs⟩ := args
    exact ih (body x) xs

theorem Method.run_eq (m : Method ι) (args : Values m.params) (c : Context) (s : State) :
    Values.apply m.run args c s = m.call args c s :=
  congrFun (congrFun (Fn.apply_mapResult
    (fun b ctx state => b.indexed.run ctx state) m.body args) c) s

end Omegyu
