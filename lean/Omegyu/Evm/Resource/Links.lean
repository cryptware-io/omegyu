import Omegyu.Evm.Resource.Boundary
import Omegyu.Evm.Gas.Precompile.Reference

/-!
# Composing reference executions along actual message calls

A registry identifies requests whose own outgoing calls are covered.
Its closure need only hold on reached edges. Recursion on the remaining
EVM call depth permits cycles, callbacks and reentrant invocations.
-/

namespace Omegyu.Evm.Gas.Replay

abbrev Registry := {g : Nat} → Request g → Prop

variable {oracle : Oracle} {known : Registry} {g : Nat} {r : Request g} {out : Answer g 0}

def Descendants (oracle : Oracle) (r : Request g) : Prop :=
  Children oracle r.original r.depth g r.journal (.enter r.block r.msg r.world)

/-- Match the visible result and the success world. On failure the
caller restores its own world using the continuation law. -/
def Handles (oracle : Oracle) (known : Registry) (r : Request g) (out : Answer g 0)
    (budget : Option Nat) : Prop :=
  Fork.Child oracle r out → (known r → Descendants oracle r) →
    ∃ n, ∀ fuel ≥ n,
      (if r.msg.code.size = 0 then Except.ok (r.msg.noCode budget, r.world)
       else (Frame.run .unbounded fuel r.depth r.world (.enter r.block r.msg r.world)).settle) =
        .ok (out.result.visible, out.result.world r.world)

variable {budget : Option Nat}

theorem Handles.empty {a : Address} (target : r.msg.codeAddress = some a)
    (inactive : a ∉ Fork.prague.system.precompiles) (missing : r.msg.tx.precompiles a = none)
    (empty : r.msg.code.size = 0) (localOnly : oracle r = none) :
    Handles oracle known r out budget := by
  intro child _
  simp only [Fork.Child, localOnly] at child
  have source := Fork.source child
  simp only [Fork.Source, Request.native, target, inactive, decide_false, Bool.false_eq_true,
    ↓reduceIte, Option.isNone_some, empty] at source
  obtain ⟨body, rfl, _, _, eq⟩ := source
  exact ⟨0, fun _ _ => by simp [empty, Message.noCode, target, Option.bind, missing, eq,
    Exit.visible, Exit.world]⟩

/-- Only the reached request must use the registered native pricing
and semantics. Other requests can use different providers. -/
theorem Handles.native {t : Precompile.Table .prague} {host : Precompile.Host}
    {a : Address} {q : Precompile.Quote} (target : r.msg.codeAddress = some a)
    (registered : r.msg.tx.precompiles a = t.reference host a)
    (empty : r.msg.code.size = 0)
    (priced : t.quote a r.msg.data = some q) (covered : q.Covered budget g)
    (provider : oracle r = t.oracle host r := by rfl) :
    Handles oracle known r out budget := by
  intro child _
  have active : r.native := by
    have mem : a ∈ Fork.prague.system.precompiles := by
      apply Classical.byContradiction
      intro miss
      rw [(t.active _ _).mpr miss] at priced
      contradiction
    simp only [Request.native, target, decide_eq_true_eq]
    exact mem
  unfold Fork.Child at child
  cases done : oracle r with
  | none =>
    simp only [done] at child
    have source := Fork.source child
    rw [Fork.Source, ite_eq_left active] at source
    obtain ⟨reply, eq, _⟩ := source
    simp only [done] at eq
    contradiction
  | some reply =>
    simp only [done] at child
    have eq : out = reply.answer a := by simpa [target] using child
    obtain ⟨visible, world⟩ :=
      Precompile.Table.agreement target registered priced covered (provider.symm.trans done)
    rw [eq]
    exact ⟨0, fun _ _ => by simp [empty, Reply.answer, visible, world]⟩

def request (w : World) (d g : Nat) (j : Journal) (f : Frame) (sub : Subcall) (warm : Journal) :
    Request (grant w j g f) := ⟨f.block, w, d + 1, sub.msg, sub.world, warm⟩

/-- A proof obligation at the caller mentions the actual grant, target,
code and transaction. It need not postulate any reference-machine result. -/
def Links (oracle : Oracle) (known : Registry) (w : World) (d initial : Nat)
    (journal : Journal) (root : Frame) : Prop :=
  ∀ {g j f sub o u j' left cap}, Visit @oracle w d initial journal root g j f cap →
    Call oracle w d g j f sub o u j' left →
    d < callDepth → ∀ {a warm}, Boundary f sub a → Accesses Fork.prague.spec w j f warm →
      ∀ out, Fork.Child oracle (request w d g j f sub warm) out →
        Handles oracle known (request w d g j f sub warm) out cap

def Closed (oracle : Oracle) (known : Registry) : Prop :=
  ∀ {g} {r : Request g}, known r →
    Links oracle known r.original r.depth g r.journal (.enter r.block r.msg r.world)

variable {w : World} {d initial : Nat} {journal : Journal} {root : Frame}

private theorem resolve (links : Links oracle known w d initial journal root)
    (nested : d < callDepth → ∀ {g} {r : Request g}, r.depth = d + 1 → known r → Descendants oracle r) :
    Children oracle w d initial journal root := by
  intro g j f sub o u j' left cap here hit
  obtain ⟨⟨a, site⟩, action⟩ := message_boundary hit.ordinary hit.step
  obtain ⟨warm, access, xs, settled⟩ := hit.reply
  by_cases deep : callDepth ≤ d
  · have capped : Fork.prague.system.callDepth ≤ d := deep
    simp only [enter, capped, ↓reduceIte] at settled
    cases settled
    exact ⟨0, fun _ _ => ⟨_, _, by rw [answer, ite_eq_left deep], site.refused _ _⟩⟩
  · have room : ¬Fork.prague.system.callDepth ≤ d := deep
    simp only [enter, action, room, ↓reduceIte] at settled
    cases settled with
    | completed priced =>
      rename_i ans
      have below := Nat.lt_of_not_ge deep
      obtain ⟨n, replay⟩ := links here hit below site access ans priced priced (nested below rfl)
      refine ⟨n, fun fuel le => ⟨_, _, ?_, site.rollback ans.result⟩⟩
      rw [answer, ite_eq_right deep]
      exact replay fuel le

/-- A closed set of certifications discharges every reached edge.
No acyclicity, global gas induction or exclusion of callbacks is needed. -/
theorem Links.children (links : Links oracle known w d initial journal root)
    (closed : Closed oracle known) : Children oracle w d initial journal root := by
  let n := callDepth
  have bound : callDepth ≤ d + n := Nat.le_add_left ..
  clear_value n
  induction n generalizing d w initial journal root with
  | zero =>
    apply resolve links
    intro room
    omega
  | succ n ih =>
    apply resolve links
    intro _ g r depth active
    exact ih (closed active) (by omega)

/-- The usual case of calls with no further callees. -/
theorem direct (links : Links oracle (fun _ => False) w d initial journal root) :
    Children oracle w d initial journal root :=
  links.children (fun {_ _} h => False.elim h)

end Omegyu.Evm.Gas.Replay
