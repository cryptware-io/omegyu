import Omegyu.Lang.Policy
import Omegyu.Logic.Effect

/-!
# Laws of every method

What holds of every method of a module or a contract, and how it is carried
through composition and through a policy.  A contract's law about all its
routes is then the conjunction of its parts' laws, and a policy's law is
proved once, about the policy.
-/

namespace Omegyu

variable {ι : Operand}

theorem Stmt.ReadOnly.indexed {x : Stmt Ty.denote ι τ} (h : Stmt.ReadOnly x) :
    Stmt.ReadOnly x.indexed := by
  induction h with
  | bind _ _ a b => exact .bind a b
  | ite _ _ a b => exact .ite a b
  | loop _ body => exact .loop body
  | load r =>
    exact r.path.protect_preserves r.region r.name r.info (P := Stmt.ReadOnly)
      (.load r) fun _ _ k => .bind (.load _) fun _ => .ite k (.panic 0x32)
  | _ => simp only [Stmt.indexed]; constructor <;> assumption

namespace Method

/-- A call of a method under a policy runs the method's statement as the
policy wraps it. -/
theorem call_around (p : Policy ι) (m : Method ι) (args : Values m.params) (c : Context)
    (s : State) :
    (m.around p).call args c s
      = ((p.wrap m.mutability).apply (Fn.apply m.body args)).indexed.run c s := by
  show (Fn.apply (Fn.map (p.wrap m.mutability).apply m.body) args).indexed.run c s = _
  rw [Fn.apply_map]

/-- A view that ends well ends in the state it started from. -/
theorem view_state (m : Method ι) (view : m.mutability = .view) {args : Values m.params}
    {c : Context} {s s' : State} {result : m.result.denote}
    (ok : m.call args c s = .ok (result, s')) : s' = s :=
  ((m.reads view).apply args).indexed.state c s result s' ok

end Method

namespace Module

/-- What holds of every method of a module. -/
def All (P : Method ι → Prop) (M : Module ι) : Prop := ∀ m ∈ M.methods, P m

theorem all_append {P : Method ι → Prop} {A B : Module ι} : (A ++ B).All P ↔ A.All P ∧ B.All P := by
  show (∀ m ∈ A.methods ++ B.methods, P m) ↔ _
  simp only [List.mem_append]
  exact ⟨fun h => ⟨fun m mem => h m (.inl mem), fun m mem => h m (.inr mem)⟩,
    fun h m mem => mem.elim (h.1 m) (h.2 m)⟩

/-- What a policy gives every method it wraps holds of every method of the
module under it. -/
theorem all_around {P : Method ι → Prop} {p : Policy ι} {M : Module ι}
    (each : ∀ m ∈ M.methods, P (m.around p)) : (M.around p).All P := by
  intro m mem
  obtain ⟨inner, innerMem, rfl⟩ := List.mem_map.mp mem
  exact each inner innerMem

/-- A policy changes no method's name, parameters, result or mutability. -/
theorem interface_around (p : Policy ι) (M : Module ι) :
    (M.around p).methods.map (fun m => (m.name, m.params, m.result, m.mutability))
      = M.methods.map (fun m => (m.name, m.params, m.result, m.mutability)) := by
  show (M.methods.map (·.around p)).map _ = _
  rw [List.map_map]
  rfl

end Module

namespace Contract

/-- What holds of every way into a contract: its methods and its receiver. -/
def All (C : Contract) (P : Method C.immutables → Prop) : Prop := ∀ m ∈ C.entries, P m

/-- The ways into a contract under a policy are the contract's, each under
the policy. -/
theorem entered_around (p : Policy ι) (methods : List (Method ι))
    (receive : Option (Receiver ι)) :
    entered (methods.map (·.around p)) (receive.map (·.around p))
      = (entered methods receive).map (·.around p) := by
  cases receive <;> simp [entered, Receiver.method_around]

/-- What a policy gives every method it wraps holds of every way into the
contract under it. -/
theorem all_around {C : Contract} {P : Method C.immutables → Prop} {p : Policy C.immutables}
    {extra : Layout.For p.fields}
    {fresh : ∀ a ∈ C.layout.placed, ∀ b ∈ extra.layout.placed, a.Distinct b}
    {apart : ∀ a ∈ C.layout.placed, ∀ b ∈ extra.layout.placed, a.Apart b}
    {placed : ∀ root ∈ gathered Stmt.touched C.ctor
        (entered (C.methods.map (·.around p)) (C.receive.map (·.around p))),
      root ∈ (C.layout.append extra.layout apart fresh).decls}
    {emits : (C.declared.raising p.errors).Emits (gathered Stmt.emitted C.ctor
        (entered (C.methods.map (·.around p)) (C.receive.map (·.around p))))}
    {raises : (C.declared.raising p.errors).Raises (gathered Stmt.raised C.ctor
        (entered (C.methods.map (·.around p)) (C.receive.map (·.around p))))}
    {uniform : UniformBodies C.ctor (C.methods.map (·.around p)) (C.receive.map (·.around p))}
    {ownership : Ownership C.ctor
      (entered (C.methods.map (·.around p)) (C.receive.map (·.around p)))}
    (each : ∀ m ∈ C.entries, P (m.around p)) :
    (C.around p extra fresh apart placed emits raises uniform ownership).All P := by
  intro m mem
  have wrapped : m ∈ (C.entries.map (·.around p) : List (Method C.immutables)) := by
    rw [Contract.entries, ← entered_around]
    exact mem
  obtain ⟨inner, innerMem, rfl⟩ := List.mem_map.mp wrapped
  exact each inner innerMem

/-- No view of any contract changes the state. -/
theorem views_keep_state (C : Contract) :
    C.All fun m => m.mutability = .view → ∀ (args : Values m.params) (c : Context) (s s' : State)
      (result : m.result.denote), m.call args c s = .ok (result, s') → s' = s :=
  fun m _ view _ _ _ _ _ ok => m.view_state view ok

end Contract
end Omegyu
