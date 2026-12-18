import Omegyu.Lang.Contract

/-!
# What a contract does around every method

A policy is what goes around the methods of a contract: one change of
statements for views and one for the methods that may write, with the
storage roots those changes use.  Applying a policy maps it over every
method, so a guard is installed on a whole part or a whole contract in one
place and no method can be left out.

A policy does not look at a method's name.  To keep methods out of a
policy, apply it to the part that holds the others, then append.

What is true of every method under a policy is stated once, about the
policy, and lifted to every method of a module or a contract by the laws of
`Omegyu/Logic/Policy.lean`.
-/

namespace Omegyu

/-- A change of statements, whatever their variables and their type. -/
structure Wrap where
  apply : {V : Ty → Type} → {τ : Ty} → Stmt V τ → Stmt V τ

namespace Wrap

/-- The change that changes nothing. -/
def id : Wrap := ⟨fun st => st⟩

/-- One change around another. -/
def comp (outer inner : Wrap) : Wrap := ⟨fun st => outer.apply (inner.apply st)⟩

end Wrap

/-- What goes around the methods of a contract.  The change around views
keeps them read-only, with the proof of it. -/
structure Policy where
  /-- The storage roots the policy uses. -/
  fields : List FieldDecl := []
  claims : List Reservation := []
  /-- The errors the policy's code reverts with. -/
  errors : List ErrorDecl := []
  /-- What goes around a view. -/
  view : Wrap := .id
  /-- What goes around a method that may write. -/
  write : Wrap := .id
  quiet : ∀ {τ : Ty} (st : Stmt Ty.denote τ), st.ReadOnly → (view.apply st).ReadOnly := by
    intro _ _ holds
    exact holds

namespace Policy

/-- The change a policy puts around a method of some mutability. -/
def wrap (p : Policy) : Mutability → Wrap
  | .view => p.view
  | .nonpayable | .payable => p.write

/-- The policy that changes nothing. -/
def none : Policy := {}

/-- One policy around another. -/
def comp (outer inner : Policy) : Policy where
  claims := inner.claims ++ outer.claims
  fields := inner.fields ++ outer.fields.filter (· ∉ inner.fields)
  errors := inner.errors ++ outer.errors.filter (· ∉ inner.errors)
  view := outer.view.comp inner.view
  write := outer.write.comp inner.write
  quiet st holds := outer.quiet _ (inner.quiet st holds)

end Policy

namespace Method

/-- The method under a policy: the same interface, the body wrapped. -/
def around (p : Policy) (m : Method) : Method where
  name := m.name
  params := m.params
  result := m.result
  mutability := m.mutability
  body := Fn.map (p.wrap m.mutability).apply m.body
  reads view := by
    have quiet := m.reads view
    rw [view]
    exact Fn.All.map (fun st holds => p.quiet st holds) quiet
  names := m.names
  claims := m.claims ++ p.claims

end Method

/-- The receiver under a policy, wrapped as a payable method is. -/
def Receiver.around (p : Policy) (r : Receiver) : Receiver :=
  ⟨(p.wrap .payable).apply r.body, r.claims ++ p.claims⟩

/-- The receiver under a policy is, as a method, the receiver's method
under it. -/
theorem Receiver.method_around (p : Policy) (r : Receiver) :
    (r.around p).method = r.method.around p := rfl

namespace Module

/-- The module with a change made to every method.  The change may give a
method another signature, so the module implements no interface it was
built for. -/
def mapMethods (f : Method → Method) (M : Module) : Module := { methods := M.methods.map f }

/-- The module under a policy: every method wrapped, each keeping its
signature, so the module implements the interfaces it was built for. -/
def around (p : Policy) (M : Module) : Module :=
  { methods := M.methods.map (·.around p), interfaces := M.interfaces }

end Module

namespace Contract

/-- The contract under a policy: every method wrapped, the policy's roots
placed in their own namespaces and, when the contract pins its errors,
the policy's pinned after them.  The policy's roots must be distinct from
each other and from the contract's, and they must include every root the
policy's code uses, which `decide` finds out. -/
def around (p : Policy) (C : Contract)
    (extra : Layout.For p.fields := by apply Layout.For.namespaced <;> decide +kernel)
    (fresh : ∀ a ∈ C.layout.placed, ∀ b ∈ extra.layout.placed, a.Distinct b := by decide)
    (apart : ∀ a ∈ C.layout.placed, ∀ b ∈ extra.layout.placed, a.Apart b := by decide +kernel)
    (placed : ∀ root ∈ gathered Stmt.touched C.ctor
        (entered (C.methods.map (·.around p)) (C.receive.map (·.around p))),
      root ∈ (C.layout.append extra.layout apart fresh).decls :=
      by decide +kernel)
    (emits : (C.declared.raising p.errors).Emits (gathered Stmt.emitted C.ctor
        (entered (C.methods.map (·.around p)) (C.receive.map (·.around p)))) := by
      declared_proof)
    (raises : (C.declared.raising p.errors).Raises (gathered Stmt.raised C.ctor
        (entered (C.methods.map (·.around p)) (C.receive.map (·.around p)))) := by
      declared_proof)
    (bound : BoundResults C.ctor (C.methods.map (·.around p)) (C.receive.map (·.around p)) :=
      by decide +kernel)
    (uniform : UniformBodies C.ctor (C.methods.map (·.around p)) (C.receive.map (·.around p)) :=
      by uniform_proof)
    (ownership : Ownership C.ctor
      (entered (C.methods.map (·.around p)) (C.receive.map (·.around p))) := by ownership_proof) :
    Contract :=
  { C with
    layout := C.layout.append extra.layout apart fresh
    methods := C.methods.map (·.around p)
    receive := C.receive.map (·.around p)
    bound
    uniform
    ownership
    placed
    declared := C.declared.raising p.errors
    emits
    raises
    conforms := C.conforms.map (f := (·.around p)) fun _ => rfl }

end Contract
end Omegyu
