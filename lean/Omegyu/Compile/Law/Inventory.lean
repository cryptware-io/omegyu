import Omegyu.Compile.Contract

/-!
# Public routes in the lowered dispatcher

The inventory pins method types, mutability, order and reception of
empty calldata. A table returned by lowering has exactly those selectors.
The compiler separately rejects collisions before installing the table.

With a passing control, incrementing each selector in the lowering step
broke `dispatch_keys`. Changing the mutability of an installed route
broke the escrow and delegation inventories.
-/

namespace Omegyu.Compile

private theorem dispatch_keys {ι : Operand} (ms : List (Method ι)) {g g' : Lowering}
    {ps : List (U256 × Ir.Code)} (ok : (dispatchTable ms).run g = .ok (ps, g')) :
    ps.map Prod.fst = ms.map Method.selector := by
  induction ms generalizing g ps with
  | nil =>
    change Except.ok ([], g) = _ at ok
    cases ok
    rfl
  | cons m ms ih =>
    unfold dispatchTable at ok
    rw [List.mapM_cons] at ok
    simp only [StateT.run_bind, StateT.run_pure] at ok
    cases first : (method m).run g with
    | error e => rw [first] at ok; cases ok
    | ok pair =>
      obtain ⟨code, next⟩ := pair
      rw [first] at ok
      change (do
        let (rest, last) ← (dispatchTable ms).run next
        pure ((m.selector, code) :: rest, last) : Except String _) = _ at ok
      cases tail : (dispatchTable ms).run next with
      | error e => rw [tail] at ok; cases ok
      | ok pair =>
        obtain ⟨rest, last⟩ := pair
        rw [tail] at ok
        cases ok
        exact congrArg (List.cons m.selector) (ih tail)

/-- Pin the whole public surface with typed signatures. The selector
equation is usable at any lowering state, even with a custom layout. -/
structure Dispatch (c : Contract) (api : List Sig) (receiver := false) : Prop where
  methods : c.methods.map Method.sig = api
  receive : c.receive.isSome = receiver
  selectors : ∀ {g g' : Lowering} {ps : List (U256 × Ir.Code)},
    (dispatchTable c.methods).run g = .ok (ps, g') →
      ps.map Prod.fst = api.map (fun s => selector s.name s.params) := fun ok => by
    rw [dispatch_keys c.methods ok, ← methods, List.map_map]
    rfl

end Omegyu.Compile
