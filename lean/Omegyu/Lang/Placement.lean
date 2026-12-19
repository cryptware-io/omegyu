import Omegyu.Lang.Layout

/-!
# Root proposals and nested record shapes

A root has a region and namespace. A nested record inherits its
parent's region and offsets are relative to the parent's base.
-/

namespace Omegyu

/-- Each unpinned root has a namespace independent of its neighbors.
Only members within a root share a contiguous allocation. -/
def Layout.propose (requests : List (FieldDecl × Option Nat)) : List Placed :=
  requests.map fun (f, base) => ⟨f, match base with
    | some n => n
    | none => Layout.namespaceSlot f.name⟩

namespace Layout

/-- A relative record layout is ordered by slot. Gaps have a span but no
readable value, so even a large offset costs a single shape node. -/
def recordFrom (start : Nat) : List Placed → Shape
  | [] => .value .unit
  | p :: ps => .prod (.gap (p.base - start))
      (.prod p.decl.shape (recordFrom p.stop ps))

/-- A record inherits its region from the place holding it. -/
def record (l : Layout)
    (_ordered : l.placed.Pairwise (fun a b => a.stop ≤ b.base) := by derived decide) : Shape :=
  recordFrom 0 l.placed

end Layout

end Omegyu
