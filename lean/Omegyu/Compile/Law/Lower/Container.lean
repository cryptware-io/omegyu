import Omegyu.Compile.Law.Lower.Access
import Omegyu.Compile.Law.Lower.Slot
import Omegyu.Logic.StorageWindow

/-! # Resolving the shape and storage trace at a source path -/

namespace Omegyu

namespace Shape

/-- Resolve the storage container, before taking its count or tag.
The source path omits these final projections. -/
def container : Shape → List Step → Option Shape
  | shape, [] => some shape
  | .map _ rest, .key _ :: path => container rest path
  | .list item, .item _ :: path => container item path
  | .prod left _, .fst :: path => container left path
  | .prod _ right, .snd :: path => container right path
  | .sum alts, .alt i :: path => alts[i]?.bind fun a => container a path
  | _, _ => none

private theorem container_append (s : Shape) (path more : List Step) :
    s.container (path ++ more) =
      (s.container path).bind fun a => a.container more := by
  induction path generalizing s with
  | nil => rfl
  | cons step path ih =>
    cases step <;> cases s <;> simp only [List.cons_append, container, ih, Option.bind_assoc]
    all_goals rfl

private theorem selected {alts : List Shape} {a : Shape} (i : Alt alts a) :
    alts[i.index]? = some a := by
  induction i with
  | here => rfl
  | there _ ih => exact ih

theorem container_eval {top σ : Shape} {p : Path Ty.denote top σ}
    {ctx : Context} {path : List Step}
    (node : σ ≠ .value .u256) (resolved : p.eval ctx = .ok path) :
    top.container path = some σ := by
  induction p generalizing path with
  | here =>
    cases resolved
    rfl
  | tag | count => exact False.elim (node rfl)
  | fst p ih | snd p ih | alt p _ ih =>
    simp only [Path.eval] at resolved
    cases h : p.eval ctx <;> rw [h] at resolved <;> cases resolved
    rw [container_append, ih (by intro bad; cases bad) h]
    simp [container, selected]
  | key p k ih | item p k ih =>
    simp only [Path.eval] at resolved
    cases h : p.eval ctx <;> rw [h] at resolved
    · contradiction
    simp only [bind, Except.bind] at resolved
    cases value : k.eval ctx <;> rw [value] at resolved <;> cases resolved
    rw [container_append, ih (by intro bad; cases bad) h]
    rfl

/-- Resolve the prefix once. The same trace continues from the selected
container, even below mappings, alternatives and nested lists. -/
theorem container_trace {s a : Shape} {path : List Step} (found : s.container path = some a)
    (more : List Step) (o : Nat) :
    s.trace (path ++ more) o = Slot.extend (s.trace path 0) (a.trace more o) := by
  induction path generalizing s with
  | nil =>
    simp only [container, Option.some.injEq] at found
    subst s
    rw [List.nil_append, trace_nil, Slot.extend_nil]
  | cons step path ih =>
    cases step <;> cases s <;> simp only [container] at found <;> try contradiction
    case alt.sum =>
      obtain ⟨b, selected, inner⟩ := Option.bind_eq_some_iff.mp found
      simp only [List.cons_append, trace, traceAlts_get _ _ selected, Slot.extend_shift, ih inner]
    all_goals simp only [List.cons_append, trace, Slot.extend_hop, Slot.extend_shift, ih found]

end Shape

end Omegyu
