import Omegyu.Compile.Resources.Symbolic

/-!
# Combining ABI sizes with execution-dependent word counts

Partition calldata before interpreting bytecode. For every region, check
the proposed coefficients against the analysis. Nonnegative coefficients
make the result valid for every reply or workspace limit, including a
limit supplied later by a caller.

The controls passed. Accepting a rate one unit below the analyzed rate
broke `ReplyCost.fits`. Evaluating all inputs at size zero broke `checkSizes`.
-/

namespace Omegyu
open Evm.Gas

namespace Evm.Gas.ReplyCost

def covers (b a : ReplyCost) : Bool :=
  a.fixed ≤ b.fixed && a.rate ≤ b.rate && a.memory ≤ b.memory &&
    a.offset ≤ b.offset && a.stack ≤ b.stack

theorem fits {a b : ReplyCost} (ok : b.covers a) (r : Nat) :
    (a.eval r).Fits (b.eval r).budget := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨fixed, rate⟩, memory⟩, offset⟩, stack⟩ := ok
  have space : (a.eval r).memory ≤ (b.eval r).memory := by
    simp only [eval]
    omega
  exact ⟨stack, space, Nat.add_le_add (Nat.add_le_add fixed (Nat.mul_le_mul_right _ rate))
    (Memory.monotone space)⟩

end Evm.Gas.ReplyCost

namespace Resources

abbrev Bounds.Prices (b : Bounds) := Arguments ReplyCost b.arity

end Resources

namespace Compile
open Resources

variable {c : Contract}

/-- A single declaration can combine several measured arguments and
an independent bound on replies. Unmeasured arguments stay arbitrary. -/
def PricedSizes (c : Contract) (p : Compiled) (calls : Calls) (sig : Sig)
    (sizes : Resources.Bounds) (price : sizes.Prices) (v : Stack.Measure)
    (parameter : Parameter) : Prop :=
  ∃ l, Resources.Layout.derive sig sizes parameter = .ok l ∧
    ∀ data, let cell := l.walk.locate data
            (cell.route sig).Selects data →
            WordBound c p calls v (· = data)
              (Arguments.apply sizes.arity price (cell.point sizes.arity data))

private def analyzeSizes (p : Compiled) (calls : Calls) (sig : Sig)
    (v : Stack.Measure) (fuel : Nat) : Cell → Option ReplyCost :=
  let analyze := v.analyze (Stack.image p.runtime) calls.replies fuel
  fun cell => analyze {input := (cell.route sig).input}

def checkSizes (c : Contract) (p : Compiled) (calls : Calls) (sig : Sig)
    (sizes : Resources.Bounds) (price : sizes.Prices) (v : Stack.Measure)
    (parameter : Parameter) (fuel regions points : Nat) :
    Except String (PLift (PricedSizes c p calls sig sizes price v parameter)) := do
  match resolved : Resources.Layout.derive sig sizes parameter with
  | .error msg => throw msg
  | .ok l =>
    let label := Inspector.routeName (.method sig)
    let parts ← l.walk.cover regions
    checkPoints label parts.cells sizes.arity points
    let table ← Samples.collect (analyzeSizes p calls sig v fuel) label sizes.arity parts.cells
    let reject (item : Cell × ReplyCost) :=
      (failure (item.1.box sizes.arity)
        (fun ns => (Arguments.apply sizes.arity price ns).covers item.2)).map (item.2, ·)
    match h : table.items.findSome? reject with
    | some (a, ns) =>
      throw s!"At size {display ns}, the equation for {label} must cover {repr a}."
    | none =>
      return ⟨by
        refine ⟨l, resolved, ?_⟩
        intro data cell selected
        have mem : cell ∈ parts.cells := parts.full data
        rw [← table.complete] at mem
        obtain ⟨⟨key, a⟩, used, eq⟩ := List.mem_map.mp mem
        change key = cell at eq
        subst key
        have ok : failure (cell.box sizes.arity)
            (fun ns => (Arguments.apply sizes.arity price ns).covers a) = none := by
          simpa [reject] using List.findSome?_eq_none_iff.mp h _ used
        exact wordBound (route := cell.route sig) (fuel := fuel) (a := a)
          (fun _ eq => eq.symm ▸ selected) (table.found _ used)
          (ReplyCost.fits (passed ok (Cell.contains _ selected)))⟩

/-- Suggest a formula from bytecode analysis. Checking it again at the
declaration site is independent of how the coefficients were chosen. -/
def Compilation.sizeEquation {share : Bool} (image : Compilation c share) (sig : Sig)
    (sizes : Resources.Bounds) (name domain : String) (measure : Stack.Measure := .replies)
    (parameter : Parameter := .auto) (calls : Calls := .prague) (fuel : Nat := 8192)
    (regions : Nat := 4096) : Except String String := do
  unless Route.method sig ∈ routes c do throw "No installed method matches the signature."
  let arg := match parameter with
    | .auto => ""
    | .argument i => s!" (parameter := .argument {i})"
    | .explicit (m : Resources.Measure) =>
      let u := if m.units == Units.words then ".words" else ".count"
      let ps := m.pointers.map fun ((i, x) : U256 × U256) => s!"({i.toNat}, {x.toNat})"
      " (parameter := .explicit { offset := " ++ toString m.offset.toNat ++
        s!", units := {u}, pointers := [" ++ String.intercalate ", " ps ++ "] })"
  let input := if arg.isEmpty then domain else s!"(.sizes {domain}{arg})"
  if measure == .replies then
    if let .ok build := image.certifyMethod sig sizes (parameter := parameter)
        (calls := calls) (fuel := fuel) (regions := regions) then
      let affordable := build.cells.all fun cell =>
        let top := (cell.box sizes.arity).map Span.hi
        (build.curve.estimate build.layout.units top).gas.eval 0 ≤ Evm.Fork.prague.fees.maxBlockGas
      if build.curve.total || affordable then
        return s!".method {name} {input} (.limits {build.formula})"
  let l ← Resources.Layout.derive sig sizes parameter
  let parts ← l.walk.cover regions
  let table ← Samples.collect (analyzeSizes image.program calls sig measure fuel)
    (Inspector.routeName (.method sig)) sizes.arity parts.cells
  let items := table.items.map fun (cell, a) =>
    (l.units.zipWith (fun u s => u.index s.lo) (cell.box sizes.arity), a)
  let fit := Line.fit sizes.arity items
  let fixed := fit ReplyCost.fixed
  let memory := fit ReplyCost.memory
  let ceiling := items.foldl (fun acc x => acc.join x.2) ({} : ReplyCost)
  let (start, names) := arguments sig sizes l.units [fixed, memory]
  let rate := if ceiling.rate == 0 then "" else s!", rate := {ceiling.rate}"
  let offset := if ceiling.offset == 0 then "" else s!", offset := {ceiling.offset}"
  let mode := if measure == .replies then "replies" else "memory"
  return s!".method {name} {input} (.{mode} {start}\n  " ++ "{ fixed := " ++ fixed.render names ++
    rate ++ ", memory := " ++ memory.render names ++ offset ++ s!", stack := {ceiling.stack} " ++
    "})"

end Compile
end Omegyu
