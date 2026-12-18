import Omegyu.Compile.Resources.Measured
import Omegyu.Compile.Resources.Symbolic
import Omegyu.Compile.Resources.Cases

/-!
# Freezing method equations

A fixed bound must cover every call. A word-dependent equation must
match the inspector's coefficients for every word limit. A declaration
checks each named method, independently of inference for other routes.
A size-dependent ceiling must cover every point in every input region.

The controls passed. Replacing the matched memory limit with zero broke
`Schedule.methodBound`. Discarding the observed sizes broke `Schedule.inputs`.
Changing the image equality to inequality broke `Schedule.symbolic`. Replacing
the selected deployment index with zero broke `Schedule.cases`.
-/

namespace Omegyu
open Evm.Gas

namespace Resources

/-- A size formula can bound all execution, or charge separately for
the largest reply or memory request. The domain fixes its arity. -/
inductive Formula (sizes : Bounds) where
  | limits (price : sizes.Scaling)
  | words (measure : Stack.Measure) (price : sizes.Prices)

def Formula.replies {b : Bounds} (f : b.Prices) : Formula b := .words .replies f
def Formula.memory {b : Bounds} (f : b.Prices) : Formula b := .words .workspace f

inductive Pricing (c : Contract) (sig : Sig) where
  | fixed (limits : Limits)
  | words (measure : Stack.Measure) (coefficients : ReplyCost)
  | sized (sizes : Bounds) (parameter : Parameter) (formula : Formula sizes)
  | cases (domain : Span) (sample : Nat → Except String (Scenario c sig)) (price : Nat → Budget)

structure Frozen (c : Contract) where
  sig : Sig
  pricing : Pricing c sig

/-- A literal price finishes the row. An input domain or a family of
deployments determines which price function the author supplies. -/
inductive MethodPrice (c : Contract) (sig : Sig) where
  | ready (pricing : Pricing c sig)
  | sizes (bounds : Bounds) (parameter : Parameter := .auto)
  | cases (domain : Span) (sample : Nat → Except String (Scenario c sig))

variable {c : Contract} {sig : Sig}

namespace MethodPrice

def limits (l : Limits) : MethodPrice c sig := .ready (.fixed l)
def total (n : Nat) : MethodPrice c sig := .limits (.total n)
def plusCalls (n : Nat) : MethodPrice c sig := .limits (.plusCalls n)
def replies (a : ReplyCost) : MethodPrice c sig := .ready (.words .replies a)
def memory (a : ReplyCost) : MethodPrice c sig := .ready (.words .workspace a)

instance (n : Nat) : OfNat (MethodPrice c sig) n := ⟨.sizes (.one n)⟩
instance : Coe Bounds (MethodPrice c sig) := ⟨fun b => .sizes b⟩
instance : Coe Limits (MethodPrice c sig) := ⟨limits⟩

def args (fields : List Bound) : MethodPrice c sig := .sizes (.args fields)
def between (lo hi : Nat) : MethodPrice c sig := .sizes (.between lo hi)
def exact (n : Nat) : MethodPrice c sig := .sizes (.exact n)

abbrev Result : MethodPrice c sig → Type
  | .ready _ => Frozen c
  | .sizes b _ => Formula b → Frozen c
  | .cases .. => (Nat → Budget) → Frozen c

end MethodPrice

def Frozen.method (sig : Sig) (price : MethodPrice c sig) : price.Result :=
  match price with
  | .ready p => ⟨sig, p⟩
  | .sizes b arg => fun f => ⟨sig, .sized b arg f⟩
  | .cases domain sample => fun f => ⟨sig, .cases domain sample f⟩

def Frozen.route (x : Frozen c) : Route := .method x.sig

end Resources

namespace Compile
open Resources

variable {c : Contract} {calls : Calls} {fuel : Nat} {share : Bool} {rules : List (Frozen c)}

/-- Use the reply column of the existing certificate whenever possible. -/
private def ResourceEntry.curve {p : Compiled} (e : ResourceEntry c p calls fuel)
    (v : Stack.Measure) : Option ReplyCost :=
  match v with
  | .replies => e.byReply
  | .workspace => v.analyze (Stack.image p.runtime) calls.replies fuel {input := e.route.input}

private theorem ResourceEntry.curve_eq {p : Compiled} (e : ResourceEntry c p calls fuel)
    (v : Stack.Measure) :
    v.analyze (Stack.image p.runtime) calls.replies fuel {input := e.route.input} = e.curve v := by
  cases v with
  | replies => exact e.scaled
  | workspace => rfl

private def render (a : ReplyCost) : String :=
  let extra (name : String) (n : Nat) := if n == 0 then "" else s!", {name} := {n}"
  "{ fixed := " ++ toString a.fixed ++ extra "rate" a.rate ++ extra "memory" a.memory ++
    extra "offset" a.offset ++ s!", stack := {a.stack} " ++ "}"

def Build.equation (image : Build c calls fuel share) (sig : Sig) (name : String) :
    Except String String := do
  let some e := image.entries.find? (·.route == .method sig)
    | throw "No installed method matches the signature."
  let .some estimate := e.estimate
    | throw "No uniform estimate. Use #gas_equation with a size range or check a concrete execution."
  let b := callBudget estimate
  if b.gas.eval 0 ≤ Evm.Fork.prague.fees.maxBlockGas then
    let gas := match b.gas with
      | .total n => s!".total {n}"
      | .plusCalls n => s!".plusCalls {n}"
    return s!".method {name} ({gas})"
  if let some a := e.byReply then
    if (a.eval 0).localGas ≤ Evm.Fork.prague.fees.maxBlockGas then
      return s!".method {name} (.replies {render a})"
  let some a := e.curve .workspace | throw "No memory equation for this method."
  return s!".method {name} (.memory {render a})"

def Build.Honors (image : Build c calls fuel share) (x : Frozen c) : Prop :=
  x.route ∈ routes c ∧ match x.pricing with
  | .sized sizes arg (.limits price) =>
    ∃ build : Symbolic c x.sig sizes price arg calls fuel share, build.program = image.program
  | .sized sizes arg (.words v price) => PricedSizes c image.program calls x.sig sizes price v arg
  | .cases domain sample price => image.CaseStudy domain sample price
  | .fixed l => ∃ b, l.Matches b ∧ Compile.Bounded c image.program ⟨x.route, b⟩ calls.oracle
  | .words v a => v.analyze (Stack.image image.program.runtime) calls.replies fuel
      {input := x.route.input} = some a

private def Build.checkEquation (image : Build c calls fuel share) (regions points : Nat)
    (x : Frozen c) :
    Except String (PLift (image.Honors x)) := do
  let label := Inspector.routeName x.route
  match hit : image.entries.find? (fun e => e.route == x.route) with
  | none => throw s!"No entry point matches {label}."
  | some e =>
    have selected := List.find?_some hit
    have same : e.route = x.route := eq_of_beq selected
    have listed : x.route ∈ routes c := by
      rw [← same, ← image.inventory]
      exact List.mem_map_of_mem (List.mem_of_find?_eq_some hit)
    match pricing : x.pricing with
    | .cases domain sample price =>
      let proof ← image.checkStudy domain sample price points
      return ⟨listed, by rw [pricing]; exact proof.down⟩
    | .sized sizes arg (.limits price) =>
      let result ← image.toCompilation.certifyMethod x.sig sizes price arg calls fuel regions points
      return ⟨listed, by
        rw [pricing]
        exact ⟨result, Except.ok.inj (result.compiled.symm.trans image.compiled)⟩⟩
    | .sized sizes arg (.words v price) =>
      let proof ← checkSizes c image.program calls x.sig sizes price v arg fuel regions points
      return ⟨by
        refine ⟨listed, ?_⟩
        rw [pricing]
        exact proof.down⟩
    | .fixed l =>
      let price := fun a => l.fill (callBudget a)
      let a ← ((inspector c image.program calls.replies).accept fuel e.route price
        e.estimate e.inspected).mapError Inspector.Issue.message
      return ⟨by
        refine ⟨listed, ?_⟩
        rw [pricing, ← same]
        exact ⟨price a.val, l.matches_fill _, (inspector c image.program calls.replies).bounded
          a.property.1 a.property.2⟩⟩
    | .words v declared =>
      match found : e.curve v with
      | none => throw s!"Could not derive the equation for {label}."
      | some actual =>
        if agree : actual = declared then
          return ⟨by
            refine ⟨listed, ?_⟩
            rw [pricing, ← same, ← agree]
            exact (e.curve_eq v).trans found⟩
        else throw s!"The equation for {label} changed. Lean inferred {render actual}."

private def Build.checkEquations (image : Build c calls fuel share) (regions points : Nat) :
    (xs : List (Frozen c)) → Except String (PLift (∀ x ∈ xs, image.Honors x))
  | [] => .ok ⟨by simp⟩
  | x :: xs => do
    let head ← image.checkEquation regions points x
    let tail ← image.checkEquations regions points xs
    return ⟨List.forall_mem_cons.mpr ⟨head.down, tail.down⟩⟩

structure Schedule (c : Contract) (rules : List (Frozen c)) (calls : Calls) (fuel : Nat)
    (share : Bool) extends Build c calls fuel share where
  unique : (rules.map Frozen.route).Nodup
  honored : ∀ row ∈ rules, toBuild.Honors row

theorem Schedule.methodBound (q : Schedule c rules calls fuel share)
    {sig : Sig} {l : Resources.Limits} (member : Frozen.method (c := c) sig (.limits l) ∈ rules) :
    ∃ b, l.Matches b ∧ Bounded c q.program (.method sig b) calls.oracle :=
  (q.honored _ member).2

/-- The frozen equation holds for every word limit covering the observed
requests, every installed immutable value and every metered execution.
The caller adds the actual child bill once. -/
theorem Schedule.words (q : Schedule c rules calls fuel share) {sig : Sig}
    {v : Stack.Measure} {a : ReplyCost} (member : Frozen.mk sig (.words v a) ∈ rules) :
    WordBound c q.program calls v (Route.method sig).Selects a :=
  wordBound (route := .method sig) (fuel := fuel) (a := a) (fun _ h => h)
    (q.honored _ member).2 (fun r => (a.eval r).fits_budget)

/-- Recover the input certificate for the exact image in this schedule. -/
theorem Schedule.symbolic (q : Schedule c rules calls fuel share)
    {sig : Sig} {sizes : Resources.Bounds} {price : sizes.Scaling} {parameter : Parameter}
    (member : Frozen.method (c := c) sig (.sizes sizes parameter) (.limits price) ∈ rules) :
    ∃ build : Symbolic c sig sizes price parameter calls fuel share, build.program = q.program :=
  (q.honored _ member).2

theorem Schedule.cases (q : Schedule c rules calls fuel share)
    {sig : Sig} {domain : Span} {sample : Nat → Except String (Scenario c sig)}
    {price : Nat → Budget} (member : Frozen.method (c := c) sig (.cases domain sample) price ∈ rules)
    {n : Nat} (h : domain.Contains n) : q.toBuild.CheckedCase sample price n :=
  (show q.toBuild.CaseStudy domain sample price from (q.honored _ member).2).2 n h

/-- For any typed arguments, use their encoded sizes in the frozen price.
The values of unmeasured fields and the initial world stay arbitrary. -/
theorem Schedule.inputs (q : Schedule c rules calls fuel share)
    {sig : Sig} {sizes : Resources.Bounds} {price : sizes.Prices} {v : Stack.Measure}
    {parameter : Parameter} {l : Resources.Layout} {xs : List (Nat × Nat)}
    (member : Frozen.method (c := c) sig (.sizes sizes parameter) (.words v price) ∈ rules)
    (args : Values sig.params)
    (resolved : Resources.Layout.derive sig sizes parameter = .ok l)
    (encoded : l.walk.Encodes (Values.encode sig.params args) xs)
    (fits : (Request.method sig (Values.encode sig.params args)).data.size < 2^256) :
    WordBound c q.program calls v (· = (Request.method sig (Values.encode sig.params args)).data)
      (Arguments.apply sizes.arity price (Cell.totals sizes.arity xs)) := by
  have prices : PricedSizes c q.program calls sig sizes price v parameter := (q.honored _ member).2
  obtain ⟨layout, chosen, all⟩ := prices
  cases Except.ok.inj (chosen.symm.trans resolved)
  obtain ⟨sel, point⟩ := encoded.select sizes.arity fits
  rw [← point]
  exact all _ sel

end Compile

def Contract.certifyEquations (c : Contract) (rules : List (Resources.Frozen c))
    (calls : Compile.Calls := .prague) (fuel : Nat := 8192) (share : Bool := true)
    (regions : Nat := 4096) (points : Nat := 16777216) :
    Except String (Compile.Schedule c rules calls fuel share) := do
  let some index := Resources.Index.create Resources.Frozen.route rules
    | throw "Duplicate equation for the same method."
  let image ← c.build calls fuel share
  return ⟨image, index.unique, (← image.checkEquations regions points rules).down⟩

/-- Keep the image selected by a computed linker with its equations. -/
def Contract.certifyLinked (source : Except String Contract)
    (rules : {c : Contract} → List (Resources.Frozen c))
    (calls : Compile.Calls := .prague) (fuel : Nat := 8192) (share : Bool := true) :
    Except String (Σ c, Compile.Schedule c rules calls fuel share) :=
  source.bind fun c => (c.certifyEquations rules calls fuel share).map (Sigma.mk c)

end Omegyu
