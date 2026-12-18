import Omegyu.Compile.Resources.Family
import Omegyu.Compile.Resources.Wire
import Omegyu.Compile.Resources.Children
import Omegyu.Compile.Resources.Build

/-!
# Resource bounds for a domain of ABI inputs

Both a single maximum and a list of argument bounds produce the same
certificate. At call time, follow just the path through the supplied
calldata. Coverage relates this path to a checked bytecode inspection.
-/

namespace Omegyu

open Evm.Gas

namespace Compile

open Resources

variable {c : Contract} {calls : Calls} {sig : Sig}
  {maximum : Resources.Bounds} {scale : maximum.Scaling} {parameter : Parameter}
  {fuel : Nat} {share : Bool}

/-- The compiler equation, ABI layout and full coverage travel with the
formula. This conditional guarantee applies to the selected method only. -/
structure Symbolic (c : Contract) (sig : Sig) (maximum : Resources.Bounds)
    (scale : maximum.Scaling) (parameter : Parameter) (calls : Calls) (fuel : Nat)
    (share : Bool) where
  program : Compiled
  compiled : compile c share = .ok program
  listed : Route.method sig ∈ routes c
  layout : Resources.Layout
  selected : Resources.Layout.derive sig maximum parameter = .ok layout
  cells : List Cell
  covers : ∀ data, layout.walk.locate data ∈ cells
  curve : Curve
  proof : Family c program calls sig cells maximum.arity fuel (curve.budget scale layout.units)

namespace Symbolic

variable (build : Symbolic c sig maximum scale parameter calls fuel share)

/-- Specialize to another execution provider without reanalyzing any
size. Both providers must justify the same tariff. -/
def forCalls (other : Calls) (same : calls.replies.bound = other.replies.bound := by rfl) :
    Symbolic c sig maximum scale parameter other fuel share where
  program := build.program
  compiled := build.compiled
  listed := build.listed
  layout := build.layout
  cells := build.cells
  covers := build.covers
  selected := build.selected
  curve := build.curve
  proof cell mem ns h := by
    obtain ⟨a, found, fits⟩ := build.proof cell mem ns h
    exact ⟨a, (infer_eq same _).symm.trans found, fits⟩

/-- A copyable Lean argument. Coefficients are literals so compiler
changes cannot silently move a frozen ceiling. -/
def formula : String :=
  let curve := build.curve
  let kind := if curve.total then "total" else "plusCalls"
  let (start, names) := arguments sig maximum build.layout.units [curve.work, curve.memory]
  let gas := curve.work.render names ++ " + Omegyu.Evm.Gas.Memory.price memory"
  start ++ "\n  let memory : Nat := " ++ curve.memory.render names ++
    "\n  { gas := ." ++ kind ++ " (" ++ gas ++ "), memory, stack := " ++ toString curve.stack ++ " }"

def declaration : String := s!"({build.formula})"

private def interval (s : Span) : String :=
  if s.lo == s.hi then s!"= {s.lo}"
  else if s.lo == 0 then s!"≤ {s.hi}" else s!"{s.lo}…{s.hi}"

private def dimension : Bound → String
  | .skip => "_"
  | .size s => interval s
  | .fields bs => "(" ++ String.intercalate ", " (bs.map dimension) ++ ")"
  | .each n child => s!"{interval n} × {dimension child}"

def summary : String :=
  let size := match maximum with
    | .one n => (if build.layout.units == [Units.words] then "byte length" else "count") ++ " " ++ interval n
    | .args bs => "sizes [" ++ String.intercalate ", " (bs.map dimension) ++
      s!"], {build.cells.length} regions"
  s!"{Inspector.routeName (.method sig)}, {size}, inferred execution bound\n" ++ build.declaration

def cell (data : ByteArray) : Cell := build.layout.walk.locate data

def atSizes (ns : List Nat) : Budget := build.curve.budget scale build.layout.units ns

def atSize : Arguments Budget maximum.arity := Arguments.curry _ build.atSizes

theorem honored (ns : List Nat) : (maximum.limits scale ns).Matches (build.atSizes ns) :=
  Curve.honored ..

/-- Look up a point in the certified domain. For repeated fields, the
caller supplies totals. Use quote to check the individual occurrences. -/
def limit : Arguments (Option Budget) maximum.arity :=
  Arguments.curry _ fun ns =>
    if build.cells.any (fun c => includes (c.box maximum.arity) ns) then some (build.atSizes ns)
    else none

def budget (data : ByteArray) : Budget :=
  build.atSizes ((build.cell data).point maximum.arity data)

abbrev Applies (data : ByteArray) : Prop := ((build.cell data).route sig).Selects data

def quote (data : ByteArray) : Option Budget :=
  let c := build.cell data
  letI := (c.route sig).decideSelects data
  if (c.route sig).Selects data then some (build.atSizes (c.point maximum.arity data)) else none

theorem quote_iff {data : ByteArray} {b : Budget} :
    build.quote data = some b ↔ build.Applies data ∧ build.budget data = b := by
  simp only [quote, Applies, budget]
  split <;> simp_all

/-- A successful lookup has a witness in the inspected partition. -/
theorem limit_iff {ns : List Nat} {b : Budget} (len : ns.length = maximum.arity) :
    Arguments.apply _ build.limit ns = some b ↔
      (∃ cell ∈ build.cells, Within (cell.box maximum.arity) ns) ∧ build.atSizes ns = b := by
  rw [limit, Arguments.apply_curry _ len]
  split <;> simp_all [List.any_eq_true, includes_iff]

/-- A successful wire quote agrees with the curried size lookup. -/
theorem quote_limit {data : ByteArray} {b : Budget} (ok : build.quote data = some b) :
    Arguments.apply _ build.limit ((build.cell data).point maximum.arity data) = some b := by
  obtain ⟨accepted, eq⟩ := build.quote_iff.mp ok
  apply (build.limit_iff (by simp [Cell.point, Cell.totals])).mpr
  exact ⟨⟨_, build.covers data, Cell.contains _ accepted⟩, eq⟩

/-- The quote for a canonical encoding uses exactly the observed
arguments. The wire premise identifies their positions and maxima. -/
theorem quote_inputs (args : Values sig.params) {layout : Resources.Layout} {xs : List (Nat × Nat)}
    (resolved : Resources.Layout.derive sig maximum parameter = .ok layout)
    (encoded : layout.walk.Encodes (Values.encode sig.params args) xs)
    (fits : (Request.method sig (Values.encode sig.params args)).data.size < 2^256) :
    build.quote (Request.method sig (Values.encode sig.params args)).data =
      some (build.atSizes (Cell.totals maximum.arity xs)) := by
  have same := Except.ok.inj (build.selected.symm.trans resolved)
  subst layout
  obtain ⟨accepted, read⟩ := encoded.select maximum.arity fits
  exact build.quote_iff.mpr ⟨accepted, congrArg build.atSizes read⟩

def rule (data : ByteArray) : Rule :=
  ⟨(build.cell data).route sig, build.budget data⟩

theorem inspect {data : ByteArray} (ok : build.Applies data) :
    (build.rule data).route.Selects data ∧ ∃ a,
      (inspector c build.program calls.replies).infer fuel (build.rule data).route = some a ∧
      a.Fits (build.budget data) :=
  ⟨ok, build.proof _ (build.covers data) _ (Cell.contains _ ok)⟩

/-- Check allocation safety separately when lifting the gas proof to
source semantics. Raw resource bounds do not need this premise. -/
def capacity (data : ByteArray) : Bool :=
  Capacity.routes .prague c [(build.rule data).route]

theorem adequate {data : ByteArray} (ok : build.capacity data) :
    Capacity.Adequate c build.program (build.rule data).route :=
  Capacity.adequate ok List.mem_cons_self

/-- Check all allocation paths in this size domain at once.
Dropping the first cell broke `allocations_adequate`. -/
def allocations : Bool :=
  Capacity.routes .prague c (build.cells.map fun cell => cell.route sig)

theorem allocations_adequate (ok : build.allocations) (data : ByteArray) :
    Capacity.Adequate c build.program (build.rule data).route :=
  Capacity.adequate ok (List.mem_map_of_mem (build.covers data))

variable {t : Envelope} {addr : Address} {words : List U256} {b : Evm.Block}
  {w : Evm.World} {r : Receipt t .prague}

/-- Covers every billed input in the declared range, including reverts,
regardless of state. With the stated funding the caller cannot fault. -/
theorem bounded (typed : ∃ v : c.ctorResult.denote, words = c.ctorResult.encode v)
    (code : w.CodeAt addr (build.program.runtime ++ wordBytes words))
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact calls.oracle t b w = .ok r) (accepted : build.Applies t.data) :
    (build.budget t.data).Holds 0 r.events ∧
    r.gasUsed ≤ r.ceiling (build.budget t.data) ∧
    ((build.budget t.data).gas.eval r.otherGas ≤ t.budget .prague →
      Evm.Fork.failed r.answer.result = false) := by
  have installed : Installed c build.program addr words w := ⟨⟨share, build.compiled⟩, typed, code⟩
  obtain ⟨selected, a, found, fits⟩ := build.inspect accepted
  have cov := installed.ensures sent ordinary billed selected
    ((inspector c build.program calls.replies).covers found)
  have held := cov.holds fits
  have bound := (r.budget held).1
  exact ⟨held, bound, installed.funded sent ordinary billed selected found fits⟩

/-- The same conditional schedule can discharge the funding side of
the source theorem, given the allocation and external-behavior proofs. -/
theorem call_sound {used : Slot.Footprint} {ctx : Context} {R : Sim.Models ctx.self}
    {st : State} (typed : ∃ v : c.ctorResult.denote, words = c.ctorResult.encode v)
    (code : w.CodeAt addr (build.program.runtime ++ wordBytes words))
    (sent : t.to = some addr) (ordinary : addr ∉ Evm.Fork.prague.system.precompiles)
    (billed : transact calls.oracle t b w = .ok r) (accepted : build.Applies t.data)
    (enough : (build.budget t.data).gas.eval r.otherGas ≤ t.budget .prague)
    (room : Capacity.Adequate c build.program (build.rule t.data).route)
    (source : CallPremises c used { ctx with immutables := words } R st b
      (build.program.message t addr words) r.entered)
    (children : ((inspector c build.program calls.replies).infer fuel
      (build.rule t.data).route).any Estimate.invokes →
      Replay.Children calls.oracle w 0 (t.budget .prague) (t.warm b w addr)
        (.enter b (build.program.message t addr words) r.entered)) :
    Settled c used R r (c.call { ctx with immutables := words } t.data st) := by
  have installed : Installed c build.program addr words w := ⟨⟨share, build.compiled⟩, typed, code⟩
  obtain ⟨selected, a, found, fits⟩ := build.inspect accepted
  rw [found] at children
  exact installed.metered (rule := build.rule t.data) sent ordinary billed selected found fits
    enough room source children

/-- A caller can use the child's input-dependent certified grant. -/
theorem handles {budget : Option Nat} {known : Replay.Registry} {g : Nat} {sub : Evm.Gas.Request g} {out : Answer g 0}
    {a : Address} {data : ByteArray} (target : sub.msg.codeAddress = some a)
    (inactive : a ∉ Evm.Fork.prague.system.precompiles) (localOnly : calls.oracle sub = none)
    (loaded : sub.msg.code = build.program.runtime ++ data)
    (accepted : build.Applies sub.msg.data)
    (mode : (build.rule sub.msg.data).route.input.allowStatic = false → sub.msg.static = false)
    (enough : Replay.Funded sub out (build.budget sub.msg.data).gas)
    (again : ∀ cost, (inspector c build.program calls.replies).infer fuel
      (build.rule sub.msg.data).route = some cost → cost.invokes → known sub) :
    Replay.Handles calls.oracle known sub out budget := by
  obtain ⟨selected, cost, solved, fits⟩ := build.inspect accepted
  have nonempty : sub.msg.code.size ≠ 0 := by
    rw [loaded, ByteArray.size_append]
    have := build.program.nonempty
    omega
  exact Replay.Handles.bytecode (replies := calls.replies) (steps := fuel) target inactive
    localOnly loaded nonempty (Route.holds_for mode selected) solved fits enough (again cost solved)

end Symbolic
end Compile

open Resources

/-- Supply a single maximum or one bound per ABI argument. Inferred
formulas need one check per region. The points limit applies to arbitrary
user functions, whose values can differ inside a single word interval. -/
def Compile.Compilation.certifyMethod {c : Contract} {share : Bool} (image : Compile.Compilation c share)
    (sig : Sig) (maximum : Resources.Bounds)
    (scale : maximum.Scaling := maximum.blank) (parameter : Parameter := .auto)
    (calls : Compile.Calls := .prague) (fuel : Nat := 1024)
    (regions : Nat := 4096) (points : Nat := 16777216)
    (check : Resources.Check scale := by first | exact .inferred rfl | exact .custom) :
    Except String (Compile.Symbolic c sig maximum scale parameter calls fuel share) := do
  if listed : Route.method sig ∈ routes c then
    match selected : Resources.Layout.derive sig maximum parameter with
    | .error err => throw err
    | .ok layout =>
      let partition ← layout.walk.cover regions
      let curve ← Compile.inferFamily c image.program calls sig partition.cells layout.units
        fuel scale check points
      return ⟨image.program, image.compiled, listed, layout, selected, partition.cells,
        partition.full, curve.val, curve.property⟩
  else throw "The method signature is absent from the contract."

def Contract.certifyMethod (c : Contract) (sig : Sig) (maximum : Resources.Bounds)
    (scale : maximum.Scaling := maximum.blank) (parameter : Parameter := .auto)
    (calls : Compile.Calls := .prague) (fuel : Nat := 1024) (share : Bool := true)
    (regions : Nat := 4096) (points : Nat := 16777216)
    (check : Resources.Check scale := by first | exact .inferred rfl | exact .custom) :
    Except String (Compile.Symbolic c sig maximum scale parameter calls fuel share) := do
  let image ← Compile.Compilation.create c share
  image.certifyMethod sig maximum scale parameter calls fuel regions points check

end Omegyu
