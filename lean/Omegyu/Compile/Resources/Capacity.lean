import Omegyu.Compile.Resources.Capacity.Sound
import Omegyu.Compile.Resources.Input

/-!
# Certifying allocation bounds for a deployed image

An invocation can reach a limit only through the very lowering and
emission used to build it. First try a proof independent of the heap
base. Otherwise compute the emitter's actual starting cursor. The
public diagnostic allows either sharing mode, so check both when
necessary. An emission error cannot witness a reached request.
-/

namespace Omegyu.Compile.Capacity

open Evm.Gas Resources

variable {backend : Target} {c : Contract} {p : Compiled backend}

/-- This obligation is independent of how it is established. -/
def Adequate (c : Contract) (p : Compiled backend) (route : Route) : Prop :=
  ∀ {block} {msg : Evm.Message} {world d},
    (route.input.allowStatic = false → msg.static = false) → route.Selects msg.data →
    CallLimit c p block msg world d → ¬d.Exceeds

def Constructor (c : Contract) (p : Compiled backend) : Prop :=
  ∀ {block} {msg : Evm.Message} {world d}, msg.static = false → msg.data = .empty →
    DeployLimit c p block msg world d → ¬d.Exceeds

def Inventory (c : Contract) (p : Compiled backend) (rules : List Rule) : Prop :=
  ∀ r ∈ rules, Adequate c p r.route

def atEntry (backend : Target) (raw : Ir.Code) (scratch size : Nat)
    (inputs : List Stack.Input) (share : Bool) : Bool :=
  match Emit.emittedChecked (optimised backend share raw) scratch size with
  | .error _ => true
  | .ok (_, cert) => inputs.all fun input => check input {} empty (some cert.heapBase) raw

/-- Lower once for the whole inventory. -/
def verify (backend : Target) (c : Contract) (source : LowerM Ir.Code)
    (size : Nat) (inputs : List Stack.Input) : Bool :=
  match source.run { slots := slots c } with
  | .error _ => false
  | .ok (raw, g) =>
    (inputs.all fun input => check input {} empty none raw) ||
      [false, true].all (atEntry backend raw g.scratch size inputs)

theorem verify_sound {source : LowerM Ir.Code} {size : Nat} {inputs : List Stack.Input}
    {input : Stack.Input} {block : Evm.Block} {msg : Evm.Message} {w : Evm.World}
    {share : Bool} {depth : Nat} {bytes : ByteArray} {d : Ir.Demand}
    (ok : verify backend c source size inputs) (member : input ∈ inputs)
    (facts : input.Holds msg) (hit : Reached backend c source share size bytes block msg w d depth) :
    ¬d.Exceeds := by
  obtain ⟨raw, g, emitted, cert, m, lowered, emit, _, _, ran⟩ := hit
  rw [verify, lowered] at ok
  rcases Bool.or_eq_true_iff.mp ok with free | bounded
  · exact safe rfl facts (h := none) (fun _ eq => by contradiction)
      (List.all_eq_true.mp free input member) d ran
  · have chosen := List.all_eq_true.mp bounded share (by cases share <;> simp)
    rw [atEntry, emit] at chosen
    exact safe rfl facts (h := some cert.heapBase) (fun _ eq => by cases eq; exact Nat.le_refl _)
      (List.all_eq_true.mp chosen input member) d ran

def routes (backend : Target) (c : Contract) (rs : List Route) : Bool :=
  verify backend c (runtime c) 0 (rs.map Route.input)

theorem adequate {rs : List Route} {route : Route}
    (ok : routes backend c rs) (mem : route ∈ rs) : Adequate c p route := by
  intro block msg world d write selected hit
  obtain ⟨_, _, _, reached⟩ := hit
  exact verify_sound ok (List.mem_map_of_mem mem) (Route.holds_for (allowStatic := route.input.allowStatic) write selected) reached

theorem inventory {rules : List Rule}
    (ok : routes backend c (rules.map Rule.route)) : Inventory c p rules :=
  fun _ mem => adequate ok (List.mem_map_of_mem mem)

def constructor (backend : Target) (c : Contract) (size : Nat) : Bool :=
  verify backend c (creation c size) size [Route.receive.input]

theorem constructor_sound (ok : constructor backend c p.runtime.size) : Constructor c p := by
  intro block msg world d write data hit
  obtain ⟨_, _, _, _, reached⟩ := hit
  exact verify_sound ok List.mem_cons_self
    (Route.input_holds (r := .receive) write (by rw [data]; rfl)) reached

end Omegyu.Compile.Capacity
