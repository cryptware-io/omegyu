import Omegyu.Compile.Resources.Capacity.Flow

/-!
# Checking capacity on every path

A branch adds its exits to the same table as its sibling. At a local
join, save any outer binding, collect all jumps, then check the body
once with the combined arguments and cursor. Procedures get their own
scope. A loop invariant can forget the cursor and the loop variables.
-/

namespace Omegyu.Compile.Capacity

open Evm.Gas

/-- A successful analysis can have no returning paths. -/
abbrev Procedure := Arrival → Option (Option Arrival)

structure Control where
  procs : Ir.Proc → Procedure := fun _ _ => some none

def bind (v : Registers) : List Ir.Var → List Stack.Value → Registers
  | [], _ => v
  | i :: is, xs => bind (put v i (Stack.get xs 0)) is (xs.drop 1)

def empty : Registers := { fallback := .const 0 }
def unknown : Registers := { fallback := .any }

def forward (a : Option Arrival) (k : Arrival → Flow → Option Flow) (f : Flow) : Option Flow :=
  match a with
  | none => some f
  | some p => k p f

def walk (input : Stack.Input) (s : Control) (v : Registers) (heap : Ceiling) :
    Ir.Code → Flow → Option Flow
  | .let_ i e tail, f => walk input s (put v i (value input v e)) heap tail f
  | .alloc i size tail, f =>
    walk input s (put v i (address heap)) (reserve heap (value input v size)) tail f
  | .sload i _ _ tail, f | .mload i _ tail, f | .keccak i _ _ tail, f | .returndatasize i tail, f
  | .call i _ _ _ _ _ _ _ tail, f | .create i _ _ _ _ tail, f | .balance i _ tail, f
  | .extcodesize i _ tail, f => walk input s (put v i .any) heap tail f
  | .sstore _ _ _ tail, f | .mstore _ _ tail, f | .mstore8 _ _ tail, f | .mcopy _ _ _ tail, f
  | .calldatacopy _ _ _ tail, f | .codecopy _ _ _ tail, f | .returndatacopy _ _ _ tail, f
  | .log _ _ _ tail, f => walk input s v heap tail f
  | .limit b p n, f => if fits b (value input v p) (value input v n) then some f else none
  | .branch cond yes no, f =>
    let test := value input v cond
    (if test.upper = 0 then some f else walk input s v heap yes f).bind fun paths =>
      if 0 < test.lower then some paths else walk input s v heap no paths
  | .join j params body scope, f => do
    let paths ← walk input s v heap scope (f.set j none)
    forward paths.jumps[j]? (fun a => walk input s (bind v params a.args) a.heap body)
      (paths.set j f.jumps[j]?)
  | .jump j args, f => some (f.jump j ⟨args.map (value input v), heap⟩)
  | .loop _ _ _ _ body after, f => do
    let paths ← walk input s unknown none body f
    walk input s unknown none after paths
  | .continue_ _, f => some f
  | .proc p params body scope, f =>
    let routine : Procedure := fun a =>
      Flow.returns <$> walk input s (bind empty params a.args) a.heap body {}
    walk input { procs := fun i => if i = p then routine else s.procs i } v heap scope f
  | .invoke p args results tail, f => do
    let yielded ← s.procs p ⟨args.map (value input v), heap⟩
    forward yielded (fun a => walk input s (bind v results a.args) a.heap tail) f
  | .yield args, f =>
    let a : Arrival := ⟨args.map (value input v), heap⟩
    some { f with returns := a.add f.returns }
  | .bubble, f | .stop, f | .ret .., f | .revert .., f | .panic .., f | .deploy, f => some f

def check (input : Stack.Input) (s : Control) (v : Registers) (heap : Ceiling) (code : Ir.Code) : Bool :=
  (walk input s v heap code {}).isSome

def Callable (a : Procedure) (p : Ir.Routine) : Prop :=
  ∀ ⦃x : Arrival⦄ ⦃ys out back⦄ ⦃m : Ir.Machine⦄, x.Holds ys m.heap → a x = some out → Accepts out back →
    Safe (p ys back m)

def Valid (a : Control) (s : Ir.Scope) : Prop := ∀ p, Callable (a.procs p) (s.procs p)

theorem Describes.bind {v : Registers} {ρ : Ir.Vars} (h : Describes v ρ)
    (params : List Ir.Var) {xs ys} (args : Arguments xs ys) :
    Describes (Capacity.bind v params xs) (ρ.bind params ys) := by
  induction params generalizing v ρ xs ys with
  | nil => exact h
  | cons i is ih =>
    rw [Capacity.bind, Ir.Vars.bind]
    have first : (Stack.get xs 0).Holds 0 (ys.headD 0) := by
      have := args 0
      cases ys <;> exact this
    rw [show ys.tail = ys.drop 1 by cases ys <;> rfl]
    refine ih (h.put i first) (xs := xs.drop 1) ?_
    intro k
    simpa only [Stack.get, Evm.Prague.word, List.getElem?_drop] using args (1 + k)

theorem turns_safe (turn : U256 → List U256 → Ir.Target → Ir.Machine → Ir.Outcome)
    (after : Ir.Target)
    (body : ∀ i values k m, (∀ ys m', Safe (k ys m')) → Safe (turn i values k m))
    (last : ∀ ys m, Safe (after ys m)) (n i : Nat) (ys : List U256) (m : Ir.Machine) :
    Safe (Ir.turns turn after n i ys m) := by
  induction n generalizing i ys m with
  | zero => exact last _ _
  | succ n ih => exact body _ _ _ _ (ih _)

end Omegyu.Compile.Capacity
