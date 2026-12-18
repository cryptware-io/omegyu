import Omegyu.Evm.Resource.Stack.Relation
import Omegyu.Evm.Resource.Stack.Input

/-!
# The part of an instruction effect needed to follow the stack

The model can discard a result's value without losing track of stack
height. A reply can affect a later copy even when no output was requested.
-/

namespace Omegyu.Evm.Gas.Stack

def copyable : Value → Value → Bool
  | .const 0, .reply _ | .const 0, .const 0 => true
  | _, _ => false

theorem copyable_valid {n : Nat} {v w : Value} {i k : U256}
    (x : v.Holds n i) (y : w.Holds n k) (ok : copyable v w = true) :
    i.toNat + k.toNat ≤ n := by
  unfold copyable at ok
  split at ok <;> try contradiction
  · change i = 0 at x
    simpa [x] using (show k.toNat ≤ n from y.1)
  · change i = 0 at x
    change k = 0 at y
    simp [x, y]

inductive Change where
  | done (ending : Ending)
  | skip
  | push (v : Value)
  | invoke
  deriving Repr, Inhabited

/-- Unknown results are safe for opaque computation. Unproved preconditions,
including the copy from the return buffer, must stop the analysis. -/
def change (input : Input) (limit : Nat) (vs : Values) (op : Op) : Option Change :=
  let a := get vs 0
  let b := get vs 1
  let lit (f : U256 → U256 → U256) := some (Change.push (a.binary f b))
  match op with
  | .push _ v => some (.push (.const v))
  | .calldataload => some (.push (input.read a))
  | .calldatasize => some (.push input.size)
  | .returndatasize => some (.push (.reply limit))
  | .shr => some (.push (a.shr b))
  | .lt => some (.push (a.lt b))
  | .gt => some (.push (b.lt a))
  | .iszero => some (.push a.iszero)
  | .not => some (.push (a.unary (~~~ ·)))
  | .eq => some (.push (a.equal b))
  | .and => some (.push (a.mask b))
  | .or => some (.push (a.bitor b))
  | .xor => some (.push (a.bitxor b))
  | .shl => some (.push (a.shl b))
  | .add => some (.push (a.add b))
  | .sub => some (.push (a.sub b))
  | .mul => some (.push (a.mul b))
  | .div => lit fun x y => if y = 0 then 0 else x / y
  | .mod => lit fun x y => if y = 0 then 0 else x % y
  | .stop | .«return» => some (.done .returned)
  | .revert => some (.done .reverted)
  | .call => if input.allowStatic ∧ (get vs 2).upper ≠ 0 then none else some .invoke
  | .staticcall | .delegatecall | .callcode => some .invoke
  | .returndatacopy => if copyable b (get vs 2) then some .skip else none
  | .sstore | .tstore | .log _ => if input.allowStatic then none else some .skip
  | .jumpdest | .mstore | .mstore8 | .mcopy
  | .calldatacopy | .codecopy | .extcodecopy => some .skip
  | .invalid | .selfdestruct | .create | .create2
  | .jump | .jumpi | .pop | .swap _ | .dup _ | .pc => none
  | _ => some (.push .any)

theorem invoked {input : Input} {limit : Nat} {vs : Values} {op : Op}
    (eff : change input limit vs op = some .invoke) : Prague.Upper.consumes op := by
  cases op <;> unfold change at eff <;> dsimp only at eff
  all_goals try split at eff
  all_goals cases eff <;> rfl

def terminal : Op → Option Ending
  | .stop | .«return» => some .returned
  | .revert => some .reverted
  | _ => none

theorem finished {input : Input} {limit : Nat} {vs : Values} {op : Op} {e : Ending}
    (eff : change input limit vs op = some (.done e)) : terminal op = some e := by
  cases op <;> unfold change at eff <;> dsimp only at eff
  all_goals try split at eff
  all_goals cases eff <;> rfl

inductive Models (n : Nat) : Change → Effect → Prop where
  | returned (data) : Models n (.done .returned) (.halt (.returned data))
  | reverted (data) : Models n (.done .reverted) (.halt (.reverted data))
  | push {s : Scene} {v : Value} {x : U256} (same : s.returndata.size = n)
      (ok : v.Holds n x) : Models n (.push v) (.next [x] s)
  | skip {s : Scene} (same : s.returndata.size = n) : Models n .skip (.next [] s)
  | refused {s : Scene} (empty : s.returndata.size = 0) : Models n .invoke (.next [0] s)
  | call {msg world resume} (reply : ∀ o w, (resume o w : U256 × Scene).2.returndata.size = o.outputSize) :
      Models n .invoke (.invoke msg world resume)

theorem Models.message {n : Nat} (msg : Message) (w : World) (s : Scene) (off size : Nat) :
    Models n .invoke (.call msg w s off size) :=
  .call (by intro o u; cases o <;> rfl)

end Omegyu.Evm.Gas.Stack
