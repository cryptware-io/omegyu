import Lean.Elab.Tactic
import Omegyu.Data.LittleEndian

/-!
# Byte literals for kernel evaluation

Use `run_cmd` to elaborate the output of a build or ABI encoder as an
ordinary Lean definition. The resulting theorem concerns those bytes.
Compilation is performed at elaboration time, outside the proof.
-/

namespace Omegyu.Check

open Lean Elab Command

/-- Quote two numbers. Reducing the nested pushes of an array literal
can exhaust the browser stack just to read its length. `LittleEndian.bytes_pack`
proves that the resulting term denotes the supplied bytes. -/
def byteLiteral {m : Type → Type} [Monad m] [MonadQuotation m] (bytes : ByteArray) :
    m (TSyntax `term) := do
  let size := Syntax.mkNatLit bytes.size
  let data := Syntax.mkNatLit (LittleEndian.pack bytes.data.toList)
  `(LittleEndian.bytes $size $data)

def literal (name : Name) (bytes : ByteArray) : CommandElabM Unit := do
  let value ← byteLiteral bytes
  elabCommand (← `(def $(mkIdent name) : ByteArray := $value))

open Meta Tactic in
/-- Prove a symbolic equality by kernel conversion. This works with
free parameters and produces an ordinary reflexivity proof. -/
elab "kernel_rfl" : tactic => withMainContext do
  let some (_, lhs, rhs) := (← instantiateMVars (← getMainTarget)).eq?
    | throwError "expected equality"
  let lctx ← instantiateLCtxMVars (← getLCtx)
  match Kernel.isDefEq (← getEnv) lctx lhs rhs with
  | .ok true => closeMainGoal `kernel_rfl (← mkEqRefl rhs)
  | .ok false => throwError "terms differ"
  | .error e => throwError "kernel reduction failed {e.toMessageData (← getOptions)}"

end Omegyu.Check
