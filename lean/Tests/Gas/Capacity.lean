import Tests.Gas.Loops
import Tests.Gas.Bounds
import Omegyu.Compile.Law.Sound.Metered

/-! # Code-generated limits and ordinary source failures -/

namespace Tests.Gas.Capacity

open Omegyu Compile

private def accepts (heap : Nat) (code : Ir.Code) : Bool :=
  Capacity.check {} {} Capacity.empty (some heap) code

example : accepts 0 (.join 0 [1] (.limit .length (.var 1) (.lit 0))
    (.jump 0 [.lit 1])) = true := by decide +kernel

private def allocate (n : Nat) (tail : Ir.Code) : Except String Ir.Code :=
  (·.1) <$> (Compile.allocate (lit n) (fun _ => pure tail)).run {}

/-- The second request must use the rounded cursor left by the first. -/
private def limits : Except String Unit := do
  let top := 2^64
  let last ← allocate 1 .stop
  let two ← allocate 1 last
  unless accepts (top - 2) last && !(accepts (top - 1) last) do throw "allocation boundary"
  unless accepts (top - 34) two && !(accepts (top - 33) two) do throw "padding lost"
  unless accepts 0 (.panic 0x41) do throw "a user panic was treated as a compiler fault"
  for fault in [Ir.Code.limit .encoding (lit (top - 1)) (lit 1),
      .limit (.minimum top) (lit 0) (lit 0), .limit .length (.lit (-1)) (lit 0)] do
    if accepts 0 fault then throw "accepted an actual capacity violation"
    if accepts 0 (.branch (.env .caller) fault .stop) then throw "missed one reachable arm"
    unless accepts 0 (.branch (lit 0) fault .stop) do throw "failed to exclude a dead path"
    if accepts 0 (.loop (lit 1) 1 [] [] fault .stop) then throw "skipped loop body"

private def continuations : Except String Unit := do
  let high := 2^64 - 33
  let fault ← allocate 1 .stop
  let joined := Ir.Code.join 0 [] fault (← allocate 1 (.jump 0 []))
  let procedure := Ir.Code.proc 0 [] (← allocate 1 (.yield [])) (.invoke 0 [] [] fault)
  for code in [joined, procedure] do
    if accepts high code then throw "reset the cursor across a continuation"
    unless accepts (high - 1) code do throw "lost a precise cursor at a continuation"

/-- Both arms can reach the same join. The larger argument and the
larger cursor can come from different arms. Shadowing is lexical. -/
private def merging : Except String Unit := do
  let transfer := Ir.Code.jump 0 [lit 1]
  let next ← allocate 1 transfer
  let high := 2^64 - 33
  let fault := Ir.Code.limit .allocation (lit high) (.var 1)
  let inner := Ir.Code.join 0 [] next (.jump 0 [])
  let bigger := Ir.Code.jump 0 [lit 33]
  for paths in [Ir.Code.branch (.env .caller) bigger inner, .branch (.env .caller) inner bigger] do
    if accepts 0 (.join 0 [1] fault paths) then throw "dropped the larger argument"
    if accepts high (.join 0 [1] (← allocate 1 .stop) paths) then throw "dropped the larger cursor"
    unless accepts (high - 1) (.join 0 [1] (← allocate 1 .stop) paths) do throw "lost the cursor"
  let yielded := Ir.Code.branch (.env .caller) (.yield [lit 33]) (.yield [lit 1])
  if accepts 0 (.proc 2 [] yielded (.invoke 2 [] [1] fault)) then throw "dropped a yield"
  let step := fun (j : Nat) (tail : Ir.Code) => Ir.Code.join j [] tail
    (.branch (.env .caller) (.jump j []) (.jump j []))
  unless accepts 0 ((List.range 256).foldr step .stop) do throw "shared continuations"

private def compiled : Except String Unit := do
  let c := Loops.contract
  let image ← Compile.compile c
  unless Capacity.constructor .prague c image.runtime.size do throw "constructor inconclusive"
  let unrestricted := Resources.Route.method Loops.ILoops.total.sig
  if Capacity.routes .prague c [unrestricted] then throw "missing array length constraint"
  unless Capacity.routes .prague c [Loops.array 10, Loops.counted 100] do
    throw "failed to apply ABI word constraints"
  let p ← Examples.Wrapped.budgets.compile
  let q ← Examples.Wrapped.budgets.toResourcePlan.compile (share := false)
  unless p.report.items.length == q.report.items.length do throw "route inventory drift"

def tests : List Test :=
  [ ⟨"capacity: rounded heap and distinct sources of panic", limits⟩,
    ⟨"capacity: joins and procedure returns keep the new heap", continuations⟩,
    ⟨"capacity: lexical joins merge arguments, yields and the cursor", merging⟩,
    ⟨"capacity: constructors, certified builds and conditional arrays", compiled⟩ ]

end Tests.Gas.Capacity
