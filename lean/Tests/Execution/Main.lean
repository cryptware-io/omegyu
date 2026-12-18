import Tests.Execution.Smoke
import Tests.Execution.History

/-! Separate runner for the pinned, opt-in execution-specs corpus. -/

open Tests.Execution

private def select (args : List String) : IO (Array Case) := do
  let mut result ← cases
  let formats := formats.map (toString ·.1)
  for word in args do
    if formats.contains word then result := result.filter (toString ·.format == word)
    else result := result.filter (·.id.contains word)
  if result.isEmpty then throw (IO.userError "no matching Prague cases")
  return result

private structure Results where
  counts : Counts := {}
  failed : Nat := 0
  processed : Nat := 0

private def batch (selected : Array Case) : IO Results := do
  let cache : Allocations ← IO.mkRef {}
  let results ← IO.mkRef ({} : Results)
  visit selected fun c value => do
    try
      let result ← checkCase cache c value
      results.modify fun r => { r with counts := r.counts + result, processed := r.processed + 1 }
    catch e =>
      IO.eprintln s!"FAIL {c.id}\n  {e}"
      results.modify fun r => { r with failed := r.failed + 1, processed := r.processed + 1 }
  results.get

/-- Keep all cases in a document on one worker. Check that the partition
consumes each selected fixture ID exactly once. -/
private def batches (selected : Array Case) (jobs : Nat) : IO (Array (Array Case)) := do
  let mut groups := Array.replicate jobs #[]
  let mut index := 0
  let mut path := ""
  for c in selected do
    if c.path != path then
      path := c.path
      index := (index + 1) % jobs
    groups := groups.modify index (·.push c)
  let mut pending := selected.foldl (fun ids c => ids.insert c.id) ({} : Std.HashSet String)
  for group in groups do
    for c in group do
      unless pending.contains c.id do throw (IO.userError s!"duplicate execution {c.id}")
      pending := pending.erase c.id
  unless pending.isEmpty do throw (IO.userError "missing execution IDs")
  return groups.filter (!·.isEmpty)

private def run (args : List String) : IO Unit := do
  let (jobs, filters) ← match args with
    | "-j" :: count :: rest => do
      let some n := count.toNat? | throw (IO.userError "expected worker count")
      unless n > 0 && n ≤ 32 do throw (IO.userError "expected 1 to 32 workers")
      pure (n, rest)
    | _ => pure (1, args)
  let selected ← select filters
  let groups ← batches selected jobs
  let tasks ← groups.mapM fun group => IO.asTask (batch group)
  let mut n : Counts := {}
  let mut failed := 0
  let mut total := 0
  for task in tasks do
    let r ← IO.ofExcept (← IO.wait task)
    n := n + r.counts
    failed := failed + r.failed
    total := total + r.processed
  unless total == selected.size do throw (IO.userError "fixture count mismatch")
  IO.println s!"{total} cases, {n.executed} executed transactions, {n.admitted} standalone admissions, {n.blocks} blocks, {n.rejected} rejections, {failed} failures"
  if failed != 0 then throw (IO.userError "fixture mismatch")

def main (args : List String) : IO Unit := do
  match args with
  | ["smoke"] => smoke
  | ["history"] => History.run
  | ["rlp"] => RlpTests.run
  | ["index"] => inventory
  | "run" :: filters => run filters
  | "list" :: filters =>
    for c in ← select filters do IO.println s!"{c.format} {c.id}"
  | _ => throw (IO.userError "usage: fixtures smoke | history | rlp | index | list [filters...] | run [-j workers] [filters...]")
