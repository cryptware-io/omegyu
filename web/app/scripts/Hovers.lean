import Lean

/-! Export Lean's hover text and source locations for published files. -/
open Lean Elab

private def target (env : Environment) (file : String) (hit : InfoWithCtx) : IO Json := do
  let name? := match hit.info with
    | .ofTermInfo ti => ti.expr.getAppFn.constName?
    | .ofFieldInfo fi => some fi.projName
    | _ => none
  let some name := name? | return .null
  let ctx := { hit.ctx with env }
  let some ranges <- ctx.runMetaM {} (findDeclarationRanges? name) | return .null
  let owner := match env.getModuleIdxFor? name with
    | some i => env.header.moduleNames[i.toNat]!.toString
    | none => file
  return toJson (owner, ranges.selectionRange.pos.line)

private def hints (map : FileMap) (env : Environment) (file : String) (tree : InfoTree) :
    IO (Array Json) := do
  let starts := tree.foldInfo (init := ({} : Std.HashSet Nat)) fun _ info found =>
    if let some r := info.range? then
      if info.stx.isIdent || info matches .ofFieldInfo _ then found.insert r.start.byteIdx
      else found
    else found
  let mut rows := #[]
  for start in starts.toArray.qsort (fun a b => a < b) do
    let some hit := tree.hoverableInfoAtM? (m := Id) {byteIdx := start} | continue
    let some range := hit.info.range? | continue
    let a := map.toPosition range.start
    let b := map.toPosition range.stop
    if a.line != b.line || b.column <= a.column then continue
    let some hover <- hit.info.fmtHover? hit.ctx | continue
    let link <- target env file hit
    rows := rows.push (Json.arr #[a.line, a.column, b.column, toJson (toString hover.fmt), link])
  return rows

def main (args : List String) : IO Unit := do
  let [file, name, out] := args | throw (IO.userError "Expected source, module and output paths")
  initSearchPath (← findSysroot)
  let ctx := Parser.mkInputContext (<- IO.FS.readFile file) file
  let (header, parser, msgs) <- Parser.parseHeader ctx
  let opts := ({} : Options).setBool `Elab.async false
  unsafe enableInitializersExecution
  let (env, log) <- processHeader header opts msgs ctx (leakEnv := true) (mainModule := name.toName)
  let state <- Elab.IO.processCommands ctx parser (Command.mkState env log opts)
  if state.commandState.messages.hasErrors then
    for m in state.commandState.messages.toList do
      IO.eprintln (<- m.toString)
    throw (IO.userError s!"Failed to elaborate {name}")
  let mut rows := #[]
  for tree in state.commandState.infoState.substituteLazy.get.trees do
    rows := rows ++ (<- hints ctx.fileMap state.commandState.env name tree)
  IO.FS.writeFile out (Json.arr rows).compress
