import Omegyu.Compile.Export

/-! # Reject invalid artifact sets before creating the output directory. -/

open Omegyu.Compile

private def rejected (dir : System.FilePath)
    (images : List (String × Except String Lean.Json)) (reason : String) : IO Unit := do
  let message ← try
    writeArtifacts dir images
    pure ""
  catch e => pure e.toString
  unless message.contains reason do
    throw (IO.userError s!"Expected '{reason}', got '{message}'.")
  if ← dir.pathExists then throw (IO.userError "Wrote an incomplete artifact set.")

#eval IO.FS.withTempDir fun tmp => do
  let dir := tmp / "artifacts"
  let image := ("Counter", Except.ok (Lean.Json.str "example"))
  rejected dir [image, image] "Duplicate artifact name"
  rejected dir [image, ("Next", .error "invalid")] "Next: invalid"
  rejected dir [("../outside", .ok .null)] "Invalid artifact name"
  rejected dir [("", .ok .null)] "Invalid artifact name"
  writeArtifacts dir [image]
  let saved ← IO.FS.readFile (dir / "Counter.json")
  unless saved == "\"example\"\n" do throw (IO.userError "Invalid artifact contents.")
