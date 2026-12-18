import Omegyu.Compile.Abi

/-! # Write deployment artifacts -/

namespace Omegyu.Compile

/-- Check every name and compilation before writing any files. A name is
a file stem, so a project can export several builds of the same contract.
An I/O error can still leave a partially written directory. -/
def writeArtifacts (directory : System.FilePath)
    (artifacts : List (String × Except String Lean.Json)) : IO Unit := do
  let mut files : Array (System.FilePath × String) := #[]
  for (name, result) in artifacts do
    if name.isEmpty || !name.toList.all (fun c => c.isAlphanum || c == '_' || c == '-') then
      throw (IO.userError s!"Invalid artifact name '{name}'. Use letters, digits, _ or -.")
    let path := directory / s!"{name}.json"
    if files.any (fun file => file.1 == path) then
      throw (IO.userError s!"Duplicate artifact name '{name}'.")
    let json ← IO.ofExcept (result.mapError fun reason => s!"{name}: {reason}")
    files := files.push (path, json.compress)
  IO.FS.createDirAll directory
  for (path, json) in files do
    IO.FS.writeFile path (json ++ "\n")

end Omegyu.Compile
