import Lake

open Lake DSL System

package «omegyu-ffi» where
  license := "GPL-3.0-only"

/-- Lake tracks the archive contents, including changes to the pinned native provider. -/
target curves : FilePath := do
  let some path ← IO.getEnv "OMEGYU_CURVES"
    | error "To use OmegyuNative, enter the Omegyu native Nix shell or set OMEGYU_CURVES to libomegyu_curves.a."
  inputFile (FilePath.mk path) false

@[default_target]
lean_lib OmegyuFFI where
  moreLinkObjs := #[curves]
  precompileLibrary := true
