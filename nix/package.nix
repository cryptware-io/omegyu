{
  lib,
  stdenvNoCC,
  lean,
  gnutar,
  gzip,
}:

# The optional native import includes its Lean declarations and Lake
# target. The public library builds without a C compiler or Go archive.
let
  config = builtins.fromTOML (builtins.readFile ../lakefile.toml);
in
stdenvNoCC.mkDerivation {
  pname = config.name;
  inherit (config) version;
  src = lib.fileset.toSource {
    root = ../.;
    fileset = lib.fileset.unions [
      ../COPYRIGHT
      ../LICENSE
      ../lakefile.toml
      ../lake-manifest.json
      ../lean-toolchain
      ../lean/Omegyu.lean
      ../lean/OmegyuNative.lean
      ../lean/native/OmegyuFFI.lean
      ../lean/native/lakefile.lean
      ../lean/native/lake-manifest.json
      (lib.fileset.fileFilter (file: file.hasExt "lean") ../lean/Omegyu)
    ];
  };
  nativeBuildInputs = [
    lean
    gnutar
    gzip
  ];
  LAKE_NO_CACHE = "1";
  dontConfigure = true;
  dontFixup = true;
  buildPhase = ''
    runHook preBuild
    export HOME=$TMPDIR LEAN_NUM_THREADS=$NIX_BUILD_CORES
    lake --wfail build Omegyu
    runHook postBuild
  '';
  installPhase = ''
    runHook preInstall
    mkdir -p "$out/.lake"
    cp -r "$src"/{lean,lean-toolchain,lakefile.toml,lake-manifest.json,LICENSE,COPYRIGHT} "$out/"
    mv .lake/build "$out/.lake/"
    runHook postInstall
  '';
  meta = {
    inherit (config) description;
    license = lib.licenses.gpl3Only;
  };
}
