{
  lib,
  runCommand,
  omegyu,
  lean,
}:
let
  inputs = lib.fileset.toSource {
    root = ../.;
    fileset = lib.fileset.unions [
      ../foundry
      ../lean-toolchain
      ../lean/Examples/Upgrades/Upgradeable.lean
    ];
  };
in
runCommand "omegyu-foundry-${omegyu.version}"
  {
    nativeBuildInputs = [ lean ];
    meta.license = omegyu.meta.license;
    LAKE_NO_CACHE = "1";
  }
  ''
    export HOME=$TMPDIR
    cp -rL ${inputs}/foundry "$out"
    chmod -R u+w "$out"
    cd "$out"
    mkdir vendor
    cp -r ${omegyu.src} vendor/omegyu
    chmod -R u+w vendor/omegyu
    cp vendor/omegyu/{LICENSE,COPYRIGHT} .
    substituteInPlace lakefile.toml --replace-fail 'path = ".."' 'path = "vendor/omegyu"'
    lake update
    # Lake also compiled the binding package's configuration on this host.
    rm -rf .lake vendor/omegyu/lean/native/.lake
  ''
