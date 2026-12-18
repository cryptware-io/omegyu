{
  lib,
  stdenvNoCC,
  fetchurl,
  unzip,
  zstd,
  patchelf,
  pkgsi686Linux,
}:

let
  # Both outputs come from cauli/lean4 at 953605ff64eec6e52c4ea231908c77e12fd685eb.
  # Lean's serialized objects depend on the target word size.
  release = "https://nightly.link/cauli/lean4/actions/runs/41118199770";
  wasm = fetchurl {
    name = "omegyu-wasm-953605f.zip";
    url = "${release}/build-Web%20Assembly.zip";
    hash = "sha256-QabQnPvvMs5LvHEZe6+MFWs6AD8RJVj+Qr6k6A0ZAfs=";
  };
  native = fetchurl {
    name = "omegyu-lean32-953605f.zip";
    url = "${release}/build-Linux%2032bit.zip";
    hash = "sha256-nckAjTG89NvwbLtfi3KCoPJbxxWxyo6uG+nm0LeudA8=";
  };
  x86 = stdenvNoCC.hostPlatform.system == "x86_64-linux";
  libs = with pkgsi686Linux; [
    glibc
    stdenv.cc.cc.lib
    libuv
    openssl
    zlib
  ];
in
stdenvNoCC.mkDerivation {
  pname = "lean-browser";
  version = "4.35.0-953605f";
  # Pin the inputs separately so a binary cache can retain the exact archives.
  passthru.archives = { inherit wasm native; };
  dontUnpack = true;
  dontFixup = true;
  nativeBuildInputs = [
    unzip
    zstd
  ]
  ++ lib.optional x86 patchelf;
  installPhase = ''
    runHook preInstall
    set -o pipefail
    mkdir -p "$out/wasm"
    unzip -p ${wasm} | zstd -dc | tar -xC "$out/wasm" --strip-components=1 \
      --wildcards '*/bin/lean.js' '*/bin/lean.wasm' '*/lib/lean/*.olean*' '*/lib/lean/*.ir*' '*/LICENSE*'
  ''
  + lib.optionalString x86 ''
    mkdir -p "$out/native"
    unzip -p ${native} | zstd -dc | tar -xC "$out/native" --strip-components=1 \
      --wildcards '*/bin/lean' '*/lib/lean/*.so' '*/lib/lean/*.olean*' '*/lib/lean/*.ir*' '*/LICENSE*'
    patchelf --set-interpreter ${pkgsi686Linux.glibc}/lib/ld-linux.so.2 "$out/native/bin/lean"
    for f in "$out/native/bin/lean" "$out/native/lib/lean/"*.so; do
      patchelf --set-rpath "$out/native/lib/lean:${lib.makeLibraryPath libs}" "$f"
    done
    echo 'example : 2 + 2 = 4 := rfl' > Check.lean
    "$out/native/bin/lean" -j1 -DwarningAsError=true Check.lean
  ''
  + ''
    runHook postInstall
  '';
}
