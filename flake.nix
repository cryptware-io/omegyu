{
  description = "Omegyu Lean contract framework and verified EVM compiler";

  inputs.self.submodules = true;
  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixpkgs-unstable";

  outputs =
    { self, nixpkgs }:
    let
      inherit (nixpkgs) lib;

      releases = {
        x86_64-linux = {
          suffix = "linux";
          sha256 = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb";
        };
        aarch64-linux = {
          suffix = "linux_aarch64";
          sha256 = "35471998152191ef809418ce5bf61f8fc5f209e5e3be05b48bdc4949fdb3e726";
        };
        aarch64-darwin = {
          suffix = "darwin_aarch64";
          sha256 = "49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd";
        };
      };
      systems = builtins.attrNames releases;
      forAllSystems = f: lib.genAttrs systems (system: f nixpkgs.legacyPackages.${system});

      leanFor =
        pkgs:
        let
          version = lib.removePrefix "leanprover/lean4:v" (lib.trim (builtins.readFile ./lean-toolchain));
          release = releases.${pkgs.stdenv.hostPlatform.system};
        in
        pkgs.stdenv.mkDerivation {
          pname = "lean4";
          inherit version;
          src = pkgs.fetchurl {
            url = "https://github.com/leanprover/lean4/releases/download/v${version}/lean-${version}-${release.suffix}.tar.zst";
            inherit (release) sha256;
          };
          nativeBuildInputs = [
            pkgs.zstd
          ]
          ++ lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.autoPatchelfHook ];
          buildInputs = lib.optionals pkgs.stdenv.hostPlatform.isLinux [ pkgs.zlib ];
          # The C toolchain Lean ships to compile programs is not needed to
          # check modules, and its glibc must not be patched.
          autoPatchelfIgnoreMissingDeps = true;
          dontConfigure = true;
          dontBuild = true;
          dontStrip = true;
          installPhase = ''
            mkdir -p $out
            cp -r bin lib include $out/
            rm -rf $out/lib/glibc
          '';
        };
      # Build the C bridge with the same Lean headers as Lake.
      curvesFor =
        pkgs: lean:
        pkgs.buildGoModule {
          pname = "omegyu-curves";
          version = "0.22.0";
          src = lib.fileset.toSource {
            root = ./lean/native;
            fileset = lib.fileset.unions [
              ./lean/native/gnark-crypto
              ./lean/native/lean
              (lib.fileset.fileFilter (
                file:
                file.hasExt "go"
                || builtins.elem file.name [
                  "go.mod"
                  "go.sum"
                ]
              ) ./lean/native)
            ];
          };
          vendorHash = "sha256-8qw8bAZZ6vygqIE6xZ0EdFB1EqVMmqZJD0rcr5Jj+2Q=";
          env.CGO_ENABLED = "1";

          # One archive containing gnark-crypto's curve operations and the Lean ABI bridge.
          # Keep the generated header and the object that consumes it in one build.
          buildPhase = ''
            runHook preBuild
            go build -trimpath -buildmode=c-archive -o libomegyu_curves.a .
            $CC -std=c11 -O2 -fPIC -I. -I${lean}/include -c lean/bridge.c -o bridge.o
            $AR rcs libomegyu_curves.a bridge.o
            runHook postBuild
          '';
          checkPhase = ''
            runHook preCheck
            go test -trimpath .
            runHook postCheck
          '';
          installPhase = ''
            runHook preInstall
            install -Dm644 libomegyu_curves.a $out/lib/libomegyu_curves.a
            notices="$out/share/licenses/omegyu-curves"
            install -Dm644 ${./LICENSE} "$notices/LICENSE"
            install -Dm644 ${./COPYRIGHT} "$notices/COPYRIGHT"
            (cd vendor && find . -type f \( -iname 'LICENSE*' -o -iname 'NOTICE*' -o -iname 'COPYING*' \) \
              -exec install -Dm644 {} "$notices/{}" \;)
            runHook postInstall
          '';
          meta.license = with lib.licenses; [
            gpl3Only
            asl20
            bsd3
          ];
        };
      nativeProject =
        pkgs:
        let
          inherit (self.packages.${pkgs.stdenv.hostPlatform.system}) native omegyu;
        in
        {
          packages = [ native ];
          # A relative Lake dependency keeps machine-specific store paths out
          # of the manifest. Lake copies the immutable sources into its cache.
          shellHook = ''
            mkdir -p .lake
            if [[ -e .lake/omegyu-src && ! -L .lake/omegyu-src ]]; then
              echo 'Omegyu needs .lake/omegyu-src for its source link. Move the existing path first.' >&2
              false
            else
              ln -sfn ${omegyu.src} .lake/omegyu-src
            fi
          '';
        };
    in
    {
      templates.native = {
        path = ./nix/native-template;
        description = "Execute a Prague transaction in Lean with native curve operations";
      };

      packages = forAllSystems (pkgs: rec {
        lean = leanFor pkgs;
        omegyu = pkgs.callPackage ./nix/package.nix { inherit lean; };
        default = omegyu;
        starter = pkgs.callPackage ./nix/starter.nix { inherit lean omegyu; };
        release = pkgs.callPackage ./nix/release.nix { inherit lean omegyu starter; };
        curves = curvesFor pkgs lean;
        native = pkgs.makeSetupHook {
          name = "omegyu-native";
          propagatedBuildInputs = [ lean ];
          substitutions = { inherit lean curves; };
          meta.license = omegyu.meta.license;
        } ./nix/native.sh;
        browserLean = pkgs.callPackage ./web/lean.nix { };
      });
      checks = forAllSystems (
        pkgs:
        let
          inherit (self.packages.${pkgs.stdenv.hostPlatform.system}) lean release curves;
          project = nativeProject pkgs;
        in
        {
          inherit curves;
          native =
            pkgs.runCommandCC "omegyu-native-consumer"
              {
                nativeBuildInputs = project.packages;
                LAKE_NO_CACHE = "1";
              }
              ''
                export HOME=$TMPDIR LEAN_NUM_THREADS=$NIX_BUILD_CORES
                cp -r ${self.templates.native.path} consumer
                chmod -R u+w consumer
                cd consumer
                ${project.shellHook}
                lake --wfail update
                lake --wfail exe replay
                lake --wfail lean ${./ci/NativeEval.lean}
                mkdir "$out"
              '';
          distribution =
            pkgs.runCommand "omegyu-checked-release"
              {
                nativeBuildInputs = [
                  lean
                  pkgs.gnutar
                  pkgs.gzip
                ];
              }
              ''
                export HOME=$TMPDIR LEAN_NUM_THREADS=$NIX_BUILD_CORES
                bash ${./ci/check-release.sh} ${release}
                ln -s ${release} "$out"
              '';
        }
      );
      devShells = forAllSystems (
        pkgs:
        let
          inherit (self.packages.${pkgs.stdenv.hostPlatform.system}) lean native;
          webTools = [
            lean
            pkgs.nodejs_24
            pkgs.solc
            pkgs.just
          ];
          tools = {
            packages = webTools ++ [
              native
              pkgs.jq
              pkgs.python3
              pkgs.nixfmt
              pkgs.actionlint
              pkgs.gitleaks
              pkgs.shellcheck
            ];
            LAKE_NO_CACHE = "1";
          };
          # The pinned Foundry build links these system libraries.
          foundry = pkgs.foundry.overrideAttrs (old: {
            buildInputs = old.buildInputs ++ [
              pkgs.aws-lc
              pkgs.rust-jemalloc-sys
              pkgs.sqlite
              pkgs.zstd
            ];
          });
        in
        {
          ci = pkgs.mkShell tools;
          native = pkgs.mkShell (nativeProject pkgs);
          library = pkgs.mkShell {
            packages = [ lean ];
            LAKE_NO_CACHE = "1";
            LEAN_CC = "cc";
            LIBRARY_PATH = "${lean}/lib";
          };
          docs = pkgs.mkShell (
            {
              packages = webTools;
              LAKE_NO_CACHE = "1";
              LEAN_CC = "cc";
              LIBRARY_PATH = "${lean}/lib";
              OMEGYU_BROWSER_LEAN = self.packages.${pkgs.stdenv.hostPlatform.system}.browserLean;
            }
            // lib.optionalAttrs pkgs.stdenv.hostPlatform.isLinux {
              PLAYWRIGHT_BROWSERS_PATH = pkgs.playwright-driver.browsers;
              PLAYWRIGHT_SKIP_VALIDATE_HOST_REQUIREMENTS = "true";
              PLAYWRIGHT_SKIP_BROWSER_DOWNLOAD = "1";
              # Headless WebKit still needs EGL on runners without a graphics driver.
              OMEGYU_WEBKIT_EGL = "${pkgs.mesa}/share/glvnd/egl_vendor.d";
            }
          );
          default = pkgs.mkShell (
            tools
            // {
              packages = tools.packages ++ [
                pkgs.go
                foundry
              ];
              shellHook = ''
                if [ -d "$PWD/.direnv" ]; then
                  ln -sfn ${lean} "$PWD/.direnv/lean"
                fi
              '';
            }
          );
        }
      );
      formatter = forAllSystems (pkgs: pkgs.nixfmt);
    };
}
