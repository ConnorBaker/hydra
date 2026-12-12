{
  pkgs,
  leanToolchain,
  withFixtures ? true,
}:

let
  inherit (pkgs) lib;
  inherit (pkgs.stdenv.hostPlatform) isLinux;
  config = builtins.fromTOML (builtins.readFile ../lakefile.toml);
  inDirectory = dir: builtins.filter (target: (target.srcDir or ".") == dir);
  apps = map (target: target.name) (inDirectory "lean" config.lean_exe);
  buildHelper = "hydra-managed-build";
  verifierTargets = inDirectory "nixos-tests" config.lean_exe;
  verifierLibraries = inDirectory "nixos-tests" config.lean_lib;
  verifiers = map (target: target.name) verifierTargets;
  verifierFile = module: ../. + "/nixos-tests/${lib.replaceStrings [ "." ] [ "/" ] module}.lean";
  verifierFiles = map (target: verifierFile (target.root or target.name)) verifierTargets;
  verifierLibraryFiles = map (target: verifierFile target.name) verifierLibraries;
  setupLake = import ./lean-dependencies.nix { inherit pkgs; };
in
assert builtins.elem buildHelper apps;
pkgs.stdenv.mkDerivation (
  {
    pname = if withFixtures then "hydra-lean-runtime" else "hydra-lean-production";
    version = leanToolchain.version;
    outputs = [
      "out"
    ]
    ++ lib.optionals withFixtures [
      "fixtures"
      "lean"
    ];
    meta.outputsToInstall = [ "out" ];
    passthru = lib.optionalAttrs withFixtures {
      production = import ./lean-runtime.nix {
        inherit pkgs leanToolchain;
        withFixtures = false;
      };
    };
    src = lib.fileset.toSource {
      root = ../.;
      fileset = lib.fileset.unions (
        [
          ../lean
          ../lakefile.toml
          ../lake-manifest.json
          ../lean-toolchain
        ]
        ++ lib.optionals withFixtures (verifierFiles ++ verifierLibraryFiles)
      );
    };
    nativeBuildInputs = [
      leanToolchain
      pkgs.git
      pkgs.nodejs
      pkgs.pkg-config
    ]
    ++ lib.optionals withFixtures [ pkgs.makeWrapper ]
    ++ lib.optionals isLinux [ pkgs.patchelf ];
    buildInputs = [
      leanToolchain
      pkgs.openssl
    ];
    env.LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
    strictDeps = true;
    dontConfigure = true;

    postPatch = lib.optionalString isLinux ''
      substituteInPlace lean/Hydra/Agent/NixExecutionBoundary.lean \
        --replace-fail 'private def packagedBuildHelper : Option System.FilePath := none' \
          "private def packagedBuildHelper : Option System.FilePath := some \"$out/bin/${buildHelper}\""
    '';

    buildPhase = ''
      runHook preBuild
      ${setupLake}
      lake build ${
        lib.escapeShellArgs (
          apps
          # Lake's Hydra library includes adapter proofs outside the umbrella import.
          ++ lib.optionals withFixtures ([ "Hydra" ] ++ verifiers)
        )
      }
      runHook postBuild
    '';

    installPhase = ''
      runHook preInstall
      mkdir -p "$out/bin"
      for program in ${lib.escapeShellArgs apps}; do
        cp ".lake/build/bin/$program" "$out/bin/"
      done
    ''
    + lib.optionalString withFixtures ''
      mkdir -p "$fixtures/bin" "$lean/bin" "$lean/lib/lean"
      for program in ${lib.escapeShellArgs apps}; do
        ln -s "$out/bin/$program" "$fixtures/bin/$program"
        ln -s "$out/bin/$program" "$lean/bin/$program"
      done
      for program in ${lib.escapeShellArgs verifiers}; do
        cp ".lake/build/bin/$program" "$fixtures/bin/"
        ln -s "$fixtures/bin/$program" "$lean/bin/$program"
      done
      for modules in .lake/build/lib/lean .lake/packages/*/.lake/build/lib/lean; do
        if [ -d "$modules" ]; then
          (
            cd "$modules"
            find . -type f \( -name '*.olean*' -o -name '*.ilean' -o -name '*.ir*' \) \
              ! -name '*.hash' -exec cp --parents -t "$lean/lib/lean" -- {} +
          )
        fi
      done
      makeWrapper ${leanToolchain}/bin/lean "$lean/bin/hydra-lean" \
        --set LEAN_PATH "$lean/lib/lean"
    ''
    + ''
      runHook postInstall
    '';

  }
  // lib.optionalAttrs isLinux {
    __structuredAttrs = true;
    outputChecks = {
      out.disallowedRequisites = [ leanToolchain ];
    }
    // lib.optionalAttrs withFixtures {
      fixtures.disallowedRequisites = [ leanToolchain ];
    };

    postFixup = ''
      # Lake's search path selects its bundled libgcc for native binaries.
      # Keep the other entries and resolve libgcc through stdenv's library output.
      for program in "$out/bin/"* ${lib.optionalString withFixtures ''"$fixtures/bin/"*''}; do
        if [[ -L "$program" ]]; then continue; fi
        oldRunpath=$(patchelf --print-rpath "$program")
        IFS=: read -r -a searchPaths <<< "$oldRunpath"
        for index in "''${!searchPaths[@]}"; do
          if [[ "''${searchPaths[$index]}" == "${leanToolchain}/lib" ]]; then
            searchPaths[$index]="${pkgs.stdenv.cc.cc.libgcc}/lib"
          fi
        done
        newRunpath=$(IFS=:; printf '%s' "''${searchPaths[*]}")
        if [[ "$newRunpath" != "$oldRunpath" ]]; then
          patchelf --set-rpath "$newRunpath" "$program"
        fi
        interpreter="${pkgs.stdenv.cc.bintools.dynamicLinker}"
        if [[ "$(patchelf --print-interpreter "$program")" != "$interpreter" ]]; then
          patchelf --set-interpreter "$interpreter" "$program"
        fi
        env -u LD_LIBRARY_PATH -u LD_PRELOAD "$interpreter" --inhibit-cache --list "$program" >/dev/null
      done
    '';
  }
)
