{
  pkgs,
  leanToolchain,
}:

let
  inherit (pkgs) lib;
  inherit (pkgs.stdenv.hostPlatform) isLinux;
  source = lib.fileset.toSource {
    root = ../.;
    fileset = lib.fileset.unions [
      ../lean
      ../lakefile.toml
      ../lake-manifest.json
      ../lean-toolchain
      ../nixos-tests/CompletionHistory.lean
      ../nixos-tests/EvaluatorJournal.lean
      ../nixos-tests/EvaluatorRegistration.lean
      ../nixos-tests/HydraCompletionServer.lean
      ../nixos-tests/HydraCompletionSession.lean
      ../nixos-tests/IetsReports.lean
      ../nixos-tests/NixpkgsReleaseJournal.lean
      ../nixos-tests/NixStoreObservations.lean
      ../nixos-tests/ReservedGrants.lean
      ../nixos-tests/SchedulerGrantComposition.lean
      ../nixos-tests/WorkerAdmission.lean
    ];
  };
  setupLake = import ./lean-dependencies.nix { inherit pkgs; };
  apps = lib.escapeShellArgs [
    "hydra-evaluator"
    "hydra-run"
    "hydra-scheduler"
    "hydra-web-gateway"
    "hydra-worker"
  ];
  verifiers = lib.escapeShellArgs [
    "hydra-check-completion-history"
    "hydra-check-evaluator-journal"
    "hydra-check-evaluator-registration"
    "hydra-check-iets-reports"
    "hydra-check-nix-store"
    "hydra-check-nixpkgs-release-journal"
    "hydra-check-reserved-grants"
    "hydra-check-scheduler-composition"
    "hydra-check-worker-admission"
    "hydra-lean-grpc-server"
  ];
in
pkgs.stdenv.mkDerivation (
  {
    pname = "hydra-lean-runtime";
    version = leanToolchain.version;
    outputs = [
      "out"
      "fixtures"
      "lean"
    ];
    meta.outputsToInstall = [ "out" ];
    src = source;
    nativeBuildInputs = [
      leanToolchain
      pkgs.git
      pkgs.makeWrapper
      pkgs.nodejs
      pkgs.pkg-config
    ]
    ++ lib.optionals isLinux [ pkgs.patchelf ];
    buildInputs = [
      leanToolchain
      pkgs.openssl
    ];
    env.LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
    strictDeps = true;
    dontConfigure = true;

    buildPhase = ''
      runHook preBuild
      ${setupLake}
      lake build Hydra ${apps} ${verifiers}
      runHook postBuild
    '';

    installPhase = ''
      runHook preInstall
      mkdir -p "$out/bin" "$fixtures/bin" "$lean/bin" "$lean/lib/lean"
      for program in ${apps}; do
        cp ".lake/build/bin/$program" "$out/bin/"
        ln -s "$out/bin/$program" "$fixtures/bin/$program"
        ln -s "$out/bin/$program" "$lean/bin/$program"
      done
      for program in ${verifiers}; do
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
      runHook postInstall
    '';

  }
  // lib.optionalAttrs isLinux {
    __structuredAttrs = true;
    outputChecks = {
      out.disallowedRequisites = [ leanToolchain ];
      fixtures.disallowedRequisites = [ leanToolchain ];
    };

    postFixup = ''
      # Lake's search path selects its bundled libgcc for native binaries.
      # Keep the other entries and resolve libgcc through stdenv's library output.
      for program in "$out/bin/"* "$fixtures/bin/"*; do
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
