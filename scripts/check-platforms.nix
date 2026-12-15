# Evaluate the checked-out flake on both ARM hosts without building either.
let
  flake = builtins.getFlake ("git+file://" + toString ../.);
  inherit (flake.inputs.nixpkgs) lib;
  check =
    system:
    let
      pkgs = flake.inputs.nixpkgs.legacyPackages.${system};
      linux = system == "aarch64-linux";
      p = flake.packages.${system};
      apps = flake.apps.${system};
      runtime = p.hydra-lean-runtime;
      inherit (runtime) programs;
      contains = needle: lib.hasInfix (builtins.unsafeDiscardStringContext needle);
      require = name: ok: lib.assertMsg ok "${system}: ${name}";
      wrapper =
        role: name: target:
        let
          text = p.${name}.text;
          variable = "HYDRA_${role}_SYSTEMD_RUN=";
        in
        require name (
          apps.${name}.program == lib.getExe p.${name}
          && contains "exec ${lib.getExe programs.${target}} " text
          && contains "HYDRA_${role}_SQLITE=${pkgs.sqlite.bin}/bin/sqlite3" text
          && (
            if linux then
              contains "${variable}${pkgs.systemd}/bin/systemd-run" text
            else
              !(contains variable text || contains "/systemd-run" text)
          )
        );
      exposure =
        name:
        require name (
          (programs ? ${name}) == linux
          && (p ? "${name}-unwrapped") == linux
          && (contains "/bin/${name} " runtime.production.buildCommand) == linux
        );
      portable =
        name:
        let
          deps = map (d: d.pname or "") p."hydra-lib-${name}".allLeanDeps;
        in
        require "${name} imports a platform adapter" (
          lib.intersectLists [
            "hydra-lib-evaluation-linux"
            "hydra-lib-metering-linux"
            "hydra-lib-metering-darwin"
            "hydra-lib-planning-systemd"
            "hydra-lib-managed-build"
          ] deps == [ ]
        );
      helper = programs.hydra-worker.libraries.hydra-lib-nix-execution.postPatch;
    in
    assert require "target system" (
      pkgs.stdenv.hostPlatform.system == system
      && runtime.production.system == system
      && p.hydra-local.system == system
    );
    assert wrapper "EVALUATOR" "hydra-evaluator-worker" "hydra-lean-evaluator";
    assert wrapper "WORKER" "hydra-realization-worker" "hydra-worker";
    assert exposure "hydra-managed-build" && exposure "hydra-phase-collect";
    assert require "collector" (
      (apps ? hydra-phase-collect) == linux && (p ? hydra-phase-collect) == linux
    );
    assert require "worker helper" (
      if linux then
        contains (lib.getExe programs.hydra-managed-build) helper
      else
        !(contains "packagedBuildHelper" helper)
    );
    assert require "local launcher" (
      apps.hydra.program == "${p.hydra-local}/bin/hydra"
      && apps.hydra-web.program == lib.getExe p.hydra-web
      && apps.hydra-scheduler-highs.program == lib.getExe p.hydra-scheduler-highs
      && contains (lib.escapeShellArgs [
        apps.hydra-web.program
        apps.hydra-evaluator-worker.program
        apps.hydra-realization-worker.program
        (lib.getExe pkgs.grpc-health-probe)
        (lib.getExe programs.hydra-scheduler)
        apps.hydra-scheduler-highs.program
      ]) p.hydra-local.text
    );
    assert lib.all portable [
      "queue"
      "evaluation"
      "evaluation-api"
      "worker"
      "metering"
      "planning"
    ];
    {
      production = runtime.production.drvPath;
      launcher = p.hydra-local.drvPath;
    };
in
lib.genAttrs [ "aarch64-darwin" "aarch64-linux" ] check
