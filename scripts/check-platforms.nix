# Evaluate all three launcher profiles on every supported host without building.
let
  flake = builtins.getFlake ("git+file://" + toString ../.);
  inherit (flake.inputs.nixpkgs) lib;
  check =
    system:
    let
      pkgs = flake.inputs.nixpkgs.legacyPackages.${system};
      linux = pkgs.stdenv.hostPlatform.isLinux;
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
      # The direct web launcher starts the gateway without archive options.
      directWeb = import ../subprojects/hydra/gateway.nix {
        inherit pkgs;
        hydra = p.hydra-gateway-server;
        leanRuntime = runtime;
        iets = flake.inputs.iets.packages.${system}.default;
        direct = true;
      };
      webOnly =
        name: web: gateway:
        require name (
          apps.${name}.program == lib.getExe p.${name}
          && p.${name}.system == system
          && contains "${lib.getExe gateway} \"$config\" \"$gateway_port\" &" web.text
          && contains "${p.hydra-gateway-server}/bin/hydra-server " web.text
          && contains (lib.escapeShellArgs [
            (lib.getExe web)
            ""
            ""
            ""
            ""
            ""
          ]) p.${name}.text
          && !(contains "HYDRA_SCHEDULER_SQLITE=" p.${name}.text)
        );
      helper = programs.hydra-worker.libraries.hydra-lib-nix-execution.postPatch;
      namedExecution =
        program:
        let
          libraries = builtins.attrNames program.libraries;
        in
        !(lib.any (
          name: lib.hasSuffix "-sqlite" name || name == "hydra-lib-nix-execution-recovery"
        ) libraries);
    in
    assert require "target system" (
      pkgs.stdenv.hostPlatform.system == system
      && runtime.production.system == system
      && p.hydra-local.system == system
    );
    assert wrapper "EVALUATOR" "hydra-evaluator-worker" "hydra-lean-evaluator";
    assert wrapper "WORKER" "hydra-realization-worker" "hydra-worker";
    assert exposure "hydra-managed-build" && exposure "hydra-phase-collect";
    assert require "host telemetry" (
      (p ? hydra-cpu-arbitration) == linux
      && (flake.checks.${system} ? hydra-darwin-process-telemetry) == pkgs.stdenv.hostPlatform.isDarwin
    );
    assert require "collector" (
      (apps ? hydra-phase-collect) == linux && (p ? hydra-phase-collect) == linux
    );
    assert require "worker helper" (
      if linux then
        contains (lib.getExe programs.hydra-managed-build) helper
      else
        !(contains "packagedBuildHelper" helper)
    );
    assert require "managed warm executor" (
      (p ? hydra-managed-warm-executor) == linux
      && (programs ? hydra-managed-warm-executor) == linux
      && (
        !linux
        || (
          namedExecution programs.hydra-managed-warm-executor
          && namedExecution programs.hydra-managed-warm-worker-postgres
          && contains (lib.getExe p.hydra-managed-warm-executor) p.hydra-managed-warm-worker-postgres.text
        )
      )
    );
    assert require "managed warm local process manager" (
      (p ? hydra-local-build-manager) == linux
      && (p ? hydra-managed-warm-worker-postgres-local) == linux
      && (apps ? hydra-managed-warm-worker-postgres-local) == linux
      && (
        !linux
        || (
          let
            local = p.hydra-managed-warm-worker-postgres-local;
            managed = p.hydra-managed-warm-worker-postgres;
            worker = lib.getExe programs.hydra-managed-warm-worker-postgres;
            executor = lib.getExe p.hydra-managed-warm-executor;
            manager = lib.getExe p.hydra-local-build-manager;
          in
          apps.hydra-managed-warm-worker-postgres-local.program == lib.getExe local
          && contains "exec ${worker} --scoped " local.text
          && contains manager local.text
          && contains executor local.text
          && !(contains "/systemd-run" local.text)
          && contains "${pkgs.systemd}/bin/systemd-run" managed.text
          && !(contains manager managed.text)
        )
      )
    );
    assert require "direct gateway" (
      apps.hydra-direct-gateway.program == lib.getExe p.hydra-direct-gateway
      && p.hydra-direct-gateway.system == system
      && contains "exec ${lib.getExe programs.hydra-direct-gateway} " p.hydra-direct-gateway.text
      && contains "${pkgs.sqlite.bin}/bin/sqlite3" p.hydra-direct-gateway.text
      && contains (lib.getExe flake.inputs.iets.packages.${system}.default) p.hydra-direct-gateway.text
      && contains "${pkgs.nix}/bin/nix-store" p.hydra-direct-gateway.text
    );
    assert webOnly "hydra-local-direct" directWeb programs.hydra-direct-gateway;
    assert webOnly "hydra-local-web" p.hydra-web programs.hydra-web-gateway;
    assert require "local launcher" (
      apps.hydra.program == "${p.hydra-local}/bin/hydra"
      && apps.default.program == apps.hydra.program
      && contains "HYDRA_SCHEDULER_SQLITE=${pkgs.sqlite.bin}/bin/sqlite3" p.hydra-local.text
      && contains "exec ${lib.getExe programs.hydra-scheduler-highs} " p.hydra-scheduler-highs.text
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
      web = p.hydra-local-web.drvPath;
      direct = p.hydra-local-direct.drvPath;
    };
in
lib.genAttrs [ "aarch64-darwin" "aarch64-linux" "x86_64-linux" ] check
