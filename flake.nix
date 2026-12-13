{
  description = "A Nix-based continuous build system";

  inputs.nixpkgs.url = "https://channels.nixos.org/nixos-26.11/nixexprs.tar.xz";

  inputs.iets = {
    url = "github:numtide/iets/1e5aae36bbc046f0d4086df95aea6ef60da50c3a";
    inputs.nixpkgs.follows = "nixpkgs";
  };

  inputs.tribuchet.url = "github:connorbaker/tribuchet/efbdf3d82a1e869805195527d8cb106b3e47d780";

  inputs.nix-grpc-store = {
    url = "github:Mic92/nix-grpc-store/1136edcf65413ab721385ed599b11e79e291dacc";
    inputs.nixpkgs.follows = "nixpkgs";
  };

  inputs.nix = {
    url = "github:NixOS/nix/2.35-maintenance";
    # We want to control the deps precisely
    flake = false;
  };

  inputs.nix-eval-jobs = {
    url = "github:NixOS/nix-eval-jobs/v2.35.4";
    # We want to control the deps precisely
    flake = false;
  };

  inputs.treefmt-nix = {
    url = "github:numtide/treefmt-nix";
    inputs.nixpkgs.follows = "nixpkgs";
  };

  inputs.crane.url = "github:ipetkov/crane";

  inputs.flake-compat = {
    url = "github:NixOS/flake-compat";
    flake = false;
  };

  outputs =
    {
      self,
      nixpkgs,
      iets,
      tribuchet,
      nix,
      nix-grpc-store,
      nix-eval-jobs,
      treefmt-nix,
      crane,
      ...
    }:
    let
      linuxSystems = [
        "x86_64-linux"
        "aarch64-linux"
      ];
      forEachLinuxSystem = nixpkgs.lib.genAttrs linuxSystems;
      darwinSystems = [
        "aarch64-darwin"
      ];
      forEachSystem = nixpkgs.lib.genAttrs (linuxSystems ++ darwinSystems);

      # Platforms we cross-compile `hydra-builder` for, as nixpkgs `config`
      # strings. Only built from x86_64-linux.
      crossSystems = [
        "x86_64-unknown-freebsd"
      ];
      forEachCrossSystem = nixpkgs.lib.genAttrs crossSystems;

      version = nixpkgs.lib.strings.trim (builtins.readFile ./version.txt);

      releaseVersion = "${version}.${
        builtins.substring 0 8 (self.lastModifiedDate or "19700101")
      }.${self.shortRev or "DIRTY"}";

      # makeScope adds non-derivation attrs that fail `nix flake check`
      nonPackageAttrs = [
        "newScope"
        "callPackage"
        "overrideScope"
        "packages"
        "version"
        "releaseVersion"
        "rustWorkspace"
        "hydraPrograms"
      ];

      inherit
        (import ./packaging/scopes.nix {
          inherit (nixpkgs) lib;
          inherit version releaseVersion crane;
          nix-src = nix;
          nix-eval-jobs-src = nix-eval-jobs;
        })
        packageSetsFor
        ;

      packageSetsForSystem = forEachSystem (system: packageSetsFor nixpkgs.legacyPackages.${system});

      packageSetsForCross = forEachLinuxSystem (
        system:
        forEachCrossSystem (
          crossSystem:
          packageSetsFor (
            import nixpkgs {
              localSystem = {
                inherit system;
              };
              crossSystem = {
                config = crossSystem;
              };
            }
          )
        )
      );

      treefmtConfig =
        { ... }:
        {
          projectRootFile = "flake.lock";
          programs.rustfmt = {
            enable = true;
            edition = "2024";
          };
          programs.nixfmt.enable = true;
          programs.taplo.enable = true;
          programs.zizmor.enable = true;
        };

      treefmtEval = system: treefmt-nix.lib.evalModule nixpkgs.legacyPackages.${system} treefmtConfig;
    in
    rec {

      lib.mkLeanInterface =
        { system, modules }:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          leanToolchain = import ./packaging/lean-toolchain.nix { inherit pkgs; };
        in
        (import ./packaging/lean-interface.nix { inherit pkgs leanToolchain; }).fromModules modules;

      lib.mkLocalHydra =
        {
          system,
          evaluator ? false,
          worker ? false,
          scheduler ? false,
          highsPlanner ? false,
        }:
        let
          services = packages.${system};
        in
        import ./packaging/lean-local.nix {
          pkgs = nixpkgs.legacyPackages.${system};
          web = services.hydra-web;
          evaluator = if evaluator then services.hydra-evaluator-worker else null;
          worker = if worker then services.hydra-realization-worker else null;
          scheduler = if scheduler then services.hydra-lean-runtime.components.hydra-scheduler else null;
          highsPlanner = if highsPlanner then services.hydra-scheduler-highs else null;
        };

      overlays.default =
        final: prev:
        let
          packageSets = packageSetsFor final;
        in
        {
          craneLib = crane.mkLib final;
          nixDependenciesForHydra = packageSets.nixDependencies;
          nixComponentsForHydra = packageSets.nixComponents;
          inherit (packageSets) hydraComponents;
          inherit (final.hydraComponents)
            hydra-perl
            hydra
            hydra-notify
            hydra-evaluator-helpers
            hydra-tests
            hydra-manual
            hydra-linters
            hydra-queue-runner
            hydra-builder
            hydra-ad-hoc
            hydra-evaluator
            ;
        };

      hydraJobs = {
        build = forEachSystem (system: packages.${system}.hydra);

        systemTests = forEachSystem (system: packages.${system}.hydra-tests);

        manual = forEachSystem (system: packages.${system}.hydra-manual);

        linters = forEachSystem (system: packages.${system}.hydra-linters);

        queueRunner = forEachSystem (system: packages.${system}.hydra-queue-runner);

        builder = forEachSystem (system: packages.${system}.hydra-builder);

        builderCross = forEachCrossSystem (crossSystem: {
          x86_64-linux = packages.x86_64-linux."hydra-builder-${crossSystem}";
        });

        adHoc = forEachSystem (system: packages.${system}.hydra-ad-hoc);

        nixosTests = import ./nixos-tests {
          inherit nixpkgs nixosModules tribuchet;
          inherit (nix-grpc-store.inputs) niks3;
          forEachSystem = forEachLinuxSystem;
          ietsFor = system: iets.packages.${system}.default;
          nixEvalJobsFor = system: packages.${system}.nix-eval-jobs;
          ietsInventoryFor = system: packages.${system}.iets-with-branch-inventory;
          cpuArbiterFor = system: packages.${system}.hydra-cpu-arbitration;
          leanRuntimeFor = system: packages.${system}.hydra-lean-runtime;
          nixWithGrpcFor = system: packages.${system}.nix-with-grpc-store;
          nixGrpcDaemonFor = system: packages.${system}.nix-grpc-store-server;
          webFor = system: packages.${system}.hydra-web;
          grpcStoreWebFor = system: packages.${system}.hydra-web-grpc-store;
          localDirectFor = system: packages.${system}.hydra-local-direct;
          localHydraFor = system: packages.${system}.hydra-local;
          twoHostInitFor = system: packages.${system}.hydra-init-two-hosts;
          evaluatorWorkerFor = system: packages.${system}.hydra-evaluator-worker;
          realizationWorkerImageFor = system: packages.${system}.hydra-realization-worker-image;
          realizationWorkerFor = system: packages.${system}.hydra-realization-worker;
          grpcStoreRealizationWorkerFor = system: packages.${system}.hydra-realization-worker-grpc-store;
          triggerRegistryFor = system: packages.${system}.hydra-trigger-registry;
        };

        migrations = forEachSystem (
          system:
          let
            pkgs = nixpkgs.legacyPackages.${system};
          in
          import ./subprojects/hydra/sql/check-migrations.nix {
            inherit (pkgs)
              lib
              stdenv
              postgresql_17
              pg-schema-diff
              ;
          }
        );

        container = nixosConfigurations.container.config.system.build.toplevel;
      };

      checks = forEachSystem (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
        in
        hydraJobs.migrations.${system}
        // {
          systemTests = hydraJobs.systemTests.${system};
          clippy = packages.${system}.hydra-clippy;
          clippyAll = packages.${system}.hydra-clippy-all;
          rustTests = packages.${system}.hydra-rust-tests;
          nar-transfer = packages.${system}.hydra-nar-transfer.tests.integration;
          dbix-up-to-date = pkgs.callPackage ./packaging/check-dbix-up-to-date.nix {
            inherit (packages.${system}) hydra;
          };
          formatter = (treefmtEval system).config.build.check self;
          dependency-diagram = pkgs.callPackage ./packaging/check-dependency-diagram.nix {
            # cargo metadata --no-deps only needs manifests and target paths.
            src = packages.${system}.hydra-cargo-deps.src;
          };
        }
        // (nixpkgs.lib.optionalAttrs (builtins.elem system linuxSystems) {
          cpu-policy = packages.${system}.hydra-cpu-policy.tests.unit;
          cpu-arbitration = packages.${system}.hydra-cpu-arbitration.tests.unit;
          completion-failover = hydraJobs.nixosTests.completion-failover.${system};
          completion-history = hydraJobs.nixosTests.completion-history.${system};
          evaluator-journal = hydraJobs.nixosTests.evaluator-journal.${system};
          evaluator-registration = hydraJobs.nixosTests.evaluator-registration.${system};
          evaluator-start = hydraJobs.nixosTests.evaluator-start.${system};
          managed-iets-evaluator = hydraJobs.nixosTests.managed-iets-evaluator.${system};
          evaluation-shards = hydraJobs.nixosTests.evaluation-shards.${system};
          install = hydraJobs.nixosTests.install.${system};
          iets-evaluator = hydraJobs.nixosTests.iets-evaluator.${system};
          jobset-distribution = hydraJobs.nixosTests.jobset-distribution.${system};
          jobset-gateway = hydraJobs.nixosTests.jobset-gateway.${system};
          local-hydra = hydraJobs.nixosTests.local-hydra.${system};
          stock-nix-distribution = hydraJobs.nixosTests.stock-nix-distribution.${system};
          envoy-ingress-recovery = hydraJobs.nixosTests.envoy-ingress-recovery.${system};
          helm-chart = packages.${system}.hydra-helm-examples;
          kubernetes-ingress-recovery = hydraJobs.nixosTests.kubernetes-ingress-recovery.${system};
          kubernetes-managed-builders = hydraJobs.nixosTests.kubernetes-managed-builders.${system};
          kubernetes-cluster = hydraJobs.nixosTests.kubernetes-cluster.${system};
          native-ingress-recovery = hydraJobs.nixosTests.native-ingress-recovery.${system};
          native-ingress-recovery-container =
            hydraJobs.nixosTests.native-ingress-recovery-container.${system};
          lean-denotation = hydraJobs.nixosTests.lean-denotation.${system};
          hydra-lean-interface-client = import ./packaging/lean-interface-check.nix {
            inherit pkgs;
            interface = self.packages.${system}.hydra-lean-jobset-interface;
          };
          lean-imports = import ./packaging/lean-imports-check.nix {
            inherit pkgs;
            leanToolchain = import ./packaging/lean-toolchain.nix { inherit pkgs; };
          };
          lean-laws = import ./lean-tests {
            inherit pkgs;
            leanLibrary = packages.${system}.hydra-lean-runtime.productionLibrary;
            iets = iets.packages.${system}.default;
          };
          evaluator-comparison = import ./lean-tests/NixEvalJobs.nix {
            inherit pkgs;
            leanRuntime = packages.${system}.hydra-lean-runtime;
            iets = iets.packages.${system}.default;
            nix-eval-jobs = packages.${system}.nix-eval-jobs;
          };
          iets-inventory-journal = import ./lean-tests/iets-inventory-journal.nix {
            inherit pkgs;
            leanRuntime = packages.${system}.hydra-lean-runtime;
            iets = packages.${system}.iets-with-branch-inventory;
          };
          managed-nix-worker = hydraJobs.nixosTests.managed-nix-worker.${system};
          managed-nix-evidence = hydraJobs.nixosTests.managed-nix-evidence.${system};
          nixpkgs-release-journal = hydraJobs.nixosTests.nixpkgs-release-journal.${system};
          postgres-headless-reconciliation = hydraJobs.nixosTests.postgres-headless-reconciliation.${system};
          postgres-planned-reconciliation = hydraJobs.nixosTests.postgres-planned-reconciliation.${system};
          postgres-native-worker-gateway = hydraJobs.nixosTests.postgres-native-worker-gateway.${system};
          postgres-external-route-gateway = hydraJobs.nixosTests.postgres-external-route-gateway.${system};
          postgres-routed-worker-first-read =
            hydraJobs.nixosTests.postgres-routed-worker-first-read.${system};
          postgres-routed-worker-gateway = hydraJobs.nixosTests.postgres-routed-worker-gateway.${system};
          realization-worker-grpc = hydraJobs.nixosTests.realization-worker-grpc.${system};
          remote-jobset-gateway = hydraJobs.nixosTests.remote-jobset-gateway.${system};
          sharded-jobset-gateway = hydraJobs.nixosTests.sharded-jobset-gateway.${system};
          sharded-inventory-gateway = hydraJobs.nixosTests.sharded-inventory-gateway.${system};
          reserved-grants = hydraJobs.nixosTests.reserved-grants.${system};
          scheduler-grpc = hydraJobs.nixosTests.scheduler-grpc.${system};
          scheduler-highs = import ./lean-tests/scheduler-highs.nix {
            inherit pkgs;
            leanRuntime = packages.${system}.hydra-lean-runtime;
          };
          tribuchet-agent-protocol = packages.${system}.tribuchet-agent-protocol;
          validate-openapi = hydraJobs.nixosTests.validate-openapi.${system};
          worker-admission = hydraJobs.nixosTests.worker-admission.${system};
          worker-recovery = hydraJobs.nixosTests.worker-recovery.${system};
        })
      );

      packages = forEachSystem (
        system:
        let
          inherit (packageSetsForSystem.${system}) hydraComponents;
          pkgs = nixpkgs.legacyPackages.${system};
          leanToolchain = import ./packaging/lean-toolchain.nix { inherit pkgs; };
          leanRuntime = import ./packaging/lean-runtime.nix { inherit pkgs leanToolchain; };
          # Publish the native Lake targets separately from their deployment wrappers.
          programs = removeAttrs leanRuntime.programs (
            pkgs.lib.optionals (!pkgs.stdenv.hostPlatform.isLinux) [
              "hydra-managed-build"
              "hydra-phase-collect"
            ]
          );
          grpcNix = nix-grpc-store.lib.wrapNix pkgs pkgs.nix;
          web =
            options:
            import ./packaging/lean-web.nix (
              {
                inherit pkgs leanRuntime;
                hydra = hydraComponents.hydra-gateway-server;
                iets = iets.packages.${system}.default;
              }
              // options
            );
        in
        removeAttrs hydraComponents nonPackageAttrs
        // (import ./packaging/lean-interface.nix { inherit pkgs leanToolchain; }).packages
        // pkgs.lib.mapAttrs' (name: drv: pkgs.lib.nameValuePair "${name}-unwrapped" drv) programs
        // {
          default = hydraComponents.hydra-tests;
          hydra-design-manual = import ./packaging/lean-manual.nix {
            inherit pkgs leanToolchain leanRuntime;
          };
          hydra-evaluator-comparison = import ./examples/evaluator-comparison {
            inherit pkgs;
            inherit (hydraComponents) nix-eval-jobs;
          };
          hydra-init-evaluator-comparison = pkgs.writeShellScriptBin "hydra-init-evaluator-comparison" ''
            exec ${pkgs.lib.getExe pkgs.python3} ${./examples/evaluator-comparison/initialize.py} \
              ${packages.${system}.hydra-evaluator-comparison} \
              ${pkgs.lib.getExe packages.${system}.hydra-evaluator-worker} "$@"
          '';
          hydra-helm-examples = pkgs.callPackage ./nixos-tests/helm { };
          hydra-lean-runtime = leanRuntime;
          hydra-run = leanRuntime.components.hydra-run;
          hydra-nar-transfer = pkgs.callPackage ./subprojects/nar-transfer/package.nix {
            craneLib = crane.mkLib pkgs;
          };
          hydra-scheduler = pkgs.writeShellScriptBin "hydra-scheduler" ''
            export HYDRA_SCHEDULER_SQLITE=${pkgs.sqlite.bin}/bin/sqlite3
            exec ${pkgs.lib.getExe leanRuntime.components.hydra-scheduler} "$@"
          '';
          hydra-scheduler-highs = pkgs.writeShellApplication {
            name = "hydra-scheduler-highs";
            inheritPath = false;
            text = ''
              exec ${pkgs.lib.getExe leanRuntime.components.hydra-scheduler-highs} \
                ${pkgs.highs}/bin/highs ${pkgs.coreutils}/bin/timeout "$@"
            '';
          };
          hydra-phase-forecast = pkgs.writeShellScriptBin "hydra-phase-forecast" ''
            export HYDRA_SCHEDULER_SQLITE=${pkgs.sqlite.bin}/bin/sqlite3
            exec ${pkgs.lib.getExe leanRuntime.components.hydra-phase-forecast} "$@"
          '';
          hydra-postgres-promote = pkgs.writeShellApplication {
            name = "hydra-postgres-promote";
            inheritPath = false;
            text = ''
              exec ${pkgs.lib.getExe leanRuntime.components.hydra-postgres-promote} \
                ${pkgs.postgresql_17}/bin/psql ${pkgs.sqlite.bin}/bin/sqlite3 "$@"
            '';
          };
          hydra-trigger-registry = pkgs.writeShellApplication {
            name = "hydra-trigger-registry";
            inheritPath = false;
            text = ''
              export HYDRA_TRIGGER_REGISTRY_SQLITE=${pkgs.sqlite.bin}/bin/sqlite3
              export HYDRA_TRIGGER_REGISTRY_PSQL=${pkgs.postgresql_17}/bin/psql
              exec ${pkgs.lib.getExe leanRuntime.components.hydra-trigger-registry} "$@"
            '';
          };
          hydra-evaluator-worker = pkgs.writeShellApplication {
            name = "hydra-evaluator-worker";
            inheritPath = false;
            runtimeInputs = [
              pkgs.gitMinimal
              pkgs.openssh
            ];
            text = ''
              export HYDRA_EVALUATOR_IETS=${nixpkgs.lib.getExe iets.packages.${system}.default}
              export HYDRA_EVALUATOR_SQLITE=${pkgs.sqlite}/bin/sqlite3
              ${nixpkgs.lib.optionalString pkgs.stdenv.hostPlatform.isLinux ''
                export HYDRA_EVALUATOR_SYSTEMD_RUN=${pkgs.systemd}/bin/systemd-run
              ''}
              export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
              export NIX_SSL_CERT_FILE="''${NIX_SSL_CERT_FILE:-${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt}"
              export IETS_NIX_FALLBACK="''${IETS_NIX_FALLBACK:-never}"
              exec ${pkgs.lib.getExe leanRuntime.components.hydra-lean-evaluator} "$@"
            '';
          };
          hydra-realization-worker = import ./packaging/lean-realization-worker.nix {
            inherit pkgs leanRuntime;
          };
          hydra-web = web { };
          hydra-local-direct = import ./packaging/lean-local.nix {
            inherit pkgs;
            web = web { direct = true; };
          };
          hydra-local-web = lib.mkLocalHydra { inherit system; };
          hydra-local = lib.mkLocalHydra {
            inherit system;
            evaluator = true;
            worker = true;
            scheduler = true;
            highsPlanner = true;
          };
        }
        // nixpkgs.lib.optionalAttrs (builtins.elem system linuxSystems) {
          hydra-lean-shared = import ./packaging/lean-shared.nix { inherit pkgs leanToolchain; };
          hydra-phase-collect = pkgs.writeShellScriptBin "hydra-phase-collect" ''
            export HYDRA_TELEMETRY_SYSTEMCTL=${pkgs.systemd}/bin/systemctl
            exec ${pkgs.lib.getExe leanRuntime.components.hydra-phase-collect} "$@"
          '';
          hydra-init-two-hosts = import ./examples/two-hosts {
            inherit pkgs leanRuntime;
            evaluator = packages.${system}.hydra-evaluator-worker;
          };
          hydra-headless-example = import ./examples/headless {
            inherit pkgs leanRuntime;
          };
          hydra-cpu-policy = pkgs.callPackage ./subprojects/hydra-cpu-policy/package.nix {
            inherit tribuchet;
          };
          hydra-cpu-arbitration = pkgs.callPackage ./subprojects/hydra-cpu-arbitration/package.nix {
            inherit (packages.${system}) hydra-cpu-policy;
            inherit (leanRuntime.components) hydra-managed-build;
          };
          iets-with-branch-inventory = iets.packages.${system}.default.overrideAttrs (old: {
            patches = (old.patches or [ ]) ++ [ ./packaging/patches/iets-branch-inventory.patch ];
          });
          tribuchet-agent-protocol = import ./subprojects/tribuchet-agent-protocol {
            inherit tribuchet system;
          };
          tribuchet-transfer-benchmark = pkgs.callPackage ./benchmarks/tribuchet-transfer/package.nix {
            probe = packages.${system}.tribuchet-transfer-probe;
          };
          tribuchet-transfer-probe = pkgs.callPackage ./benchmarks/tribuchet-transfer/probe/package.nix {
            tribuchet = tribuchet.packages.${system}.default;
          };
          nix-with-grpc-store = grpcNix;
          nix-grpc-store-server = pkgs.callPackage (nix-grpc-store + "/nix/packages/nix-grpc-store.nix") {
            inherit (pkgs.nix.libs) nix-store nix-util;
            inherit (nix-grpc-store.packages.${system}) jwt-cpp;
            stdenv = pkgs.clangStdenv;
          };
          hydra-realization-worker-grpc-store = import ./packaging/lean-realization-worker.nix {
            inherit pkgs leanRuntime;
            nixTools = grpcNix;
          };
          hydra-web-grpc-store = web { nixTools = grpcNix; };
        }
        // nixpkgs.lib.optionalAttrs (system == "x86_64-linux") {
          hydra-realization-worker-image = import ./packaging/lean-realization-worker-image.nix {
            inherit pkgs leanRuntime;
          };
          hydra-compare-releases = import ./packaging/compare-releases.nix {
            inherit pkgs;
            inherit (hydraComponents) nix-eval-jobs;
            iets = iets.packages.${system}.default;
          };
        }
        // nixpkgs.lib.optionalAttrs (system == "x86_64-linux") (
          nixpkgs.lib.mapAttrs' (
            crossSystem: packageSets:
            nixpkgs.lib.nameValuePair "hydra-builder-${crossSystem}" packageSets.hydraComponents.hydra-builder
          ) packageSetsForCross.${system}
        )
      );

      apps = forEachSystem (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
        in
        {
          default = apps.${system}.hydra;
          hydra-run = {
            type = "app";
            program = pkgs.lib.getExe packages.${system}.hydra-run;
            meta.description = "Run a Hydra Lean role";
          };
          hydra-nar-transfer = {
            type = "app";
            program = "${packages.${system}.hydra-nar-transfer}/bin/hydra-nar-transfer";
            meta.description = "Pack and verify reusable chunks of exact NAR bytes";
          };
          hydra-scheduler = {
            type = "app";
            program = pkgs.lib.getExe packages.${system}.hydra-scheduler;
            meta.description = "Serve placement advice or admit registered Hydra work";
          };
          hydra-scheduler-highs = {
            type = "app";
            program = "${packages.${system}.hydra-scheduler-highs}/bin/hydra-scheduler-highs";
            meta.description = "Propose finite Hydra placements with HiGHS";
          };
          hydra-phase-forecast = {
            type = "app";
            program = pkgs.lib.getExe packages.${system}.hydra-phase-forecast;
            meta.description = "Project evaluation and realization measurements into placement advice";
          };
          hydra-postgres-promote = {
            type = "app";
            program = "${packages.${system}.hydra-postgres-promote}/bin/hydra-postgres-promote";
            meta.description = "Promote a configured PostgreSQL authority to its direct standby";
          };
          hydra-trigger-registry = {
            type = "app";
            program = "${packages.${system}.hydra-trigger-registry}/bin/hydra-trigger-registry";
            meta.description = "Serve a configured jobset trigger registry over native gRPC";
          };
          hydra-local-direct = {
            type = "app";
            program = pkgs.lib.getExe packages.${system}.hydra-local-direct;
            meta.description = "Run the local Hydra site with direct evaluation and realization";
          };
          hydra-local-web = {
            type = "app";
            program = "${packages.${system}.hydra-local-web}/bin/hydra";
            meta.description = "Run the local Hydra site and gateway from a deployment file";
          };
          hydra = {
            type = "app";
            program = "${packages.${system}.hydra-local}/bin/hydra";
            meta.description = "Run Hydra's local web, evaluator, and realization services";
          };
          hydra-init-evaluator-comparison = {
            type = "app";
            program = pkgs.lib.getExe packages.${system}.hydra-init-evaluator-comparison;
            meta.description = "Initialize a private scheduled comparison with two evaluator journals";
          };
          hydra-evaluator-worker = {
            type = "app";
            program = "${packages.${system}.hydra-evaluator-worker}/bin/hydra-evaluator-worker";
            meta.description = "Serve configured Iets evaluation profiles over gRPC";
          };
          hydra-realization-worker = {
            type = "app";
            program = "${packages.${system}.hydra-realization-worker}/bin/hydra-realization-worker";
            meta.description = "Serve scoped realization authority over gRPC";
          };
          hydra-web = {
            type = "app";
            program = "${packages.${system}.hydra-web}/bin/hydra-web";
            meta.description = "Run Hydra's Lean jobset backend and local web interface";
          };
        }
        // nixpkgs.lib.optionalAttrs (builtins.elem system linuxSystems) {
          hydra-phase-collect = {
            type = "app";
            program = pkgs.lib.getExe packages.${system}.hydra-phase-collect;
            meta.description = "Collect a managed build profile, serve a Linux unit baseline or relay readings";
          };
          hydra-realization-worker-grpc-store = {
            type = "app";
            program = "${packages.${system}.hydra-realization-worker-grpc-store}/bin/hydra-realization-worker";
            meta.description = "Serve realization with an optional grpc:// Nix store";
          };
          hydra-web-grpc-store = {
            type = "app";
            program = "${packages.${system}.hydra-web-grpc-store}/bin/hydra-web";
            meta.description = "Run Hydra's web interface with optional grpc:// Nix stores";
          };
        }
      );

      devShells = forEachSystem (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          leanToolchain = import ./packaging/lean-toolchain.nix { inherit pkgs; };
          leanBeamSelection = pkgs.runCommand "hydra-beam-toolchain-selection" { } ''
            mkdir -p "$out/toolchains"
            ln -s ${leanToolchain} "$out/toolchains/leanprover--lean4---v${leanToolchain.version}"
          '';
          prepareLean = pkgs.writeShellApplication {
            name = "hydra-prepare-lean";
            runtimeInputs = [
              leanToolchain
              pkgs.git
              pkgs.coreutils
            ];
            text = ''
              lake env true
              grpc=.lake/packages/lean-grpc
              for patch in \
                ${./packaging/patches/lean-grpc-compression-pipes.patch} \
                ${./packaging/patches/lean-grpc-finished-body.patch}; do
                if ! git -C "$grpc" apply --reverse --check "$patch" 2>/dev/null; then
                  git -C "$grpc" apply "$patch"
                fi
              done
              blueprint=.lake/packages/VersoBlueprint
              patch=${./packaging/patches/verso-blueprint-local-graph.patch}
              if ! git -C "$blueprint" apply --reverse --check "$patch" 2>/dev/null; then
                git -C "$blueprint" apply "$patch"
              fi
            '';
          };
        in
        {
          lean = pkgs.mkShell {
            HYDRA_GRAPH_ASSETS = import ./packaging/lean-graph-assets.nix { inherit pkgs; };
            packages = [
              leanToolchain
              prepareLean
              pkgs.git
              pkgs.curl
              pkgs.jq
              pkgs.python3
              pkgs.nodejs
              pkgs.pkg-config
            ];
            buildInputs = [ pkgs.openssl ];
            # Beam finds the compiler named in lean-toolchain using this layout.
            ELAN_HOME = leanBeamSelection;
            LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
            # Search the same OpenSSL used for the gRPC headers before the
            # toolchain's bundled libraries. Load only the libraries in use.
            NIX_CFLAGS_LINK = "-L${pkgs.lib.getLib pkgs.openssl}/lib";
            NIX_LDFLAGS_BEFORE =
              if pkgs.stdenv.hostPlatform.isDarwin then
                "-dead_strip_dylibs -rpath ${leanToolchain}/lib/lean"
              else
                "--as-needed";
          };

          default = import ./packaging/dev-shell.nix {
            inherit pkgs;
            inherit (self.packages.${system})
              nix-perl
              hydra-perl
              hydra
              hydra-notify
              hydra-evaluator-helpers
              hydra-tests
              hydra-manual
              hydra-linters
              hydra-queue-runner
              hydra-builder
              hydra-evaluator
              hydra-ad-hoc
              hydra-cargo-deps
              nix-eval-jobs
              ;
          };
        }
      );

      nixosModules = import ./nixos-modules {
        flakePackages = packages;
      };

      darwinModules = import ./darwin-modules {
        flakePackages = packages;
      };

      formatter = forEachSystem (system: (treefmtEval system).config.build.wrapper);

      nixosConfigurations.container = nixpkgs.lib.nixosSystem {
        system = "x86_64-linux";
        modules = [
          self.nixosModules.hydra
          self.nixosModules.hydraProxy
          {
            system.configurationRevision = self.lastModifiedDate;

            boot.isContainer = true;
            networking.useDHCP = false;
            networking.firewall.allowedTCPPorts = [ 80 ];
            networking.hostName = "hydra";

            services.hydra-dev.enable = true;
            services.hydra-dev.hydraURL = "http://hydra.example.org";
            services.hydra-dev.notificationSender = "admin@hydra.example.org";
            services.hydra-dev.useSubstitutes = true;

            services.hydra-queue-runner-dev.enable = true;

            services.hydra-queue-builder-dev.enable = true;
            services.hydra-queue-builder-dev.queueRunnerAddr = "http://[::1]:50051";
            systemd.services.hydra-queue-builder-dev.after = [ "hydra-queue-runner-dev.service" ];

            services.postgresql.enable = true;

            # The following is to work around the following error from hydra-server:
            #   [error] Caught exception in engine "Cannot determine local time zone"
            time.timeZone = "UTC";
          }
        ];
      };

    };
}
