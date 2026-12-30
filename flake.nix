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
    url = "github:NixOS/nix/2.36-maintenance";
    # We want to control the deps precisely
    flake = false;
  };

  inputs.nix-eval-jobs = {
    url = "github:NixOS/nix-eval-jobs/v2.36.0";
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
      leanFor = forEachSystem (
        system: import ./packaging/lean { pkgs = nixpkgs.legacyPackages.${system}; }
      );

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

      packageSetsForSystem = forEachSystem (
        system:
        packageSetsFor {
          pkgs = nixpkgs.legacyPackages.${system};
        }
      );

      packageSetsForCross = forEachLinuxSystem (
        system:
        forEachCrossSystem (
          crossSystem:
          packageSetsFor {
            pkgs = import nixpkgs {
              localSystem = {
                inherit system;
              };
              crossSystem = {
                config = crossSystem;
              };
            };
          }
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

      lib.fleetObserver = ./deploy/postgres;
      lib.groupedHA = import ./examples/nixos-ha/automatic;
      lib.groupedWriterProxy = import ./examples/nixos-ha/automatic/writer-proxy.nix;
      lib.groupedJob = import ./deploy/grouped/image/demo-job.nix;
      lib.groupedJSON = ./deploy/grouped/image/fleet-object.jq;
      lib.fleetImage = ./deploy/grouped/image;
      lib.fleetObservation = ./deploy/grouped/observe.sh;
      lib.fleetBootstrap = ./deploy/postgres/bootstrap-grouped.sql;
      lib.fleetReceiverGrants = ./deploy/postgres/grant-grouped-receiver.sql;
      lib.groupedPostgres = ./deploy/grouped/model;
      lib.groupedExample = import ./deploy/grouped/example.nix;
      lib.groupedSpec = (import self.lib.groupedPostgres).exampleSpec;
      lib.groupedKubernetes = ./deploy/grouped/kubernetes;
      lib.groupedChart = ./deploy/helm/hydra-grouped;
      lib.mkFleetImage = args: import ./deploy/grouped/image (args // { hydra = self; });
      lib.fleetHelm = ./deploy/helm;

      lib.mkLeanInterface =
        { system, modules }:
        leanFor.${system}.interface.fromModules modules;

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
        import ./deploy/local/package.nix {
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
          packageSets = packageSetsFor { pkgs = final; };
        in
        {
          craneLib = crane.mkLib final;
          nixDependenciesForHydra = packageSets.nixDependencies;
          nixComponentsForHydra = packageSets.nixComponents;
          inherit (packageSets) hydraComponents;
          inherit (final.hydraComponents)
            hydra-perl
            hydra-static
            hydra
            hydra-notify
            hydra-evaluator-helpers
            hydra-tests
            hydra-manual
            hydra-perl-linters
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

        linters = forEachSystem (system: packages.${system}.hydra-perl-linters);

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
          ietsFor = system: packages.${system}.hydra-iets;
          nixEvalJobsFor = system: packages.${system}.nix-eval-jobs;
          ietsInventoryFor = system: packages.${system}.iets-with-branch-inventory;
          cpuArbiterFor = system: packages.${system}.hydra-cpu-arbitration;
          leanRuntimeFor = system: packages.${system}.hydra-lean-runtime;
          nixWithGrpcFor = system: packages.${system}.nix-with-grpc-store;
          nixGrpcDaemonFor = system: packages.${system}.nix-grpc-store-server;
          webFor = system: packages.${system}.hydra-web;
          webServerFor = system: packages.${system}.hydra-gateway-server;
          grpcStoreWebFor = system: packages.${system}.hydra-web-grpc-store;
          localDirectFor = system: packages.${system}.hydra-local-direct;
          localWebFor = system: packages.${system}.hydra-local-web;
          localHydraFor = system: packages.${system}.hydra-local;
          twoHostInitFor = system: packages.${system}.hydra-init-two-hosts;
          evaluatorWorkerFor = system: packages.${system}.hydra-evaluator-worker;
          realizationWorkerImageFor = system: packages.${system}.hydra-realization-worker-image;
          realizationWorkerFor = system: packages.${system}.hydra-realization-worker;
          managedWarmExecutorFor = system: packages.${system}.hydra-managed-warm-executor;
          managedWarmWorkerPostgresFor = system: packages.${system}.hydra-managed-warm-worker-postgres;
          managedWarmWorkerPostgresLocalFor =
            system: packages.${system}.hydra-managed-warm-worker-postgres-local;
          grpcStoreRealizationWorkerFor = system: packages.${system}.hydra-realization-worker-grpc-store;
          triggerRegistryFor = system: backend: packages.${system}."hydra-trigger-registry-${backend}";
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
              postgresql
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
          hydra-proto = packageSetsForSystem.${system}.hydraComponents.rustWorkspace.protoTests;
          nar-transfer = packages.${system}.hydra-nar-transfer.tests.integration;
          dbix-up-to-date = pkgs.callPackage ./subprojects/hydra/sql/check-dbix-up-to-date.nix {
            inherit (packages.${system}) hydra;
          };
          perlcritic = pkgs.callPackage ./packaging/check-perlcritic.nix {
            inherit (packages.${system}) hydra-perl-linters;
          };
          formatter = (treefmtEval system).config.build.check self;
          dependency-diagram = pkgs.callPackage ./scripts/check-dependency-diagram.nix {
            # cargo metadata --no-deps only needs manifests and target paths.
            src = packages.${system}.hydra-cargo-deps.src;
          };
        }
        // (nixpkgs.lib.optionalAttrs (builtins.elem system linuxSystems) {
          cpu-policy = packages.${system}.hydra-cpu-policy.tests.unit;
          cpu-arbitration = packages.${system}.hydra-cpu-arbitration.tests.unit;
          postgres-replay-guard = import ./examples/nixos-ha/automatic/replay.nix {
            inherit pkgs;
            hydra = self;
          };
          grouped-helm = import ./nixos-tests/helm/grouped.nix {
            inherit pkgs;
            chart = self.lib.groupedChart;
          };
          grouped-installation = import ./lean-tests/control/grouped-installation.nix {
            inherit pkgs;
            packages = packages.${system};
            inherit (self) lib;
          };
          grouped-fleet =
            assert import ./deploy/grouped/model/check.nix { inherit (pkgs) lib; };
            import ./nixos-tests/grouped-fleet-eval.nix {
              inherit nixpkgs system nixosModules;
            };
          managed-warm-worker-image = import ./nixos-tests/managed-warm-worker-image.nix {
            inherit pkgs;
            image = packages.${system}.hydra-managed-warm-worker-postgres-pod-image;
            worker = packages.${system}.hydra-managed-warm-worker-postgres-pod;
          };
          build-ingress = packages.${system}.hydra-headless-example.tests.build-ingress;
          completion-failover = hydraJobs.nixosTests.completion-failover.${system};
          completion-history = hydraJobs.nixosTests.completion-history.${system};
          delivery-channel = import ./deploy/delivery-channel/check.nix {
            inherit pkgs;
            leanRuntime = packages.${system}.hydra-lean-runtime;
            worker = packages.${system}.hydra-worker-unwrapped;
            channel = packages.${system}.hydra-delivery-channel;
          };
          delivery-routes = import ./lean-tests/control/delivery-routes.nix {
            inherit pkgs;
            leanRuntime = packages.${system}.hydra-lean-runtime;
            narTransfer = packages.${system}.hydra-nar-transfer;
          };
          evaluator-journal = hydraJobs.nixosTests.evaluator-journal.${system};
          evaluator-registration = hydraJobs.nixosTests.evaluator-registration.${system};
          evaluator-start = hydraJobs.nixosTests.evaluator-start.${system};
          managed-iets-evaluator = hydraJobs.nixosTests.managed-iets-evaluator.${system};
          managed-admission-service = import ./lean-tests/control/managed-admission-service.nix {
            inherit pkgs;
            leanRuntime = packages.${system}.hydra-lean-runtime;
            service = packages.${system}.hydra-managed-admission-postgres;
          };
          managed-warm-worker-service = import ./lean-tests/control/managed-warm-worker-service.nix {
            inherit pkgs;
            inherit (self.lib) fleetObserver;
            leanRuntime = packages.${system}.hydra-lean-runtime;
            detachedWorker =
              pkgs.callPackage packages.${system}.hydra-lean-runtime.components.hydra-managed-warm-executor.wrap
                {
                  leanGrpcZlibHelper = packages.${system}.hydra-lean-zlib-helper;
                };
          };
          notification-handoff = import ./lean-tests/storage/notification-handoff.nix {
            inherit pkgs;
            inherit (packages.${system}.hydra-lean-runtime) programs;
            iets = packages.${system}.hydra-iets;
          };
          paired-native-publication = hydraJobs.nixosTests.paired-native-publication.${system};
          paired-native-publication-handoff =
            hydraJobs.nixosTests.paired-native-publication-handoff.${system};
          evaluation-shards = hydraJobs.nixosTests.evaluation-shards.${system};
          install = hydraJobs.nixosTests.install.${system};
          iets-evaluator = hydraJobs.nixosTests.iets-evaluator.${system};
          jobset-distribution = hydraJobs.nixosTests.jobset-distribution.${system};
          jobset-gateway = hydraJobs.nixosTests.jobset-gateway.${system};
          local-hydra = hydraJobs.nixosTests.local-hydra.${system};
          stock-nix-distribution = hydraJobs.nixosTests.stock-nix-distribution.${system};
          stock-nix-delivery = hydraJobs.nixosTests.stock-nix-delivery.${system};
          envoy-ingress-recovery = hydraJobs.nixosTests.envoy-ingress-recovery.${system};
          helm-chart = packages.${system}.hydra-helm-examples;
          kubernetes-ingress-recovery = hydraJobs.nixosTests.kubernetes-ingress-recovery.${system};
          kubernetes-managed-builders = hydraJobs.nixosTests.kubernetes-managed-builders.${system};
          kubernetes-cluster = hydraJobs.nixosTests.kubernetes-cluster.${system};
          native-ingress-recovery = hydraJobs.nixosTests.native-ingress-recovery.${system};
          native-ingress-recovery-container =
            hydraJobs.nixosTests.native-ingress-recovery-container.${system};
          lean-denotation = hydraJobs.nixosTests.lean-denotation.${system};
          lean-laws = import ./lean-tests {
            inherit pkgs;
            leanRuntime = packages.${system}.hydra-lean-runtime;
            iets = packages.${system}.hydra-iets;
          };
          evaluator-comparison = import ./lean-tests/compute/NixEvalJobs.nix {
            inherit pkgs;
            leanRuntime = packages.${system}.hydra-lean-runtime;
            iets = packages.${system}.hydra-iets;
            nix-eval-jobs = packages.${system}.nix-eval-jobs;
          };
          iets-inventory-journal = import ./lean-tests/compute/iets-inventory-journal.nix {
            inherit pkgs;
            leanRuntime = packages.${system}.hydra-lean-runtime;
            iets = packages.${system}.iets-with-branch-inventory;
          };
          managed-cloud-profile = import ./examples/managed-cloud/check.nix {
            inherit pkgs;
            leanRuntime = packages.${system}.hydra-lean-runtime;
          };
          managed-cloud-workload = import ./examples/managed-cloud/workload.nix {
            inherit system;
            hydra = self;
          };
          managed-nix-worker = hydraJobs.nixosTests.managed-nix-worker.${system};
          managed-warm-actuator = hydraJobs.nixosTests.managed-warm-actuator.${system};
          managed-warm-worker-stock = hydraJobs.nixosTests.managed-warm-worker-stock.${system};
          managed-warm-worker-local-stock = hydraJobs.nixosTests.managed-warm-worker-local-stock.${system};
          managed-warm-worker-promotion = hydraJobs.nixosTests.managed-warm-worker-promotion.${system};
          managed-nix-evidence = hydraJobs.nixosTests.managed-nix-evidence.${system};
          nixpkgs-release-journal = hydraJobs.nixosTests.nixpkgs-release-journal.${system};
          postgres-headless-reconciliation = hydraJobs.nixosTests.postgres-headless-reconciliation.${system};
          postgres-planned-reconciliation = hydraJobs.nixosTests.postgres-planned-reconciliation.${system};
          postgres-native-worker-gateway = hydraJobs.nixosTests.postgres-native-worker-gateway.${system};
          postgres-planned-evidenced-worker-gateway =
            hydraJobs.nixosTests.postgres-planned-evidenced-worker-gateway.${system};
          postgres-named-child = hydraJobs.nixosTests.postgres-named-child.${system};
          postgres-named-child-scheduler = hydraJobs.nixosTests.postgres-named-child-scheduler.${system};
          postgres-named-child-scheduler-replay =
            hydraJobs.nixosTests.postgres-named-child-scheduler-replay.${system};
          postgres-named-child-scheduler-interrupted =
            hydraJobs.nixosTests.postgres-named-child-scheduler-interrupted.${system};
          postgres-evidenced-worker-gateway =
            hydraJobs.nixosTests.postgres-evidenced-worker-gateway.${system};
          postgres-external-evidenced-worker-gateway =
            hydraJobs.nixosTests.postgres-external-evidenced-worker-gateway.${system};
          postgres-external-route-gateway = hydraJobs.nixosTests.postgres-external-route-gateway.${system};
          postgres-routed-worker-first-read =
            hydraJobs.nixosTests.postgres-routed-worker-first-read.${system};
          postgres-routed-worker-gateway = hydraJobs.nixosTests.postgres-routed-worker-gateway.${system};
          postgres-routed-evidenced-worker-gateway =
            hydraJobs.nixosTests.postgres-routed-evidenced-worker-gateway.${system};
          realization-worker-grpc = hydraJobs.nixosTests.realization-worker-grpc.${system};
          remote-jobset-gateway = hydraJobs.nixosTests.remote-jobset-gateway.${system};
          sharded-jobset-gateway = hydraJobs.nixosTests.sharded-jobset-gateway.${system};
          sharded-inventory-gateway = hydraJobs.nixosTests.sharded-inventory-gateway.${system};
          reserved-grants = hydraJobs.nixosTests.reserved-grants.${system};
          scheduler-grpc = hydraJobs.nixosTests.scheduler-grpc.${system};
          scheduler-highs = import ./lean-tests/compute/scheduler-highs.nix {
            inherit pkgs;
            leanRuntime = packages.${system}.hydra-lean-runtime;
          };
          tribuchet-agent-protocol = packages.${system}.tribuchet-agent-protocol;
          tribuchet-execution = import ./benchmarks/tribuchet-execution {
            inherit pkgs tribuchet;
            leanRuntime = packages.${system}.hydra-lean-runtime;
          };
          tribuchet-reporting = import ./benchmarks/tribuchet-reporting {
            inherit pkgs tribuchet;
            leanRuntime = packages.${system}.hydra-lean-runtime;
          };
          tribuchet-transfer = import ./benchmarks/tribuchet-transfer/comparison.nix {
            inherit pkgs tribuchet;
            transfer = packages.${system}.hydra-nar-transfer;
          };
          validate-openapi = hydraJobs.nixosTests.validate-openapi.${system};
          worker-admission = hydraJobs.nixosTests.worker-admission.${system};
          worker-recovery = hydraJobs.nixosTests.worker-recovery.${system};
        })
        // nixpkgs.lib.optionalAttrs (system == "x86_64-linux") {
          nixos-fleet = import ./examples/nixos-fleet/test.nix { hydra = self; };
          nixos-ha = import ./examples/nixos-ha/test.nix { hydra = self; };
          nixos-ha-scoped-registry = import ./examples/nixos-ha/scoped.nix { hydra = self; };
          nixos-ha-patroni = import ./examples/nixos-ha/automatic/test.nix { hydra = self; };
          nixos-ha-patroni-retained = import ./examples/nixos-ha/automatic/retained.nix { hydra = self; };
          nixos-ha-patroni-worker-reboot = import ./examples/nixos-ha/automatic/retained.nix {
            hydra = self;
            workerReboot = true;
          };
          nixos-ha-patroni-application-loss = import ./examples/nixos-ha/automatic/retained.nix {
            hydra = self;
            applicationLoss = true;
          };
          nixos-ha-patroni-replicas = import ./examples/nixos-ha/automatic/replicas.nix { hydra = self; };
          nixos-ha-patroni-replicas-writer-loss = import ./examples/nixos-ha/automatic/replicas.nix {
            hydra = self;
            writerLoss = true;
          };
          nixos-ha-patroni-managed = import ./examples/nixos-ha/automatic/replicas.nix {
            hydra = self;
            writerLoss = true;
            managedJournal = true;
          };
          nixos-ha-patroni-managed-worker-reboot = import ./examples/nixos-ha/automatic/replicas.nix {
            hydra = self;
            workerReboot = true;
            managedJournal = true;
          };
          nixos-ha-patroni-managed-gateway-stall = import ./examples/nixos-ha/automatic/replicas.nix {
            hydra = self;
            managedJournal = true;
            gatewayStall = true;
          };
          nixos-ha-patroni-managed-coordinator-first = import ./examples/nixos-ha/automatic/replicas.nix {
            hydra = self;
            managedJournal = true;
            loseGrantor = "first";
          };
          nixos-ha-patroni-managed-coordinator-second = import ./examples/nixos-ha/automatic/replicas.nix {
            hydra = self;
            managedJournal = true;
            loseGrantor = "second";
          };
          nixos-ha-patroni-dcs-loss = import ./examples/nixos-ha/automatic/test.nix {
            hydra = self;
            dcsLoss = true;
          };
          nixos-ha-browser = import ./examples/nixos-ha/browser/test.nix { hydra = self; };
          nixos-ha-browser-execution = import ./examples/nixos-ha/browser/test.nix {
            hydra = self;
            executionRecovery = true;
          };
          nixos-ha-browser-open-evaluation = import ./examples/nixos-ha/browser/test.nix {
            hydra = self;
            openEvaluation = true;
          };
          nixos-ha-browser-journal-spare = import ./examples/nixos-ha/browser/test.nix {
            hydra = self;
            journalSpare = true;
          };
          nixos-ha-route-authority = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            managedRoute = true;
          };
          nixos-ha-routed-browser = import ./examples/nixos-ha/routed/test.nix { hydra = self; };
          nixos-ha-routed-headless = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            headless = true;
          };
          nixos-ha-routed-controller-loss = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            headless = true;
            controllerLoss = true;
          };
          nixos-ha-routed-retained = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            retained = true;
          };
          nixos-ha-routed-retained-worker-loss = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            retainedWorkerLoss = true;
          };
          nixos-ha-routed-source-loss = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            sourceLoss = true;
          };
          nixos-ha-routed-journal-loss = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            journalLoss = true;
          };
          nixos-ha-routed-frontends = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            redundantBrowser = true;
          };
          nixos-ha-routed-execution = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            redundantBrowser = true;
            replaceExecution = true;
          };
          nixos-ha-routed-builder = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            redundantBrowser = true;
            replaceExecution = true;
            roleLoss = "builder";
          };
          nixos-ha-routed-builder-reboot = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            redundantBrowser = true;
            replaceExecution = true;
            roleLoss = "builder";
            builderReboot = true;
          };
          nixos-ha-routed-evaluator = import ./examples/nixos-ha/routed/test.nix {
            hydra = self;
            redundantBrowser = true;
            replaceExecution = true;
            roleLoss = "evaluator";
          };
          scheduled-jobset-release-live = hydraJobs.nixosTests.scheduled-jobset-release-live.${system};
          scheduled-jobset-release = hydraJobs.nixosTests.scheduled-jobset-release.${system};
          scheduled-jobset-comparison-delivery =
            hydraJobs.nixosTests.scheduled-jobset-comparison-delivery.${system};
          scheduled-jobset-comparison-highs =
            hydraJobs.nixosTests.scheduled-jobset-comparison-highs.${system};
          scheduled-jobset-comparison-producer-recovery =
            hydraJobs.nixosTests.scheduled-jobset-comparison-producer-recovery.${system};
          scheduled-jobset-comparison-wake = hydraJobs.nixosTests.scheduled-jobset-comparison-wake.${system};
        }
        // nixpkgs.lib.optionalAttrs (system == "aarch64-darwin") {
          hydra-darwin-process-telemetry =
            pkgs.callPackage ./packages/compute/metering/implementations/darwin/libproc/package.nix
              {
                inherit (leanFor.${system}) leanToolchain;
                population = leanFor.${system}.interface.fromModules [ "HydraMeteringLaws.PhaseCharges" ];
              };
        }
        // nixpkgs.lib.optionalAttrs (builtins.elem system linuxSystems) (
          import ./packaging/lean/checks.nix {
            inherit pkgs;
            inherit (leanFor.${system}) leanToolchain workspace;
            leanRuntime = packages.${system}.hydra-lean-runtime;
            interface = packages.${system}.hydra-lean-jobset-interface;
          }
          // {
            lean-fleet-eval =
              let
                fleetHost = nixpkgs.lib.nixosSystem {
                  inherit system;
                  modules = [
                    self.nixosModules.lean-fleet
                    {
                      boot.isContainer = true;
                      system.stateVersion = "25.05";
                      services.hydra-lean-fleet = {
                        enable = true;
                        pgServiceFileCredential = "/run/secrets/hydra-pg_service.conf";
                        gateway = {
                          enable = true;
                          configFileCredential = "/run/secrets/hydra-gateway.json";
                        };
                        evaluator = {
                          enable = true;
                          configFileCredential = "/run/secrets/hydra-evaluator.json";
                        };
                        worker = {
                          enable = true;
                          configFileCredential = "/run/secrets/hydra-worker.json";
                        };
                        scheduler = {
                          enable = true;
                          configFileCredential = "/run/secrets/hydra-scheduler.json";
                        };
                        evaluationReconciler = {
                          enable = true;
                          configFileCredential = "/run/secrets/hydra-reconciler.json";
                        };
                        warmScaler = {
                          enable = true;
                          configFileCredential = "/run/secrets/hydra-scaler.json";
                        };
                        triggerRegistry = {
                          enable = true;
                          configFileCredential = "/run/secrets/hydra-trigger-registry.json";
                        };
                        buildIngress = {
                          enable = true;
                          configFileCredential = "/run/secrets/hydra-build-ingress.json";
                        };
                      };
                    }
                  ];
                };
              in
              pkgs.runCommand "check-hydra-lean-fleet-eval" { } ''
                test -n ${pkgs.lib.escapeShellArg fleetHost.config.system.build.toplevel.drvPath}
                touch "$out"
              '';
          }
        )
      );

      packages = forEachSystem (
        system:
        let
          inherit (packageSetsForSystem.${system}) hydraComponents;
          pkgs = nixpkgs.legacyPackages.${system};
          lean = leanFor.${system};
          leanRuntime = lean.runtime;
          # Publish the native Lake targets separately from their deployment wrappers.
          inherit (leanRuntime) programs;
          grpcNix = nix-grpc-store.lib.wrapNix pkgs pkgs.nix;
          web =
            options:
            import ./subprojects/hydra/gateway.nix (
              {
                inherit pkgs leanRuntime;
                hydra = hydraComponents.hydra-gateway-server;
                iets = packages.${system}.hydra-iets;
              }
              // options
            );
        in
        removeAttrs hydraComponents nonPackageAttrs
        // leanRuntime.libraries
        // lean.interface.packages
        // pkgs.lib.mapAttrs' (name: drv: pkgs.lib.nameValuePair "${name}-unwrapped" drv) programs
        // {
          default = hydraComponents.hydra-tests;
          hydra-design-manual-pages = import ./docs/manual/pages.nix {
            inherit pkgs;
            manual = packages.${system}.hydra-design-manual;
          };
          hydra-design-manual = import ./docs/manual/package.nix {
            inherit pkgs leanRuntime;
            inherit (lean) leanToolchain workspace prepareDependencies;
            projectRepository = "https://github.com/ConnorBaker/hydra";
            projectRevision = self.rev or null;
          };
          hydra-evaluator-comparison = import ./examples/evaluator-comparison {
            inherit pkgs;
            inherit (hydraComponents) nix-eval-jobs;
          };
          hydra-init-evaluator-comparison = pkgs.callPackage ./examples/evaluator-comparison/initializer.nix {
            inherit (packages.${system}) hydra-evaluator-comparison hydra-evaluator-worker;
          };
          hydra-helm-examples = pkgs.callPackage ./nixos-tests/helm { inherit (self.lib) fleetHelm; };
          hydra-lean-runtime = leanRuntime;
          hydra-fleet-initialize = pkgs.writeShellApplication {
            name = "hydra-fleet-initialize";
            runtimeInputs = with packages.${system}; [
              hydra-managed-warm-setup-postgres
              hydra-evaluator-worker
              hydra-evaluation-reconciler-postgres
              hydra-fleet-observe
              pkgs.coreutils
              pkgs.nix
            ];
            runtimeEnv.HYDRA_FLEET_ROSTER = "${self.lib.groupedPostgres}/roster-plan.json";
            runtimeEnv.HYDRA_FLEET_PLAN = pkgs.writeText "hydra-fleet-plan.nix" ''
              import ${./deploy/grouped/plan.nix} {
                lib = import ${pkgs.path}/lib;
                model = import ${self.lib.groupedPostgres};
              }
            '';
            text = ''
              umask 077
              service_file=''${PGSERVICEFILE-}
              unset "''${!PG@}"
              if [[ -n $service_file ]]; then export PGSERVICEFILE=$service_file; fi
              export PGCONNECT_TIMEOUT=10 PGSYSCONFDIR=/dev/null PGPASSFILE=/dev/null
              exec ${pkgs.lib.getExe programs.hydra-fleet-initialize} "$@"
            '';
          };
          hydra-fleet-observe = pkgs.writeShellApplication {
            name = "hydra-fleet-observe";
            runtimeInputs = [
              pkgs.postgresql
              pkgs.jq
            ];
            runtimeEnv.FLEET_INSPECT = "${self.lib.fleetObserver}/fleet-inspect.sql";
            text = ''
              service_file=''${PGSERVICEFILE:?set the absolute path to the installation service file}
              [[ $service_file == /* ]]
              unset "''${!PG@}"
              export PGSERVICEFILE=$service_file
            ''
            + builtins.readFile self.lib.fleetObservation;
          };
          hydra-lean-beam = pkgs.callPackage ./packaging/lean/beam.nix {
            inherit (lean) leanToolchain;
          };
          hydra-lean-zlib-helper = pkgs.callPackage ./packaging/lean/zlib-helper.nix { };
          hydra-run = leanRuntime.components.hydra-run;
          hydra-build-ingress = pkgs.callPackage programs.hydra-build-ingress.wrap { };
          hydra-nar-transfer = pkgs.callPackage ./subprojects/nar-transfer/package.nix {
            craneLib = crane.mkLib pkgs;
          };
          hydra-scheduler = pkgs.callPackage programs.hydra-scheduler.wrap { };
          hydra-scheduler-highs = pkgs.callPackage programs.hydra-scheduler-highs.wrap { };
          hydra-phase-forecast = pkgs.callPackage programs.hydra-phase-forecast.wrap { };
          hydra-evaluation-reconciler-postgres =
            pkgs.callPackage programs.hydra-evaluation-reconciler-postgres.wrap
              { };
          hydra-managed-warm-scaler-postgres =
            pkgs.callPackage programs.hydra-managed-warm-scaler-postgres.wrap
              { };
          hydra-managed-warm-setup-postgres =
            pkgs.callPackage programs.hydra-managed-warm-setup-postgres.wrap
              { };
          hydra-managed-warm-issuer-postgres =
            pkgs.callPackage programs.hydra-managed-warm-issuer-postgres.wrap
              { };
          hydra-publication-archive = programs.hydra-publication-archive;
          hydra-scheduler-postgres = pkgs.callPackage programs.hydra-scheduler-postgres.wrap { };
          hydra-managed-admission-postgres =
            pkgs.callPackage programs.hydra-managed-admission-postgres.wrap
              { };
          hydra-postgres-promote = pkgs.callPackage programs.hydra-postgres-promote.wrap { };
          hydra-trigger-registry = pkgs.callPackage programs.hydra-trigger-registry.wrap { };
          hydra-trigger-registry-sqlite = pkgs.callPackage programs.hydra-trigger-registry.wrap {
            postgresql = null;
          };
          hydra-trigger-registry-postgres = pkgs.callPackage programs.hydra-trigger-registry.wrap {
            sqlite = null;
          };
          hydra-iets = iets.packages.${system}.default.overrideAttrs (old: {
            patches = (old.patches or [ ]) ++ [
              ./packaging/patches/iets-branch-inventory.patch
              ./packaging/patches/iets-deterministic-reports.patch
            ];
          });
          hydra-evaluator-worker = pkgs.callPackage programs.hydra-lean-evaluator.wrap {
            iets = packages.${system}.hydra-iets;
          };
          hydra-realization-worker = pkgs.callPackage programs.hydra-worker.wrap {
            leanGrpcZlibHelper = packages.${system}.hydra-lean-zlib-helper;
          };
          hydra-web = web { };
          hydra-direct-gateway = pkgs.callPackage programs.hydra-direct-gateway.wrap {
            iets = packages.${system}.hydra-iets;
          };
          hydra-local-direct = import ./deploy/local/package.nix {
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
          hydra-delivery-channel = import ./deploy/delivery-channel/package.nix { inherit pkgs; };
          hydra-lean-shared = lean.leanShared;
          hydra-phase-collect = pkgs.callPackage programs.hydra-phase-collect.wrap { };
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
          iets-with-branch-inventory = packages.${system}.hydra-iets;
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
          hydra-realization-worker-grpc-store = pkgs.callPackage programs.hydra-worker.wrap {
            nixTools = grpcNix;
            leanGrpcZlibHelper = packages.${system}.hydra-lean-zlib-helper;
          };
          hydra-web-grpc-store = web { nixTools = grpcNix; };
        }
        // nixpkgs.lib.optionalAttrs (builtins.elem system linuxSystems) {
          hydra-local-build-manager =
            pkgs.callPackage ./packages/substrates/nix/implementations/linux-process/package.nix
              { };
          hydra-managed-warm-executor = pkgs.callPackage programs.hydra-managed-warm-executor.wrap {
            leanGrpcZlibHelper = packages.${system}.hydra-lean-zlib-helper;
          };
          hydra-managed-warm-worker-postgres =
            pkgs.callPackage programs.hydra-managed-warm-worker-postgres.wrap
              {
                detachedWorker = packages.${system}.hydra-managed-warm-executor;
                leanGrpcZlibHelper = packages.${system}.hydra-lean-zlib-helper;
              };
          hydra-managed-warm-worker-postgres-local =
            pkgs.callPackage programs.hydra-managed-warm-worker-postgres.wrapLocal
              {
                detachedWorker = packages.${system}.hydra-managed-warm-executor;
                processManager = packages.${system}.hydra-local-build-manager;
                leanGrpcZlibHelper = packages.${system}.hydra-lean-zlib-helper;
              };
          hydra-managed-warm-worker-postgres-pod =
            pkgs.callPackage programs.hydra-managed-warm-worker-postgres.wrapPod
              {
                detachedWorker = packages.${system}.hydra-managed-warm-executor;
                processManager = packages.${system}.hydra-local-build-manager;
                leanGrpcZlibHelper = packages.${system}.hydra-lean-zlib-helper;
              };
          hydra-fleet-controller-image = self.lib.mkFleetImage { inherit pkgs; };
          hydra-portable-fleet-controller-image = self.lib.mkFleetImage {
            inherit pkgs;
            portable = true;
          };
          hydra-fleet-worker-image = packages.${system}.hydra-managed-warm-worker-postgres-pod-image;
          hydra-grouped-chart =
            pkgs.runCommand "hydra-grouped-chart" { nativeBuildInputs = [ pkgs.kubernetes-helm ]; }
              ''
                mkdir -p "$out"
                helm package ${self.lib.groupedChart} -d "$out"
              '';
          hydra-managed-warm-worker-postgres-pod-image =
            import ./services/managed-warm-worker-postgres/image.nix
              {
                inherit pkgs;
                worker = packages.${system}.hydra-managed-warm-worker-postgres-pod;
              };
        }
        // nixpkgs.lib.optionalAttrs (system == "x86_64-linux") {
          hydra-realization-worker-image = programs.hydra-worker.image {
            inherit pkgs;
            inherit (programs) hydra-managed-build;
            leanGrpcZlibHelper = packages.${system}.hydra-lean-zlib-helper;
          };
          hydra-nixpkgs-release = import ./examples/nixpkgs-release {
            inherit pkgs;
            # Both release modes use the scheduler's built-in placement.
            hydra-local = lib.mkLocalHydra {
              inherit system;
              evaluator = true;
              worker = true;
              scheduler = true;
            };
          };
          hydra-compare-releases = import ./scripts/compare-releases.nix {
            inherit pkgs;
            inherit (hydraComponents) nix-eval-jobs;
            iets = packages.${system}.hydra-iets;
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
          mkApp = pkg: description: {
            type = "app";
            program = pkgs.lib.getExe pkg;
            meta.description = description;
          };
          mkApps = pkgs.lib.mapAttrs (
            name: description:
            mkApp (
              if name == "hydra" then packages.${system}.hydra-local else packages.${system}.${name}
            ) description
          );
          commonApps = {
            hydra-run = "Run a Hydra Lean role";
            hydra-fleet-initialize = "Initialize, resume or inspect an original grouped PostgreSQL deployment";
            hydra-fleet-observe = "Read grouped bindings through the installation roles";
            hydra-nar-transfer = "Pack and verify reusable chunks of exact NAR bytes";
            hydra-scheduler = "Serve placement advice or admit registered Hydra work";
            hydra-scheduler-highs = "Propose finite Hydra placements with HiGHS";
            hydra-phase-forecast = "Project evaluation and realization measurements into placement advice";
            hydra-evaluation-reconciler-postgres = "Reconcile one scheduled evaluation and its first managed realization";
            hydra-managed-warm-scaler-postgres = "Scale a managed Kubernetes worker fleet against PostgreSQL";
            hydra-managed-warm-setup-postgres = "Provision one scheduled evaluator and one managed worker on fresh PostgreSQL databases";
            hydra-managed-warm-issuer-postgres = "Issue a delivery from the original retired managed worker";
            hydra-publication-archive = "Read protected issuance and confirmation records on the sender host";
            hydra-scheduler-postgres = "Visit one page of named PostgreSQL realization grants";
            hydra-managed-admission-postgres = "Serve managed admission for one PostgreSQL warm pool claimant";
            hydra-postgres-promote = "Promote a configured PostgreSQL authority to its direct standby";
            hydra-trigger-registry = "Serve a configured jobset trigger registry over native gRPC";
            hydra-direct-gateway = "Serve local jobset observations and manage an optional direct attempt archive";
            hydra-local-direct = "Run the local Hydra site with direct evaluation and realization";
            hydra-local-web = "Run the local Hydra site and gateway from a deployment file";
            hydra = "Run Hydra's local web, evaluator, and realization services";
            hydra-init-evaluator-comparison = "Initialize a private scheduled comparison with two evaluator journals";
            hydra-evaluator-worker = "Serve configured Iets evaluation profiles over gRPC";
            hydra-realization-worker = "Serve scoped realization authority over gRPC";
            hydra-web = "Run Hydra's Lean jobset backend and local web interface";
            hydra-build-ingress = "Serve a local gRPC endpoint for submitting and observing configured builds";
          };
          linuxApps = {
            hydra-managed-warm-worker-postgres = "Serve one managed warm realization worker against PostgreSQL";
            hydra-managed-warm-worker-postgres-local = "Serve one managed warm realization worker with a local Linux process join";
            hydra-managed-warm-worker-postgres-pod = "Serve one Pod UID as a managed warm realization worker";
            hydra-phase-collect = "Collect a managed build profile, serve a Linux unit baseline or relay readings";
            hydra-realization-worker-grpc-store = "Serve realization with an optional grpc:// Nix store";
            hydra-web-grpc-store = "Run Hydra's web interface with optional grpc:// Nix stores";
          };
        in
        {
          default = apps.${system}.hydra;
        }
        // mkApps commonApps
        // pkgs.lib.optionalAttrs (builtins.elem system linuxSystems) (mkApps linuxApps)
      );

      devShells = forEachSystem (
        system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          inherit (leanFor.${system}) leanToolchain workspace;
          leanBeamToolchain = packages.${system}.hydra-lean-beam;
          leanBeamSelection = pkgs.runCommand "hydra-beam-toolchain-selection" { } ''
            mkdir -p "$out/toolchains"
            ln -s ${leanBeamToolchain} "$out/toolchains/leanprover--lean4---v${leanToolchain.version}"
          '';
          sqlFfiArchive =
            pkgs.runCommand "hydra-sql-ffi-static"
              {
                nativeBuildInputs = [ pkgs.stdenv.cc ];
                buildInputs = [
                  leanToolchain
                  pkgs.postgresql.dev
                  pkgs.sqlite.dev
                ];
              }
              ''
                mkdir -p "$out/lib"
                $CC -fPIC -O2 -I"${leanToolchain}/include" -I"${pkgs.lib.getDev pkgs.postgresql}/include" \
                  -c ${./packages/substrates/sql/implementations/postgres-ffi/c/postgres_ffi.c} \
                  -o postgres_ffi.o
                $AR rcs "$out/lib/libhydra_pg_ffi.a" postgres_ffi.o
                $CC -fPIC -O2 -I"${leanToolchain}/include" -I"${pkgs.lib.getDev pkgs.sqlite}/include" \
                  -c ${./packages/substrates/sql/implementations/sqlite-ffi/c/sqlite_ffi.c} \
                  -o sqlite_ffi.o
                $AR rcs "$out/lib/libhydra_sqlite_ffi.a" sqlite_ffi.o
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
              # Later patches can replace earlier context (Proto/Wire.lean).
              # Check each applied run as a single stream, longest prefix first.
              apply_stack() {
                local dir=$1 n
                shift
                local -a missing=()
                while (($#)); do
                  for ((n=$#; n>0; n--)); do
                    if cat "''${@:1:n}" | git -C "$dir" apply --reverse --check 2>/dev/null; then break; fi
                  done
                  if ((n == 0)); then missing+=("$1"); n=1; fi
                  shift "$n"
                done
                if ((''${#missing[@]})); then cat "''${missing[@]}" | git -C "$dir" apply; fi
              }
              apply_stack .lake/packages/lean-grpc \
                ${./packaging/patches/lean-grpc-compression-pipes.patch} \
                ${./packaging/patches/lean-grpc-finished-body.patch} \
                ${./packaging/patches/lean-grpc-unary-encodings.patch} \
                ${./packaging/patches/lean-grpc-module-system.patch} \
                ${./packaging/patches/lean-grpc-total-decode.patch}
              apply_stack .lake/packages/VersoBlueprint \
                ${./packaging/patches/verso-blueprint-local-graph.patch} \
                ${./packaging/patches/verso-blueprint-build-metadata.patch} \
                ${./packaging/patches/verso-blueprint-v437-html.patch}
            '';
          };
        in
        {
          lean = pkgs.mkShell {
            # Plain Lake builds do not add library roots to Lean's source
            # search path. Blueprint resolves declarations at elaboration.
            LEAN_SRC_PATH = pkgs.lib.concatMapStringsSep ":" (pkg: pkg.path) workspace.libraries;
            HYDRA_GRAPH_ASSETS = import ./docs/manual/graph-assets.nix { inherit pkgs; };
            packages = [
              leanBeamToolchain
              prepareLean
              pkgs.git
              pkgs.curl
              pkgs.jq
              pkgs.python3
              pkgs.nodejs
              pkgs.pkg-config
            ];
            buildInputs = [
              pkgs.openssl
              pkgs.sqlite
              pkgs.postgresql.dev
              pkgs.postgresql.lib
            ];
            # Beam finds the compiler named in lean-toolchain using this layout.
            ELAN_HOME = leanBeamSelection;
            LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
            # Search the same OpenSSL used for the gRPC headers before the
            # toolchain's bundled libraries. Load only the libraries in use.
            NIX_CFLAGS_LINK = "-L${sqlFfiArchive}/lib -L${pkgs.lib.getLib pkgs.openssl}/lib -L${pkgs.lib.getLib pkgs.sqlite}/lib -L${pkgs.lib.getLib pkgs.postgresql}/lib -Wl,-rpath,${pkgs.lib.getLib pkgs.openssl}/lib -Wl,-rpath,${pkgs.lib.getLib pkgs.postgresql}/lib -Wl,-rpath,${pkgs.lib.getLib pkgs.sqlite}/lib";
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
              hydra-static
              hydra
              hydra-notify
              hydra-evaluator-helpers
              hydra-tests
              hydra-manual
              hydra-perl-linters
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
            services.hydra-dev.settings = {
              base_uri = "http://hydra.example.org";
              notification_sender = "admin@hydra.example.org";
              use-substitutes = true;
            };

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
