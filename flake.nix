{
  description = "A Nix-based continuous build system";

  inputs.nixpkgs.url = "https://channels.nixos.org/nixos-26.11/nixexprs.tar.xz";

  inputs.iets.url = "github:numtide/iets/1e5aae36bbc046f0d4086df95aea6ef60da50c3a";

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
          rawSrc = self;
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
          inherit nixpkgs nixosModules;
          forEachSystem = forEachLinuxSystem;
          ietsFor = system: iets.packages.${system}.default;
          leanLibraryFor = system: packages.${system}.hydra-lean-runtime.lean;
          leanFixturesFor = system: packages.${system}.hydra-lean-runtime.fixtures;
          leanRuntimeFor = system: packages.${system}.hydra-lean-runtime;
          nixWithGrpcFor = system: packages.${system}.nix-with-grpc-store;
          nixGrpcDaemonFor = system: packages.${system}.nix-grpc-store-server;
          webFor = system: packages.${system}.hydra-web;
          realizationWorkerFor = system: packages.${system}.hydra-realization-worker;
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
          dbix-up-to-date = pkgs.callPackage ./packaging/check-dbix-up-to-date.nix {
            inherit (packages.${system}) hydra;
          };
          formatter = (treefmtEval system).config.build.check self;
          dependency-diagram = pkgs.callPackage ./packaging/check-dependency-diagram.nix {
            src = self;
          };
        }
        // (nixpkgs.lib.optionalAttrs (builtins.elem system linuxSystems) {
          completion-failover = hydraJobs.nixosTests.completion-failover.${system};
          completion-history = hydraJobs.nixosTests.completion-history.${system};
          evaluator-journal = hydraJobs.nixosTests.evaluator-journal.${system};
          evaluator-registration = hydraJobs.nixosTests.evaluator-registration.${system};
          evaluator-start = hydraJobs.nixosTests.evaluator-start.${system};
          install = hydraJobs.nixosTests.install.${system};
          iets-evaluator = hydraJobs.nixosTests.iets-evaluator.${system};
          jobset-distribution = hydraJobs.nixosTests.jobset-distribution.${system};
          jobset-gateway = hydraJobs.nixosTests.jobset-gateway.${system};
          lean-denotation = hydraJobs.nixosTests.lean-denotation.${system};
          lean-laws = import ./lean-tests {
            inherit pkgs;
            leanLibrary = packages.${system}.hydra-lean-runtime.lean;
          };
          nixpkgs-release-journal = hydraJobs.nixosTests.nixpkgs-release-journal.${system};
          realization-worker-grpc = hydraJobs.nixosTests.realization-worker-grpc.${system};
          remote-jobset-gateway = hydraJobs.nixosTests.remote-jobset-gateway.${system};
          reserved-grants = hydraJobs.nixosTests.reserved-grants.${system};
          scheduler-grpc = hydraJobs.nixosTests.scheduler-grpc.${system};
          validate-openapi = hydraJobs.nixosTests.validate-openapi.${system};
          worker-admission = hydraJobs.nixosTests.worker-admission.${system};
        })
      );

      packages = forEachSystem (
        system:
        let
          inherit (packageSetsForSystem.${system}) hydraComponents;
          pkgs = nixpkgs.legacyPackages.${system};
          leanToolchain = import ./packaging/lean-toolchain.nix { inherit pkgs; };
          leanRuntime = import ./packaging/lean-runtime.nix { inherit pkgs leanToolchain; };
          grpcNix = nix-grpc-store.lib.wrapNix pkgs pkgs.nix;
        in
        removeAttrs hydraComponents nonPackageAttrs
        // {
          default = hydraComponents.hydra-tests;
          hydra-design-manual = import ./packaging/lean-manual.nix {
            inherit pkgs leanToolchain leanRuntime;
          };
          hydra-lean-runtime = leanRuntime;
        }
        // nixpkgs.lib.optionalAttrs (builtins.elem system linuxSystems) {
          nix-with-grpc-store = grpcNix;
          nix-grpc-store-server = pkgs.callPackage (nix-grpc-store + "/nix/packages/nix-grpc-store.nix") {
            inherit (pkgs.nix.libs) nix-store nix-util;
            inherit (nix-grpc-store.packages.${system}) jwt-cpp;
            stdenv = pkgs.clangStdenv;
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
              export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
              export NIX_SSL_CERT_FILE="''${NIX_SSL_CERT_FILE:-${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt}"
              export IETS_NIX_FALLBACK="''${IETS_NIX_FALLBACK:-never}"
              exec ${leanRuntime}/bin/hydra-evaluator "$@"
            '';
          };
          hydra-realization-worker = pkgs.writeShellApplication {
            name = "hydra-realization-worker";
            inheritPath = false;
            text = ''
              export HYDRA_WORKER_NIX=${grpcNix}/bin/nix
              export HYDRA_WORKER_NIX_STORE=${grpcNix}/bin/nix-store
              export HYDRA_WORKER_SQLITE=${pkgs.sqlite}/bin/sqlite3
              export HYDRA_WORKER_PSQL=${pkgs.postgresql_17}/bin/psql
              export NIX_CONFIG="''${NIX_CONFIG:-}"$'\n'"extra-experimental-features = nix-command flakes"
              export NIX_SSL_CERT_FILE="''${NIX_SSL_CERT_FILE:-${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt}"
              exec ${leanRuntime}/bin/hydra-worker "$@"
            '';
          };
          hydra-web = import ./packaging/lean-web.nix {
            inherit pkgs leanRuntime;
            hydra = hydraComponents.hydra;
            iets = iets.packages.${system}.default;
            nixTools = grpcNix;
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
        {
          hydra-run = {
            type = "app";
            program = "${packages.${system}.hydra-lean-runtime}/bin/hydra-run";
            meta.description = "Run a Hydra Lean role";
          };
          hydra-scheduler = {
            type = "app";
            program = "${packages.${system}.hydra-lean-runtime}/bin/hydra-scheduler";
            meta.description = "Serve Hydra placement planning over gRPC";
          };
        }
        // nixpkgs.lib.optionalAttrs (builtins.elem system linuxSystems) {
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
        in
        {
          lean = pkgs.mkShell {
            packages = [
              leanToolchain
              pkgs.git
              pkgs.curl
              pkgs.python3
              pkgs.nodejs
              pkgs.pkg-config
            ];
            buildInputs = [ pkgs.openssl ];
            # Beam finds the compiler named in lean-toolchain using this layout.
            ELAN_HOME = leanBeamSelection;
            LEAN_CC = "${pkgs.stdenv.cc}/bin/cc";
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
