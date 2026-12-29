let
  # Hold the locked inputs fixed across all variants.
  root = builtins.toPath (builtins.getEnv "CASES");
  inputs = (builtins.getFlake ("path:" + toString root + "/base")).inputs;
  system = "x86_64-linux";
  packages = [
    "hydra-build-ingress"
    "hydra-run"
    "hydra-scheduler"
    "hydra-phase-forecast"
    "hydra-phase-collect"
    "hydra-init-evaluator-comparison"
    "hydra-scheduler-highs"
    "hydra-evaluation-reconciler-postgres"
    "hydra-publication-archive"
    "hydra-managed-warm-scaler-postgres"
    "hydra-managed-warm-setup-postgres"
    "hydra-fleet-initialize"
    "hydra-fleet-observe"
    "hydra-managed-warm-issuer-postgres"
    "hydra-scheduler-postgres"
    "hydra-managed-admission-postgres"
    "hydra-managed-warm-executor"
    "hydra-managed-warm-worker-postgres"
    "hydra-managed-warm-worker-postgres-local"
    "hydra-local-build-manager"
    "hydra-local"
    "hydra-local-web"
    "hydra-local-direct"
    "hydra-direct-gateway"
    "hydra-web"
    "hydra-web-grpc-store"
    "hydra-evaluator-worker"
    "hydra-realization-worker"
    "hydra-realization-worker-grpc-store"
    "hydra-postgres-promote"
    "hydra-trigger-registry"
    "hydra-trigger-registry-sqlite"
    "hydra-trigger-registry-postgres"
    "hydra-init-two-hosts"
    "hydra-headless-example"
    "hydra-cpu-arbitration"
    "hydra-cpu-policy"
    "hydra-nar-transfer"
    "tribuchet-transfer-benchmark"
    "tribuchet-transfer-probe"
    "hydra-server"
    "hydra-gateway-server"
    "hydra-perl"
    "hydra-notify"
    "hydra-evaluator-helpers"
    "hydra-design-manual"
    "hydra-ws"
    "hydra-builder"
    "hydra-evaluator"
    "hydra-ad-hoc"
    "hydra-queue-runner"
  ];
  probe =
    name: metadata:
    let
      path = root + "/${name}";
      self =
        (import (path + "/flake.nix")).outputs (inputs // { inherit self; })
        // {
          outPath = path;
        }
        // metadata;
      pkgs = self.packages.${system};
      rt = pkgs.hydra-lean-runtime;
      components = rt.components;
      raw = builtins.mapAttrs (
        name: p:
        assert (rt.programs ? ${name}) == (pkgs ? "${name}-unwrapped");
        assert !(rt.programs ? ${name}) || rt.programs.${name}.outPath == p.outPath;
        assert !(rt.verifiers ? ${name}) || rt.verifiers.${name}.outPath == p.outPath;
        assert !(rt.programs ? ${name}) || pkgs."${name}-unwrapped".outPath == p.outPath;
        assert
          p.meta.outputsToInstall == [ "out" ] && p.outPath == p.out.outPath && p.meta.mainProgram == name;
        p.drvPath
      ) components;
      outputs = builtins.mapAttrs (_: p: p.outPath) components;
      wrapped =
        builtins.listToAttrs (
          map (name: {
            inherit name;
            value = pkgs.${name}.drvPath;
          }) packages
        )
        // {
          # The hydra app launches hydra-local. The hydra package includes admin tools.
          hydra-admin = pkgs.hydra.drvPath;
          cpu-policy-test = self.checks.${system}.cpu-policy.drvPath;
          cpu-arbitration-test = self.checks.${system}.cpu-arbitration.drvPath;
          nar-transfer-test = self.checks.${system}.nar-transfer.drvPath;
        };
      apps = builtins.mapAttrs (
        name: app:
        let
          package = if name == "default" || name == "hydra" then pkgs.hydra-local else pkgs.${name};
        in
        assert app.program == inputs.nixpkgs.lib.getExe package;
        app.program
      ) self.apps.${system};
    in
    {
      profiles = {
        programs = builtins.attrNames rt.programs;
        verifiers = builtins.attrNames rt.verifiers;
      };
      inherit
        raw
        outputs
        wrapped
        apps
        ;
    }
    //
      inputs.nixpkgs.lib.optionalAttrs
        (
          metadata == { }
          && builtins.elem name [
            "base"
            "hydra-check-nix-store"
            "verifier-options"
          ]
        )
        {
          laws = {
            check = self.checks.${system}.lean-laws.drvPath;
            library = rt.productionLibrary.drvPath;
            farm = rt.production.drvPath;
          };
        }
    // inputs.nixpkgs.lib.optionalAttrs (metadata == { } && name == "base") {
      # Clients must get the same build regardless of request order or repetition.
      clients =
        let
          delivery = "HydraDeliveryApi.NamedDelivery.Core";
          directory = "HydraDirectoryApi.ExecutorDirectory.Observation";
          client = modules: self.lib.mkLeanInterface { inherit system modules; };
          modules = [
            delivery
            directory
          ];
          pure = client modules;
          reversed = client (inputs.nixpkgs.lib.reverseList modules);
          repeated = client (modules ++ modules);
          transport = [ "HydraDeliveryRpc.NamedDelivery.Grpc" ];
          rpc = client transport;
        in
        assert pure.roots == modules;
        assert builtins.all (p: p.roots == modules && p.drvPath == pure.drvPath) [
          reversed
          repeated
        ];
        assert rpc.roots == transport;
        assert inputs.nixpkgs.lib.assertMsg (
          pure.buildInputs == [ ] && map toString pure.nativeBuildInputs == [ (toString pure.leanToolchain) ]
        ) "Unexpected build input in pure Lean client";
        builtins.mapAttrs (_: p: { inherit (p) roots drvPath; }) { inherit pure rpc; };
      standalone = builtins.mapAttrs (
        name: p:
        let
          # Different store paths can still compete for the same SONAME.
          linked = map builtins.baseNameOf p.linked;
        in
        assert inputs.nixpkgs.lib.assertMsg (
          inputs.nixpkgs.lib.allUnique linked
          && !(
            builtins.elem "libhydra-lean-batteries.so" linked && builtins.elem "libhydra-lean-mathlib.so" linked
          )
          && !(builtins.elem "libhydra-lean-cli.so" linked && builtins.elem "libhydra-lean-mathlib.so" linked)
        ) "Duplicate native Lean provider in ${name}";
        p.drvPath
      ) rt.libraries;
      # Check the selected source trees against actual derivation inputs.
      libraries = builtins.mapAttrs (
        _: p: builtins.mapAttrs (_: dep: dep.drvPath) p.libraries
      ) components;
    };
in
builtins.mapAttrs (name: _: probe name { }) (builtins.readDir root)
// {
  # Only the admin wrapper displays the checkout revision.
  revision = probe "base" {
    shortRev = "40a0bb1";
    lastModifiedDate = "20260101120000";
  };
}
