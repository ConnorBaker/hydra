let
  # Hold the locked inputs fixed across all variants.
  root = builtins.toPath (builtins.getEnv "CASES");
  inputs = (builtins.getFlake ("path:" + toString root + "/base")).inputs;
  system = "x86_64-linux";
  # A stale sharing hint must fail the check, without making individual builds depend on all hints.
  graph = builtins.fromJSON (builtins.readFile (root + "/base/packaging/lean-imports.json"));
  roles = import (root + "/base/packaging/lean-roles.nix");
  libraries = builtins.map (file: graph.${file}.module) (
    builtins.filter (file: builtins.match "lean/Hydra/.*" file != null) (builtins.attrNames graph)
  );
  known = name: builtins.elem name libraries || throw "Unknown Lean role module: ${name}";
  packages = [
    "hydra-run"
    "hydra-scheduler"
    "hydra-phase-forecast"
    "hydra-phase-collect"
    "hydra-init-evaluator-comparison"
    "hydra-scheduler-highs"
    "hydra-local"
    "hydra-local-web"
    "hydra-local-direct"
    "hydra-web"
    "hydra-web-grpc-store"
    "hydra-evaluator-worker"
    "hydra-realization-worker"
    "hydra-realization-worker-grpc-store"
    "hydra-postgres-promote"
    "hydra-trigger-registry"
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
          # GrpcRegistrations imports executable modules. A binary alone has the
          # same drvPath, so inspect the named outputs of both build commands.
          laws =
            let
              selected =
                package: output:
                let
                  context = builtins.getContext package.buildCommand;
                  uses =
                    _: p:
                    let
                      key = builtins.head (builtins.attrNames (builtins.getContext p.outPath));
                    in
                    builtins.elem output (context.${key}.outputs or [ ]);
                in
                builtins.attrNames (inputs.nixpkgs.lib.filterAttrs uses components);
            in
            {
              check = self.checks.${system}.lean-laws.drvPath;
              modules = selected rt.productionLibrary "modules";
              binaries = selected rt.production "out";
              library = rt.productionLibrary.drvPath;
              farm = rt.production.drvPath;
            };
        };
in
assert builtins.all known (builtins.concatLists (builtins.attrValues roles));
builtins.mapAttrs (name: _: probe name { }) (builtins.readDir root)
// {
  # Only the admin wrapper displays the checkout revision.
  revision = probe "base" {
    shortRev = "40a0bb1";
    lastModifiedDate = "20260101120000";
  };
}
