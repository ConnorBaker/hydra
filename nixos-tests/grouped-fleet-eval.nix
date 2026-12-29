# Evaluate the published host interface, not credentials, provisioning or a
# successful registration. The test hooks deliberately cannot authorize work.
{
  nixpkgs,
  system,
  nixosModules,
}:
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  installer = pkgs.writeShellApplication {
    name = "hydra-fleet-install";
    text = "exit 1";
  };
  evaluate =
    module:
    (nixpkgs.lib.nixosSystem {
      inherit system;
      modules = [
        module
        {
          boot.isContainer = true;
          system.stateVersion = "26.11";
        }
      ];
    }).config;
  worker = evaluate (
    import ../nixos-modules/grouped-fleet/example.nix {
      hydra = { inherit nixosModules; };
      inherit installer;
      plan = pkgs.writeShellScriptBin "hydra-fleet-plan" "exit 1";
    }
  );
  host =
    role: lane:
    evaluate {
      imports = [ nixosModules.grouped-fleet ];
      services.hydra-grouped-fleet = {
        enable = true;
        inherit role lane installer;
        inherit (worker.services.hydra-grouped-fleet) lanes staging endpoints;
        prepareCredentials = pkgs.writeShellScript "hydra-fleet-prepare" "exit 1";
      };
    };
  control = host "control" null;
  evaluator = host "evaluator" "b";
  valid = cfg: lib.all (a: a.assertion) cfg.assertions;
  restored =
    cfg: unit:
    let
      s = cfg.systemd.services;
    in
    lib.elem "hydra-fleet-config.service" s.${unit}.requires
    && lib.elem "hydra-fleet-config.service" s.${unit}.after
    && lib.elem "hydra-fleet-credentials.service" s.hydra-fleet-config.requires
    && lib.elem "hydra-fleet-credentials.service" s.hydra-fleet-config.after
    &&
      s.hydra-fleet-credentials.serviceConfig.ExecStart
      == toString cfg.services.hydra-grouped-fleet.prepareCredentials
    && s.hydra-fleet-config.serviceConfig.ExecStart == "${lib.getExe installer} restore config";
  activated =
    cfg:
    let
      boot = cfg.systemd.services.hydra-fleet-autostart;
    in
    boot.unitConfig.ConditionPathExists == "/var/lib/hydra-fleet-install/armed/host"
    && boot.serviceConfig.ExecStart == "${lib.getExe installer} autostart"
    && cfg.systemd.targets.hydra-fleet.wantedBy == [ ]
    && lib.any (p: (p.name or "") == "hydra-fleet-ready") cfg.environment.systemPackages;
  manager = worker.systemd.services.hydra-worker;
  poller =
    name:
    let
      s = control.systemd.services.${name};
    in
    restored control name
    && lib.hasInfix "/run/hydra-fleet/" s.serviceConfig.ExecStart
    && s.serviceConfig.KillMode == "mixed"
    && s.partOf == [ "hydra-fleet.target" ]
    &&
      s.serviceConfig.BindReadOnlyPaths
      == [ "/run/hydra-fleet/private/pg.conf:/run/hydra-fleet/pg.conf" ];
in
assert lib.all valid [
  control
  evaluator
  worker
];
assert !valid (host "control" "a");
assert !valid (host "evaluator" "missing");
assert activated control && activated evaluator;
assert lib.all poller [
  "hydra-reconcile-a"
  "hydra-reconcile-b"
  "hydra-scheduler"
];
assert control.systemd.timers.hydra-host-group.partOf == [ "hydra-fleet.target" ];
assert control.systemd.services.hydra-host-group.partOf == [ ];
assert lib.elem "hydra-planner.service" control.systemd.services.hydra-scheduler.requires;
assert lib.hasSuffix " 127.0.0.1:50080"
  control.systemd.services.hydra-planner.serviceConfig.ExecStart;
assert lib.hasSuffix " /run/hydra-fleet/gateway.json 8080"
  control.systemd.services.hydra-gateway.serviceConfig.ExecStart;
assert lib.hasSuffix " reconcile-managed-host-group /run/hydra-fleet/host-group.json --once"
  control.systemd.services.hydra-host-group.serviceConfig.ExecStart;
assert control.services.nginx.virtualHosts.staging.root == "/var/lib/staging";
assert restored evaluator "hydra-evaluator";
assert lib.hasSuffix "--serve-postgres /run/hydra-fleet/evaluator.json 0.0.0.0:20060"
  evaluator.systemd.services.hydra-evaluator.serviceConfig.ExecStart;
assert restored worker "hydra-worker";
assert
  !(worker.systemd.services ? hydra-fleet-autostart) && !(worker.systemd.targets ? hydra-fleet);
assert manager.wantedBy == [ ] && manager.serviceConfig.Restart == "no";
assert manager.serviceConfig.EnvironmentFile == "/run/hydra-fleet/trust";
assert lib.hasInfix "--init-managed-nix /var/lib/execution" manager.preStart;
assert lib.hasInfix "bind 127.0.0.1:18081" worker.services.haproxy.config;
assert lib.hasInfix ''export HYDRA_WORKER_INSTANCE="$INVOCATION_ID"'' manager.script;
pkgs.runCommand "check-hydra-grouped-fleet-eval" { } ''touch "$out"''
