{
  system,
  nixpkgs,
  leanRuntime,
  managedWorker,
  detachedWorker,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  host = import ./managed-warm-worker/host.nix {
    inherit
      pkgs
      leanRuntime
      managedWorker
      detachedWorker
      ;
  };
  interpreter = lib.getExe (
    leanRuntime.interpreterFor [
      "lean-tests/ManagedWarmActuator.lean"
      "lean-tests/ManagedWarmActuatorInstall.lean"
    ]
  );
  run =
    file:
    pkgs.writeShellScript "worker-actuator-client" ''
      exec ${interpreter} -DwarningAsError=true --run ${file} "$@"
    '';
  client = run ../lean-tests/ManagedWarmActuator.lean;
  install = run ../lean-tests/ManagedWarmActuatorInstall.lean;
  state = host.settings.directory;
  # Pause on either side of a real manager call. The caller and this
  # wrapper share a cgroup distinct from the managed worker.
  manager = pkgs.writeShellScript "worker-actuator-systemctl" ''
    set -eu
    if [ "$1" = show ]; then exec ${host.settings.systemctl} "$@"; fi
    cut() {
      if test -e "${state}/cut-$1"; then
        echo "$1" > "${state}/paused-$1"
        exec ${pkgs.coreutils}/bin/sleep 120
      fi
    }
    cut before
    echo "$*" >> ${state}/effects
    ${host.settings.systemctl} "$@"
    cut after
  '';
  config = host.settings // {
    installation = "stock-installation-1";
    journal = "${state}/journal";
    claimant = "19";
    systemctl = manager;
  };
  settings = {
    inherit
      client
      install
      state
      config
      ;
    inherit (host) prepareUnit;
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-managed-warm-actuator";
  nodes.machine = {
    imports = [ host.node ];
    systemd.services.actuator-sentinel.serviceConfig = {
      Type = "exec";
      ExecStart = "${pkgs.coreutils}/bin/sleep infinity";
    };
  };
  testScript = ''
    settings = ${builtins.toJSON settings}
  ''
  + builtins.readFile ./managed-warm-actuator.py;
}
