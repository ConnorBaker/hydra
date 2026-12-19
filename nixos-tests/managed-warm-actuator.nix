{
  system,
  nixpkgs,
  leanRuntime,
  managedWorker,
  detachedWorker,
  lifecycle ? false,
  leased ? false,
}:

assert leased -> lifecycle;
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  host = import ./managed-warm-worker/host.nix (
    {
      inherit
        pkgs
        leanRuntime
        managedWorker
        detachedWorker
        ;
    }
    // lib.optionalAttrs lifecycle { releaseTimeout = 180; }
  );
  interpreter = lib.getExe (
    leanRuntime.interpreterFor [
      "lean-tests/control/ManagedWarmActuator.lean"
      "lean-tests/control/ManagedWarmActuatorInstall.lean"
    ]
  );
  run =
    file:
    pkgs.writeShellScript "worker-actuator-client" ''
      exec ${interpreter} -DwarningAsError=true --run ${file} "$@"
    '';
  client = run ../lean-tests/control/ManagedWarmActuator.lean;
  install = run ../lean-tests/control/ManagedWarmActuatorInstall.lean;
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
    installation = if leased then lib.concatStrings (lib.replicate 64 "b") else "stock-installation-1";
    journal = "${state}/journal";
    claimant = "19";
    systemctl = manager;
  };
  probe = pkgs.writeShellScript "managed-host-probe" ''
    set -eu
    if test -f "${state}/wrong-pid"; then
      echo 'LISTEN 0 128 0.0.0.0:${toString config.port} 0.0.0.0:* users:(("other",pid=0,fd=3))'
      exit 0
    fi
    if test -f "${state}/pause-probe"; then
      echo probing > "${state}/probing"
      for ((n=0; n<600; ++n)); do
        test -e "${state}/pause-probe" || exit 1
        ${pkgs.coreutils}/bin/sleep 0.1
      done
      exit 1
    fi
    exec ${pkgs.iproute2}/bin/ss "$@"
  '';
  scheduler = pkgs.callPackage leanRuntime.programs.hydra-scheduler-postgres.wrap { };
  settings =
    if lifecycle then
      {
        inherit (host) driver job prepareUnit;
        inherit state;
        scheduler = lib.getExe scheduler;
        mode = if leased then "leased" else "lifecycle";
        stock = host.settings // {
          connectHost = "127.0.0.1";
          ss = probe;
          actuator = config;
        };
        instantiate = "${pkgs.nix}/bin/nix-instantiate";
      }
    else
      {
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
  name =
    if leased then
      "hydra-managed-warm-lease"
    else if lifecycle then
      "hydra-managed-warm-lifecycle"
    else
      "hydra-managed-warm-actuator";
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
  + builtins.readFile (if lifecycle then ./managed-warm-lifecycle.py else ./managed-warm-actuator.py);
}
