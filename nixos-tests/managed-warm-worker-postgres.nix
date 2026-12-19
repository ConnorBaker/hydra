{
  system,
  nixpkgs,
  leanRuntime,
  managedWorker,
  detachedWorker,
  scoped ? false,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  host = import ./managed-warm-worker/host.nix {
    inherit
      pkgs
      leanRuntime
      managedWorker
      detachedWorker
      ;
  };
  inherit (pkgs.lib) getExe optionalAttrs optionalString;
  unit = pkgs.lib.removeSuffix ".service" host.settings.unit;
  manager = pkgs.callPackage ../packages/substrates/nix/implementations/linux-process/package.nix { };
  locate = pkgs.writeShellScript "locate-scoped-sandbox" ''
    set -eu
    pid=$(${pkgs.systemd}/bin/systemctl show --property=MainPID --value ${host.settings.unit})
    exec ${pkgs.python3}/bin/python3 ${./managed-warm-worker/scoped.py} "$pid" "$1" \
      ${getExe leanRuntime.programs.hydra-managed-warm-worker-postgres} \
      ${getExe leanRuntime.programs.hydra-managed-warm-executor} \
      ${getExe manager} ${getExe leanRuntime.programs.hydra-managed-build} ${host.settings.nix}
  '';
  config = pkgs.writeText "managed-warm-stock-config.json" (
    builtins.toJSON (
      host.settings
      // {
        connectHost = "127.0.0.1";
      }
      // optionalAttrs scoped { locateFIFO = toString locate; }
    )
  );
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-managed-warm-worker-${optionalString scoped "local-"}stock";

  nodes.machine =
    if !scoped then
      host.node
    else
      {
        imports = [ host.node ];
        # Systemd supplies the supervisor invocation only. The packaged local
        # worker must run its executor and build without either host manager.
        systemd.services.${unit}.serviceConfig.InaccessiblePaths = [
          "${pkgs.systemd}/bin/systemd-run"
          "-/run/systemd/private"
          "-/run/dbus/system_bus_socket"
          "-/nix/var/nix/daemon-socket"
        ];
        nix.settings.build-users-group = "nixbld";
      };

  testScript = ''
    import json
    import shlex
    from datetime import timedelta

    machine.start()
    machine.wait_for_unit("postgresql-setup.service")
    ${optionalString scoped ''
      machine.succeed("systemctl stop nix-daemon.socket nix-daemon.service")
      machine.succeed("getent group nixbld")
      machine.fail("systemctl is-active --quiet nix-daemon.socket nix-daemon.service")
    ''}
    machine.succeed("systemctl start ${host.prepareUnit}")

    drv = machine.succeed("${pkgs.nix}/bin/nix-instantiate --store local ${host.job}").strip()
    out = machine.succeed(
        f"${pkgs.nix}/bin/nix-store --store local --query --outputs {shlex.quote(drv)}"
    ).strip()
    settings = json.loads(machine.succeed("cat ${config}"))
    settings.update(derivation=drv, output=out)
    config_file = "${host.settings.directory}/stock.json"
    machine.succeed(f"printf '%s\n' {shlex.quote(json.dumps(settings))} > {shlex.quote(config_file)}")
    machine.succeed(f"${host.driver} stock${optionalString scoped "-local"} {shlex.quote(config_file)}", timeout=timedelta(seconds=150))
  '';
}
