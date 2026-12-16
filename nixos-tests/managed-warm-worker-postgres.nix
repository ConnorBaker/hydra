{
  system,
  nixpkgs,
  leanRuntime,
  managedWorker,
  detachedWorker,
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
  config = pkgs.writeText "managed-warm-stock-config.json" (
    builtins.toJSON (host.settings // { connectHost = "127.0.0.1"; })
  );
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-managed-warm-worker-stock";

  nodes.machine = host.node;

  testScript = ''
    import json
    import shlex
    from datetime import timedelta

    machine.start()
    machine.wait_for_unit("postgresql-setup.service")
    machine.succeed("systemctl start ${host.prepareUnit}")

    drv = machine.succeed("${pkgs.nix}/bin/nix-instantiate --store local ${host.job}").strip()
    out = machine.succeed(
        f"${pkgs.nix}/bin/nix-store --store local --query --outputs {shlex.quote(drv)}"
    ).strip()
    settings = json.loads(machine.succeed("cat ${config}"))
    settings.update(derivation=drv, output=out)
    config_file = "${host.settings.directory}/stock.json"
    machine.succeed(f"printf '%s\n' {shlex.quote(json.dumps(settings))} > {shlex.quote(config_file)}")
    machine.succeed(f"${host.driver} stock {shlex.quote(config_file)}", timeout=timedelta(seconds=150))
  '';
}
