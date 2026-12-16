{
  system,
  nixpkgs,
  iets,
  leanPrograms,
  inventory ? false,
  manifestInterpreter ? null,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  modes =
    if inventory then
      [ "mixed" ]
    else
      [
        "ordinary"
        "replacement"
      ];
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = if inventory then "hydra-sharded-inventory-gateway" else "hydra-sharded-jobset-gateway";

  nodes.machine = {
    virtualisation.memorySize = 2048;
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.settings.experimental-features = [ "nix-command" ];
  };

  testScript = ''
    import shlex
    from datetime import timedelta

    machine.start()
    machine.wait_for_unit("nix-daemon.socket")
    machine.succeed("install -d -m 700 /run/hydra-shards")
    command = [
        "${pkgs.coreutils}/bin/env", "TMPDIR=/run/hydra-shards",
        "${pkgs.python3}/bin/python3", "${../lean-tests/ShardedGateway.py}",
        "${pkgs.lib.getExe leanPrograms.hydra-web-gateway}", "${pkgs.lib.getExe leanPrograms.hydra-lean-evaluator}",
        "${pkgs.lib.getExe iets}", "${pkgs.sqlite.bin}/bin/sqlite3",
        "${pkgs.nix}/bin/nix", "${pkgs.nix}/bin/nix-store", "${pkgs.bash}/bin/bash", "${system}",
    ]
    for mode in ${builtins.toJSON modes}:
        machine.succeed(shlex.join(command + [mode]), timeout=timedelta(seconds=210))
  ''
  + pkgs.lib.optionalString (inventory && manifestInterpreter != null) ''
    with subtest("Check a direct controlled profile against its pre-Start stock manifest"):
        direct = [
            "${pkgs.coreutils}/bin/env", "TMPDIR=/run/hydra-shards",
            "${pkgs.python3}/bin/python3", "${../lean-tests/IetsControlledInventory.py}",
            "${pkgs.lib.getExe iets}", "${pkgs.sqlite.bin}/bin/sqlite3", "${pkgs.nix}/bin/nix-store",
            "--manifest-only", "${pkgs.lib.getExe manifestInterpreter}", "${../lean-tests/IetsContext.lean}",
        ]
        machine.succeed(shlex.join(direct), timeout=timedelta(seconds=300))
  '';
}
