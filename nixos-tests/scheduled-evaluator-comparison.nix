# Each provider gets its own writable store. Within a guest evaluation and
# realization share it, so neither direct producer needs a cache publisher.
{
  system,
  nixpkgs,
  leanRuntime,
  web,
  evaluator,
  worker,
  iets,
  nix-eval-jobs,
  snapshots,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  builder = import ./kubernetes/managed-builder.nix { inherit pkgs worker; };
  state = "/var/lib/hydra-comparison";
  logProducer =
    name: executable:
    pkgs.writeShellScript "scheduled-${name}" ''
      set -eu
      printf '%s %s\n' ${name} "$*" >> ${state}/producers
      exec ${executable} "$@"
    '';
  tools = {
    inherit state system;
    iets = toString (logProducer "iets" (lib.getExe iets));
    alternate = toString (logProducer "nix-eval-jobs" "${nix-eval-jobs}/bin/nix-eval-jobs");
    sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
    curl = lib.getExe pkgs.curl;
    scheduler = "${leanRuntime}/bin/hydra-scheduler";
  };
  node = {
    imports = [ builder.node ];
    # Iets reserves a virtual arena larger than the guest RAM.
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    virtualisation.memorySize = 3072;
    systemd.services.comparison-evaluator = {
      environment = {
        IETS_CACHE = "false";
        IETS_NIX_FALLBACK = "never";
      };
      serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe evaluator} ${state}/evaluator.json 127.0.0.1:50060";
      };
    };
    systemd.services.comparison-web = {
      environment.HYDRA_WEB_STATE_DIR = state;
      serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe web} ${state}/gateway.json 3000 8089";
      };
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-scheduled-evaluator-comparison";
  nodes = {
    primary = node;
    alternate = node;
  };
  testScript =
    builtins.readFile ./kubernetes/managed-builder.py
    + ''
      tools = ${builtins.toJSON tools}
      snapshots = ${builtins.toJSON (builtins.mapAttrs (_: toString) snapshots)}
      builder = ${builtins.toJSON builder.settings}
    ''
    + builtins.readFile ./scheduled-evaluator-comparison.py;
}
