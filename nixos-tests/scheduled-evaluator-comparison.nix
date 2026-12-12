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
  overlap ? false,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  builder = import ./kubernetes/managed-builder.nix { inherit pkgs worker; };
  state = "/var/lib/hydra-comparison";
  gateDirectory = "${state}/gate";
  snapshots = import ./scheduled-evaluator-inputs.nix {
    inherit pkgs;
    gateDirectory = if overlap then gateDirectory else null;
  };
  logProducer =
    name: executable:
    pkgs.writeShellScript "scheduled-${name}" ''
      set -eu
      printf '%s %s\n' ${name} "$*" >> ${state}/producers
      ${lib.optionalString (!overlap) ''
        # Both paths must already exist on entry. Stop HTTP before exec.
        test -f "''${!#}"
        test -f "$(<${state}/payload)"
        IFS= read -r -t 90 decision <> ${state}/start
        test "$decision" = start
      ''}
      exec ${executable} "$@"
    '';
  tools = {
    inherit state system;
    overlap = if overlap then "yes" else "no";
    iets = toString (logProducer "iets" (lib.getExe iets));
    alternate = toString (logProducer "nix-eval-jobs" "${nix-eval-jobs}/bin/nix-eval-jobs");
    sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
    curl = lib.getExe pkgs.curl;
    scheduler = "${leanRuntime}/bin/hydra-scheduler";
  }
  // lib.optionalAttrs overlap {
    inherit gateDirectory;
    python = "${pkgs.python3}/bin/python3";
    gateScript = "${./lease-gate.py}";
  }
  // lib.optionalAttrs (!overlap) {
    lean = "${leanRuntime.lean}/bin/hydra-lean";
    stage = "${./scheduled-evaluator-stage.lean}";
  };
  node = {
    imports = [ builder.node ];
    # Iets reserves a virtual arena larger than the guest RAM.
    boot.kernel.sysctl = {
      "vm.overcommit_memory" = 1;
    }
    // lib.optionalAttrs overlap {
      # Allow the helper's 180s deadline to expire before the kernel breaks a lease.
      "fs.lease-break-time" = 240;
    };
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
  name = "hydra-scheduled-evaluator-comparison" + lib.optionalString overlap "-overlap";
  nodes = {
    primary = node;
    alternate = node;
  }
  // lib.optionalAttrs (!overlap) {
    inputcache = {
      virtualisation.writableStore = true;
      nix.package = pkgs.nix;
      nix.settings.experimental-features = [ "nix-command" ];
      environment.etc = lib.mapAttrs' (
        rev: path: lib.nameValuePair "comparison/${rev}.nix" { source = path; }
      ) snapshots;
      networking.firewall.allowedTCPPorts = [ 8000 ];
      systemd.services.comparison-inputs.serviceConfig.ExecStart =
        "${lib.getExe pkgs.python3} -m http.server 8000 --bind 0.0.0.0 --directory /var/cache/comparison";
    };
  };
  testScript =
    builtins.readFile ./kubernetes/managed-builder.py
    + ''
      tools = ${builtins.toJSON tools}
      builder = ${builtins.toJSON builder.settings}
      start_all()
    ''
    + builtins.readFile ./scheduled-evaluator-stage.py
    + (
      if overlap then
        ''
          staging = None
          snapshots = ${builtins.toJSON (builtins.mapAttrs (_: toString) snapshots)}
        ''
      else
        ''
          staging = InputStaging(inputcache)
          snapshots = staging.snapshots
        ''
    )
    + builtins.readFile ./scheduled-evaluator-comparison.py;
}
