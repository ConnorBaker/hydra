{
  system,
  nixpkgs,
  leanRuntime,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [ "kube1" ];
  };
  postgres = pkgs.postgresql_17;
  profile = pkgs.writeText "scaler-service.conf" ''
    [fixture]
    host=/run/postgresql
    dbname=warm
    user=warm
  '';
  lean = lib.getExe (leanRuntime.interpreterFor [ "lean-tests/ManagedWarmScaleFence.lean" ]);
  ledger = pkgs.writeShellScript "scaler-ledger" ''
    exec ${lean} -DwarningAsError=true --run ${../lean-tests/ManagedWarmScaleFence.lean} \
      ${postgres}/bin/psql ${profile} "$@"
  '';
  scaler = pkgs.callPackage leanRuntime.programs.hydra-managed-warm-scaler-postgres.wrap { };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-kubernetes-managed-warm-scaler";
  nodes.kube1 = {
    imports = [ cluster.nodes.kube1 ];
    services.postgresql = {
      enable = true;
      package = postgres;
      ensureDatabases = [ "warm" ];
      ensureUsers = [
        {
          name = "warm";
          ensureDBOwnership = true;
        }
      ];
      authentication = lib.mkForce ''
        local warm warm trust
        local all all peer
      '';
    };
  };
  testScript =
    { nodes, ... }:
    let
      k3s = "${nodes.kube1.services.k3s.package}/bin/k3s";
      # Delay calls at the client boundary. The driver replays the exact
      # contraction. The successor sends its own unmodified owner patches.
      delayed = pkgs.writeShellScript "pause-scaler-k3s" ''
        set -euo pipefail
        if [[ "$7" = patch ]]; then
          body="''${11}"
          if [[ "$body" = *'"replicas":0'* ]]; then
            printf '%s\0' "$@" | ${pkgs.coreutils}/bin/base64 -w0 > /run/zero.pending
            ${pkgs.coreutils}/bin/mv /run/zero.pending /run/zero.args
            exec ${pkgs.coreutils}/bin/sleep 300
          fi
          if [[ "$body" = *'"hydra.io/scaler-owner":"3"'* ]]; then
            marker="/run/''${8#deployment/}"
            echo "$body" > "$marker.pending"
            ${pkgs.coreutils}/bin/mv "$marker.pending" "$marker.patch"
            for ((n=0; n<3000; n++)); do
              if test -e "$marker.release"; then exec ${k3s} "$@"; fi
              ${pkgs.coreutils}/bin/sleep 0.1
            done
            exit 1
          fi
        fi
        exec ${k3s} "$@"
      '';
    in
    cluster.setup
    + ''
      tools: dict = ${
        builtins.toJSON {
          inherit ledger delayed k3s;
          scaler = lib.getExe scaler;
        }
      }
    ''
    + builtins.readFile ./kubernetes-managed-warm-scaler.py;
}
