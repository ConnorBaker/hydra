{
  hydra,
  system ? "x86_64-linux",
  dcsLoss ? false,
}:
let
  pkgs = hydra.inputs.nixpkgs.legacyPackages.${system};
  generator = pkgs.python3.withPackages (p: [ p.grpcio-tools ]);
  python = pkgs.python3.withPackages (p: [
    p.grpcio
    p.protobuf
  ]);
  probe = pkgs.runCommand "hydra-auto-client" { nativeBuildInputs = [ generator ]; } ''
    mkdir -p "$out"
    cp ${../../../packages/registry/implementations/grpc/HydraRegistryRpc/JobsetRunRegistry/registry.proto} registry.proto
    python -m grpc_tools.protoc --proto_path=. --python_out="$out" --grpc_python_out="$out" registry.proto
    cp ${../client.py} "$out/client.py"
  '';
  hold = pkgs.writeShellScript "lose-registration-reply" ''
    set -eu
    reply=$(${pkgs.postgresql_17}/bin/psql "$@")
    case "$reply" in
      accepted:*)
        if test -e /run/hold-registration; then
          printf '%s\n' "$reply" > /run/hydra-registry/committed
          ${pkgs.coreutils}/bin/sleep 30
          exit 1
        fi ;;
    esac
    printf '%s\n' "$reply"
  '';
  stale = pkgs.writeShellScript "old-session" ''
    set -eu
    export PGAPPNAME=hydra_stale
    if ${pkgs.postgresql_17}/bin/psql -Xqw -v ON_ERROR_STOP=1 -h "$1" -U hydra_registry -d "dbname=hydra_registry tcp_user_timeout=5000" <<'SQL'
    BEGIN;
    CREATE TABLE public.uncommitted(n int);
    \! ${pkgs.coreutils}/bin/touch /run/session-ready; while ! test -e /run/commit; do ${pkgs.coreutils}/bin/sleep 0.2; done
    COMMIT;
    SQL
    then
      ${pkgs.coreutils}/bin/touch /run/unexpected-commit
    else
      ${pkgs.coreutils}/bin/touch /run/session-rejected
    fi
  '';
  virtualIP = "192.168.1.200";
in
pkgs.testers.runNixOSTest (
  { nodes, ... }:
  let
    fleet = import ./. {
      inherit hydra virtualIP;
      interface = "eth1";
      authority = "shared-trigger-history";
      db1 = nodes.db1.networking.primaryIPAddress;
      db2 = nodes.db2.networking.primaryIPAddress;
      db3 = nodes.db3.networking.primaryIPAddress;
      first = nodes.first.networking.primaryIPAddress;
      second = nodes.second.networking.primaryIPAddress;
      # Disposable credentials for these isolated guests only.
      environmentFiles = {
        PATRONI_REPLICATION_PASSWORD = pkgs.writeText "fixture-replication" "fixture-replication";
        PATRONI_SUPERUSER_PASSWORD = pkgs.writeText "fixture-postgres" "fixture-postgres";
      };
    };
    host = name: {
      imports = [ fleet.${name} ];
      virtualisation.memorySize = 1280;
      boot.kernel.sysctl."vm.overcommit_memory" = 1;
      environment.systemPackages = [
        pkgs.curl
        pkgs.jq
      ];
    };
  in
  {
    name = if dcsLoss then "hydra-nixos-ha-dcs-loss" else "hydra-nixos-ha-automatic";
    nodes = {
      db1 = host "db1";
      db2 = host "db2";
      db3 = host "db3";
      first = host "first" // {
        services.hydra-ha.psql = hold;
      };
      second = host "second";
      caller = { };
    };
    testScript = ''
      addresses = {
          "db1": "${nodes.db1.networking.primaryIPAddress}",
          "db2": "${nodes.db2.networking.primaryIPAddress}",
          "db3": "${nodes.db3.networking.primaryIPAddress}",
      }
      client = "${python}/bin/python ${probe}/client.py"
      rpc = f"{client} ${virtualIP}:50081"
      witness = f"{client} ${nodes.second.networking.primaryIPAddress}:50081"
      owns = "ip -4 addr show dev eth1 | grep -F 'inet ${virtualIP}/32 '"
      session = "${stale}"
      psql = "${pkgs.postgresql_17}/bin/psql"
      hook = "${nodes.db1.services.patroni.settings.postgresql.pre_promote}"
    ''
    + pkgs.lib.optionalString dcsLoss (
      ''
        etcdctl = "${pkgs.etcd}/bin/etcdctl"
        nft = "${pkgs.nftables}/bin/nft"
      ''
      + builtins.readFile ./dcs.py
    )
    + builtins.replaceStrings [ "@failure@" "# @interrupt@" "    # @exclusion@\n" "# @restore@" ] (
      if dcsLoss then
        [
          "Withdraw DCS contact while the old SQL endpoint stays reachable"
          "previous = lose_contact()"
          "    check_exclusion(previous)\n"
          "restore_contact(previous)"
        ]
      else
        [
          "Crash only the writer and leave promotion to Patroni"
          "dbs[leader].crash()"
          ""
          "dbs[leader].start()"
        ]
    ) (builtins.readFile ./test.py);
  }
)
