{
  hydra,
  system ? "x86_64-linux",
}:
let
  pkgs = hydra.inputs.nixpkgs.legacyPackages.${system};
  postgres = pkgs.postgresql;
  virtualIP = "192.168.1.200";
  generator = pkgs.python3.withPackages (p: [ p.grpcio-tools ]);
  python = pkgs.python3.withPackages (p: [
    p.grpcio
    p.protobuf
  ]);
  probe = pkgs.runCommand "hydra-ha-client" { nativeBuildInputs = [ generator ]; } ''
    mkdir -p "$out"
    cp ${../../packages/control/registry/implementations/grpc/HydraRegistryRpc/JobsetRunRegistry/registry.proto} registry.proto
    python -m grpc_tools.protoc --proto_path=. --python_out="$out" --grpc_python_out="$out" registry.proto
    cp ${./client.py} "$out/client.py"
  '';
  hold = pkgs.writeShellScript "hold-registration" ''
    set -eu
    reply=$(${postgres}/bin/psql "$@")
    case "$reply" in
      accepted:*)
        printf '%s\n' "$reply" > /run/hydra-registry/committed
        exec ${pkgs.coreutils}/bin/sleep 120 ;;
    esac
    printf '%s\n' "$reply"
  '';
in
pkgs.testers.runNixOSTest (
  { nodes, ... }:
  let
    fleet = import ./. {
      inherit hydra virtualIP;
      interface = "eth1";
      authority = "shared-trigger-history";
      primary = nodes.primary.networking.primaryIPAddress;
      standby = nodes.standby.networking.primaryIPAddress;
      first = nodes.first.networking.primaryIPAddress;
      second = nodes.second.networking.primaryIPAddress;
    };
    host = role: {
      imports = [ fleet.${role} ];
      virtualisation.memorySize = 1024;
      boot.kernel.sysctl."vm.overcommit_memory" = 1;
    };
  in
  {
    name = "hydra-nixos-ha";
    nodes = {
      primary = host "primary";
      standby = host "standby";
      first = host "first" // {
        services.hydra-ha.psql = hold;
      };
      second = host "second";
      caller = { };
    };
    testScript = ''
      import shlex
      from datetime import timedelta

      client = "${python}/bin/python ${probe}/client.py"
      rpc = f"{client} ${virtualIP}:50081"
      witness = f"{client} ${nodes.second.networking.primaryIPAddress}:50081"
      owns = "ip -4 addr show dev eth1 | grep -F 'inet ${virtualIP}/32 '"
      timeout = timedelta(seconds=60)

      def sql(statement):
          return shlex.join(["runuser", "-u", "postgres", "--", "${postgres}/bin/psql",
                             "-XAtq", "-v", "ON_ERROR_STOP=1", "-c", statement])

      def until(machine, statement):
          machine.wait_until_succeeds(f'test "$({sql(statement)})" = t', timeout=timeout)

      start_all()
      with subtest("Seed one synchronous standby and wait for the preferred RPC host"):
          primary.wait_for_unit("multi-user.target")
          primary.succeed("touch /run/hydra-primary-enabled; systemctl start postgresql.target")
          primary.wait_for_unit("postgresql-setup.service")
          standby.wait_for_unit("multi-user.target")
          standby.succeed("systemctl start hydra-seed-standby.service", "systemctl start postgresql.target")
          until(primary, "SELECT EXISTS (SELECT FROM pg_stat_replication WHERE "
                "application_name='hydra_standby' AND state='streaming' AND sync_state='sync')")
          for edge in (first, second):
              edge.wait_until_succeeds("systemctl is-active --quiet keepalived.service", timeout=timeout)
              edge.wait_for_open_port(50080, timeout=timeout)
          first.wait_until_succeeds(owns, timeout=timeout)
          second.wait_until_fails(owns, timeout=timeout)
          caller.wait_until_succeeds(f"{rpc} ready original", timeout=timeout)

      with subtest("Lose the ingress host between commit and response"):
          caller.succeed(f"systemd-run --unit=register {rpc} lose original")
          first.wait_until_succeeds("test -s /run/hydra-registry/committed", timeout=timeout)
          # The first listener is still blocked on the intentionally held reply.
          caller.succeed(f"{witness} save original")
          caller.fail("test -e /run/lost-reply")
          first.crash()
          second.wait_until_succeeds(owns, timeout=timeout)
          caller.wait_until_succeeds("test -e /run/lost-reply", timeout=timeout)
          caller.wait_until_succeeds(f"{rpc} replay original", timeout=timeout)
          caller.succeed(f"{rpc} fresh ingress")

      with subtest("Delivery of WAL alone does not license promotion"):
          promote = "systemctl start hydra-promote-standby.service"
          standby.fail(promote)
          until(standby, "SELECT pg_is_in_recovery()")
          standby.succeed(sql("SELECT pg_wal_replay_pause()"))
          until(standby, "SELECT pg_get_wal_replay_pause_state() = 'paused'")
          caller.succeed(f"{rpc} fresh protected")
          second.succeed("systemctl stop hydra-registry.service")
          second.wait_until_fails(owns, timeout=timeout)
          identity = primary.succeed(sql("SELECT system_identifier FROM pg_control_system()")).strip()
          cutoff = primary.succeed(sql("SELECT pg_current_wal_flush_lsn()")).strip()
          until(standby, f"SELECT pg_last_wal_receive_lsn() >= '{cutoff}' AND pg_last_wal_replay_lsn() < '{cutoff}'")
          primary.crash()
          standby.succeed(f"printf 'CLUSTER=%s\\nCUTOFF=%s\\n' {identity} {cutoff} > /run/hydra-primary-fenced")
          standby.fail(promote)
          until(standby, "SELECT pg_is_in_recovery()")
          caller.succeed(f"{rpc} unavailable protected")
          standby.succeed(sql("SELECT pg_wal_replay_resume()"))
          until(standby, f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}' AND pg_is_in_recovery()")
          standby.succeed(promote)
          until(standby, "SELECT NOT pg_is_in_recovery()")

      with subtest("Retired primary returns without authority"):
          primary.start()
          primary.wait_for_unit("multi-user.target")
          primary.fail("test -e /run/hydra-primary-enabled")
          primary.succeed("systemctl start postgresql.service")
          primary.fail("systemctl is-active --quiet postgresql.service")
          second.fail("${postgres}/bin/pg_isready -h ${nodes.primary.networking.primaryIPAddress}")
          second.succeed("systemctl start hydra-registry.service")
          second.wait_until_succeeds(owns, timeout=timeout)
          caller.wait_until_succeeds(f"{rpc} replay protected", timeout=timeout)
          for name in ("original", "ingress"):
              caller.succeed(f"{rpc} replay {name}")
          caller.succeed(f"{rpc} fresh promoted")
    '';
  }
)
