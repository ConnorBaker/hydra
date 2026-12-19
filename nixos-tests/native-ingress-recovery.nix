{
  system,
  nixpkgs,
  triggerRegistry,
  nspawn ? false,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  name = "hydra-native-ingress-recovery" + lib.optionalString nspawn "-container";
  guestType = if nspawn then "containers" else "nodes";
  virtualisation =
    memorySize: { vlans = [ 1 ]; } // lib.optionalAttrs (!nspawn) { inherit memorySize; };
  unit = "hydra-ingress-registry";
  # The nspawn driver can expose a cgroup path to both test guests.
  replacementUnit = unit + lib.optionalString nspawn "-replacement";
  listenerState = "/run/${unit}";
  clientState = "/run/${name}";
  database = "hydra_ingress";
  authority = "shared-trigger-history";
  listenerPort = 50080;
  ingressPort = 50081;
  postgres = pkgs.postgresql;
  serviceFile = pkgs.writeText "hydra-ingress-postgres.conf" ''
    [ingress]
    host=proxy
    dbname=${database}
    user=${database}
  '';
  cutAfterCommit = pkgs.writeShellScript "hydra-ingress-hold-committed-reply" ''
    set -eu
    output=$(${postgres}/bin/psql "$@")
    case "$output" in
      accepted:*)
        printf '%s\n' "$output" > ${listenerState}/committed
        exec ${pkgs.coreutils}/bin/sleep 120
        ;;
    esac
    printf '%s\n' "$output"
  '';
  listenerConfig =
    executable:
    pkgs.writeText "hydra-ingress-listener.json" (
      builtins.toJSON {
        inherit authority executable;
        backend = "postgres";
        postgres = {
          service = "ingress";
          inherit serviceFile;
        };
      }
    );
  listener = listenerUnit: executable: {
    virtualisation = virtualisation 768;
    boot.kernel.sysctl = lib.mkIf (!nspawn) { "vm.overcommit_memory" = 1; };
    networking.firewall.allowedTCPPorts = [ listenerPort ];
    systemd.services.${listenerUnit}.serviceConfig = {
      DynamicUser = true;
      LimitCORE = 0;
      RuntimeDirectory = listenerUnit;
      Type = "exec";
      ExecStart = "${lib.getExe triggerRegistry} ${listenerConfig executable} 0.0.0.0:${toString listenerPort}";
    };
  };
  runtime = pkgs.python3.withPackages (python: [
    python.grpcio
    python.protobuf
  ]);
  generator = pkgs.python3.withPackages (python: [ python.grpcio-tools ]);
  clientSource =
    pkgs.runCommand "hydra-native-ingress-client" { nativeBuildInputs = [ generator ]; }
      ''
        mkdir -p "$out"
        cp ${../packages/control/registry/implementations/grpc/HydraRegistryRpc/JobsetRunRegistry/registry.proto} registry.proto
        python -m grpc_tools.protoc --proto_path=. --python_out="$out" --grpc_python_out="$out" registry.proto
        cp ${./native-ingress-recovery.py} "$out/fixture.py"
      '';
  client = "${runtime}/bin/python ${clientSource}/fixture.py";
  endpoint = "127.0.0.1:${toString ingressPort}";
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;

  ${guestType} = {
    initial = listener unit cutAfterCommit;
    replacement = listener replacementUnit null;
    proxy =
      { nodes, containers, ... }:
      let
        peers = if nspawn then containers else nodes;
      in
      {
        virtualisation = virtualisation 1024;
        networking.firewall.allowedTCPPorts = [ 5432 ];
        services.postgresql = {
          enable = true;
          enableTCPIP = true;
          package = postgres;
          ensureDatabases = [ database ];
          ensureUsers = [
            {
              name = database;
              ensureDBOwnership = true;
            }
          ];
          authentication = lib.mkForce ''
            local all all peer
            host ${database} ${database} samenet trust
          '';
        };
        services.haproxy = {
          enable = true;
          config = ''
            defaults
              mode http
              timeout connect 2s
              timeout client 60s
              timeout server 60s
              retries 0
            frontend trigger_ingress
              bind 127.0.0.1:${toString ingressPort} proto h2
              default_backend trigger_listeners
            backend trigger_listeners
              server initial ${peers.initial.networking.primaryIPAddress}:${toString listenerPort} proto h2 check inter 200ms on-marked-down shutdown-sessions
              server replacement ${peers.replacement.networking.primaryIPAddress}:${toString listenerPort} proto h2 check inter 200ms backup
          '';
        };
        systemd.services.haproxy.wantedBy = lib.mkForce [ ];
        systemd.tmpfiles.rules = [ "d ${clientState} 0700 root root -" ];
      };
  };

  testScript =
    { nodes, containers, ... }:
    let
      peers = if nspawn then containers else nodes;
    in
    ''
      from datetime import timedelta

      start_all()
      timeout = timedelta(seconds=40)
      proxy.wait_for_unit("postgresql.target", timeout=timeout)
      for replica, replica_unit in [(initial, "${unit}"), (replacement, "${replacementUnit}")]:
          replica.succeed(f"systemctl start {replica_unit}.service")
          replica.wait_for_open_port(${toString listenerPort}, timeout=timeout)
      proxy.succeed("systemctl start haproxy.service")
      proxy.wait_for_open_port(${toString ingressPort}, timeout=timeout)
      proxy.wait_until_succeeds("${client} ready ${endpoint} -", timeout=timeout)

      proxy.succeed("systemd-run --unit=${name}-client ${client} exercise ${endpoint} ${clientState}")
      try:
          initial.wait_until_succeeds("test -s ${listenerState}/committed", timeout=timeout)
          proxy.succeed(
              "${client} observe ${peers.replacement.networking.primaryIPAddress}:${toString listenerPort} ${clientState}/original"
          )
          proxy.fail("test -e ${clientState}/lost-reply")

          initial.succeed("systemctl kill --signal=SIGKILL --kill-whom=all ${unit}.service")
          proxy.wait_until_succeeds("test -e ${clientState}/lost-reply", timeout=timeout)
          proxy.wait_until_succeeds(
              "${client} observe ${endpoint} ${clientState}/after-switch", timeout=timeout
          )
          proxy.succeed("cmp ${clientState}/original ${clientState}/after-switch")
          proxy.succeed("touch ${clientState}/resume")
          proxy.wait_until_succeeds("test -e ${clientState}/passed", timeout=timeout)
      finally:
          proxy.succeed("journalctl --no-pager -u ${name}-client")
    '';
}
