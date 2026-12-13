{
  system,
  nixpkgs,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  leaf = pkgs.writeText "hydra-lean-leaf" "leaf";
  dependency = pkgs.writeText "hydra-lean-dependency" "${leaf}\n";
  root = pkgs.writeText "hydra-lean-root" "${dependency}\n";
  sqlite = pkgs.sqlite;
  scenario = pkgs.replaceVars ./lean-denotation.lean {
    sqliteExecutable = "${sqlite}/bin/sqlite3";
  };
  grpc = import ./lean-grpc.nix { inherit pkgs; };
  grpcServer = pkgs.lib.getExe leanPrograms.hydra-lean-grpc-server;
  grpcPort = 50051;
  durablePort = 50052;
  postgresql = pkgs.postgresql_17;
  databaseName = "hydra_grpc_completion";
  gatedOperation = 101;
  faultDirectory = "hydra-grpc-fault";
  committedMarker = "/run/${faultDirectory}/committed";
  replyGate = "/run/${faultDirectory}/reply-gate";
  durableCommand = "${grpcServer} 0.0.0.0:${toString durablePort} ${postgresql}/bin/psql";
  durableService = serviceConfig: {
    environment = {
      PGHOST = "database";
      PGDATABASE = databaseName;
      PGUSER = databaseName;
    };
    serviceConfig = {
      DynamicUser = true;
    }
    // serviceConfig;
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-lean-denotation";

  nodes.server = {
    virtualisation.memorySize = 2048;
    virtualisation.additionalPaths = [
      root
      scenario
      leanPrograms.hydra-lean-grpc-server
      leanPrograms.hydra-check-nix-store
      leanPrograms.hydra-lean
      sqlite
    ];
    networking.firewall.allowedTCPPorts = [
      grpcPort
      durablePort
    ];
    systemd.services.hydra-lean-grpc = {
      wantedBy = [ "multi-user.target" ];
      serviceConfig = {
        DynamicUser = true;
        ExecStart = "${grpcServer} 0.0.0.0:${toString grpcPort}";
      };
    };
    systemd.services.hydra-lean-grpc-fault = durableService {
      Type = "exec";
      RuntimeDirectory = faultDirectory;
      ExecStartPre = "${pkgs.coreutils}/bin/mkfifo ${replyGate}";
      ExecStart = "${durableCommand} ${toString gatedOperation} ${committedMarker} ${replyGate}";
    };
    systemd.services.hydra-lean-grpc-recovered = durableService {
      Type = "exec";
      ExecStart = durableCommand;
    };
  };

  nodes.client.environment.systemPackages = [ grpc.client ];

  nodes.database =
    { lib, ... }:
    {
      networking.firewall.allowedTCPPorts = [ 5432 ];
      services.postgresql = {
        enable = true;
        package = postgresql;
        enableTCPIP = true;
        ensureDatabases = [ databaseName ];
        ensureUsers = [
          {
            name = databaseName;
            ensureDBOwnership = true;
          }
        ];
        # This fixture role is restricted to the isolated guest network.
        authentication = lib.mkForce ''
          local all all peer
          host ${databaseName} ${databaseName} samenet trust
        '';
      };
    };

  testScript = ''
    from datetime import timedelta

    timeout = timedelta(seconds=60)
    start_all()
    server.wait_for_unit("nix-daemon.socket", timeout=timeout)

    with subtest("Lean observes the external Nix store"):
        server.succeed("nix-store --check-validity ${root} ${dependency} ${leaf}", timeout=timeout)
        server.succeed(
            "${pkgs.lib.getExe leanPrograms.hydra-check-nix-store} ${pkgs.nix}/bin/nix-store "
            "daemon ${root} ${dependency} ${leaf}",
            timeout=timeout,
        )

    with subtest("Lean controller recovery against SQLite"):
        server.succeed(
            "TMPDIR=/run ${pkgs.lib.getExe leanPrograms.hydra-lean} -DwarningAsError=true --stdin < ${scenario}",
            timeout=timeout,
        )

    with subtest("Native Lean assignments and completion recovery over gRPC between VMs"):
        server.wait_for_unit("hydra-lean-grpc.service", timeout=timeout)
        server.wait_for_open_port(${toString grpcPort}, timeout=timeout)
        client.succeed("hydra-lean-grpc-client server:${toString grpcPort}", timeout=timeout)
        server.succeed("systemctl stop hydra-lean-grpc.service", timeout=timeout)

    with subtest("Durable grant and dispatch survive loss of the gRPC reply"):
        database.wait_for_unit("postgresql-setup.service", timeout=timeout)
        database.wait_for_open_port(5432, timeout=timeout)
        server.wait_until_succeeds(
            "${postgresql}/bin/pg_isready --host=database --dbname=${databaseName} --username=${databaseName}",
            timeout=timedelta(seconds=15),
        )
        server.succeed("systemctl start hydra-lean-grpc-fault.service", timeout=timeout)
        server.wait_for_open_port(${toString durablePort}, timeout=timeout)

        interrupted = "hydra-lean-grpc-interrupted.service"
        runner = "${grpc.client}/bin/hydra-lean-grpc-client server:${toString durablePort}"
        client.succeed(
            "${pkgs.systemd}/bin/systemd-run "
            f"--unit={interrupted} --property=Type=exec --property=RemainAfterExit=yes "
            f"--property=RuntimeMaxSec=60s {runner} lose-grant-reply",
            timeout=timeout,
        )
        server.wait_until_succeeds(
            "test -e ${committedMarker}", timeout=timedelta(seconds=30)
        )
        server.succeed("systemctl is-active --quiet hydra-lean-grpc-fault.service")
        client.succeed(
            f'test "$(systemctl show --property=SubState --value {interrupted})" = running'
        )
        server.succeed("systemctl kill --kill-whom=main --signal=SIGKILL hydra-lean-grpc-fault.service")
        server.wait_until_succeeds(
            "systemctl is-failed --quiet hydra-lean-grpc-fault.service && "
            'test "$(systemctl show --property=ExecMainStatus --value hydra-lean-grpc-fault.service)" = 9',
            timeout=timedelta(seconds=15),
        )
        client.wait_until_succeeds(
            f'test "$(systemctl show --property=SubState --value {interrupted})" = exited',
            timeout=timedelta(seconds=30),
        )
        client.succeed(
            f'test "$(systemctl show --property=ExecMainStatus --value {interrupted})" = 0'
        )

        server.succeed("systemctl start hydra-lean-grpc-recovered.service", timeout=timeout)
        server.wait_for_open_port(${toString durablePort}, timeout=timeout)
        client.succeed(f"{runner} recover-durable-grant", timeout=timeout)
  '';
}
