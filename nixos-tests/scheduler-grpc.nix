{
  system,
  nixpkgs,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  port = 50056;
  oraclePort = 50057;
  noStatusPort = 50058;
  scheduler = pkgs.lib.getExe leanPrograms.hydra-scheduler;
  composition = "${pkgs.lib.getExe leanPrograms.hydra-check-suite} scheduler-composition";
  runtime = pkgs.python3.withPackages (python: [
    python.grpcio
    python.protobuf
  ]);
  generator = pkgs.python3.withPackages (python: [ python.grpcio-tools ]);
  wire = ../packages/compute/placement/implementations/grpc/HydraPlacementRpc/Grpc/scheduler.proto;
  fixture = pkgs.runCommand "hydra-scheduler-grpc-fixture" { nativeBuildInputs = [ generator ]; } ''
    mkdir -p "$out"
    cp ${wire} scheduler.proto
    python -m grpc_tools.protoc --proto_path=. --python_out="$out" --grpc_python_out="$out" scheduler.proto
    cp ${./scheduler-grpc.py} "$out/fixture.py"
  '';
  client = "${runtime}/bin/python ${fixture}/fixture.py";
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-lean-scheduler-grpc";

  nodes.planner = {
    virtualisation.memorySize = 2048;
    networking.firewall.allowedTCPPorts = [
      port
      oraclePort
      noStatusPort
    ];
    systemd.services.hydra-scheduler = {
      wantedBy = [ "multi-user.target" ];
      serviceConfig = {
        DynamicUser = true;
        ExecStart = "${scheduler} 0.0.0.0:${toString port}";
        Type = "exec";
      };
    };
    systemd.services.scheduler-reply-oracle = {
      wantedBy = [ "multi-user.target" ];
      serviceConfig = {
        DynamicUser = true;
        ExecStart = "${client} --serve-reply-oracle 0.0.0.0:${toString oraclePort}";
        Type = "exec";
      };
    };
    systemd.services.scheduler-no-status = {
      wantedBy = [ "multi-user.target" ];
      serviceConfig = {
        DynamicUser = true;
        ExecStart = "${composition} serve-no-status 0.0.0.0 ${toString noStatusPort}";
        Type = "exec";
      };
    };
  };

  nodes.client.virtualisation.memorySize = 2048;

  testScript = { nodes, ... }: ''
    from datetime import timedelta

    start_all()
    timeout = timedelta(seconds=30)
    unit = "hydra-scheduler.service"
    host = "${nodes.planner.networking.primaryIPAddress}"
    address = f"{host}:${toString port}"
    planner.wait_for_unit(unit, timeout=timeout)
    planner.wait_for_open_port(${toString port}, timeout=timeout)

    with subtest("Both planner listeners serve the supervisor health check"):
        probe = "${pkgs.lib.getExe pkgs.grpc-health-probe} -connect-timeout=250ms -rpc-timeout=500ms"
        client.wait_until_succeeds(f"{probe} -addr={address}", timeout=timeout)
        highs = "127.0.0.1:50059"
        planner.succeed(
            "systemd-run --unit=planner-highs --property=Type=exec "
            "${pkgs.lib.getExe leanPrograms.hydra-scheduler-highs} ${pkgs.highs}/bin/highs "
            f"${pkgs.coreutils}/bin/timeout {highs}",
            timeout=timeout,
        )
        planner.wait_until_succeeds(f"{probe} -addr={highs}", timeout=timeout)
        planner.succeed("systemctl stop planner-highs.service", timeout=timeout)
        planner.fail(f"{probe} -addr={highs}", timeout=timeout)

    def process_id():
        pid = int(planner.succeed(f"systemctl show --property=MainPID --value {unit}").strip())
        assert pid > 0, pid
        return pid

    with subtest("Plan mixed work against held and changing resource inventories"):
        original = process_id()
        baseline = client.succeed(f"${client} {address}", timeout=timeout).strip()
        assert baseline, baseline

    with subtest("A fresh planner process returns the same exact snapshot plan"):
        planner.succeed(f"systemctl restart {unit}", timeout=timeout)
        planner.wait_for_open_port(${toString port}, timeout=timeout)
        assert process_id() != original, original
        replay = client.succeed(f"${client} --replay {address}", timeout=timeout).strip()
        assert replay == baseline, (replay, baseline)

    with subtest("Native plans contend for one durable slot"):
        directory = "/var/lib/hydra-scheduler-test"
        client.succeed(f"install -d {directory}", timeout=timeout)
        client.succeed(
            f"${composition} race {host} ${toString port} ${pkgs.sqlite}/bin/sqlite3 "
            f"{directory}/proposals.db {directory}/authority.db",
            timeout=timeout,
        )

    with subtest("Native client requires a correlated feasible reply and successful trailers"):
        for unit_name, peer_port in [
            ("scheduler-reply-oracle.service", ${toString oraclePort}),
            ("scheduler-no-status.service", ${toString noStatusPort}),
        ]:
            planner.wait_for_unit(unit_name, timeout=timeout)
            planner.wait_for_open_port(peer_port, timeout=timeout)
        client.fail(f"{probe} -addr={host}:${toString oraclePort}", timeout=timeout)
        client.succeed(
            f"${composition} check-peer {host} ${toString oraclePort} ${toString noStatusPort}",
            timeout=timeout,
        )
  '';
}
