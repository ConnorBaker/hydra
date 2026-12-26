{
  system,
  nixpkgs,
  iets,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  verifier = "${pkgs.lib.getExe leanPrograms.hydra-check-suite} evaluator-journal";
  sqlite = "${pkgs.sqlite}/bin/sqlite3";
  port = 50053;
  addressFor = node: "${node.networking.primaryIPAddress}:${toString port}";
  stateDirectory = "/var/lib/hydra-evaluation-journal";
  testDirectory = "/run/hydra-evaluation-journal";
  reports = "${stateDirectory}/reports.sqlite";
  controllerStore = "${stateDirectory}/controller.sqlite";
  producerReady = "${testDirectory}/report-committed";
  producerGate = "${testDirectory}/producer-gate";
  controllerReady = "${testDirectory}/grant-committed";
  controllerGate = "${testDirectory}/controller-gate";
  jobset = ./iets-jobs.nix;
  evalArgs = [
    "--impure"
    "--workers"
    "1"
    "--force-recurse"
    "--eval-store"
    "daemon"
    "--option"
    "allow-import-from-derivation"
    "false"
    "--argstr"
    "system"
    system
    "--arg"
    "builder"
    ''builtins.storePath "${pkgs.bash}" + "/bin/bash"''
  ];
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-lean-evaluator-journal";

  nodes.evaluator = {
    virtualisation.memorySize = 2048;
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    networking.firewall.allowedTCPPorts = [ port ];
    nix.settings.experimental-features = [ "nix-command" ];
    environment.etc."hydra-evaluator-iets/nix.conf".text = ''
      experimental-features = nix-command
    '';
    systemd.services.hydra-evaluation-rpc = {
      # Exercise stored deflate from a worker without gzip on its PATH.
      environment.PATH = pkgs.lib.mkForce "/nonexistent";
      serviceConfig = {
        ExecStart = "${verifier} serve 0.0.0.0:${toString port} ${sqlite} ${reports}";
        Type = "exec";
      };
    };
    systemd.services.hydra-evaluation-producer.serviceConfig = {
      ExecStart = "${verifier} produce ${sqlite} ${reports} ${producerReady} ${producerGate}";
      Type = "exec";
      RemainAfterExit = true;
      RuntimeMaxSec = "120s";
    };
  };

  nodes.controller =
    { nodes, ... }:
    {
      virtualisation.memorySize = 2048;
      systemd.services.hydra-evaluation-controller.serviceConfig = {
        ExecStart = "${verifier} interrupt ${addressFor nodes.evaluator} ${sqlite} ${controllerStore} ${controllerReady} ${controllerGate}";
        Type = "exec";
        RuntimeMaxSec = "90s";
      };
    };

  testScript = { nodes, ... }: ''
    import shlex
    from datetime import timedelta

    start_all()
    timeout = timedelta(seconds=30)
    for node in [evaluator, controller]:
        node.succeed("install -d ${stateDirectory} ${testDirectory}", timeout=timeout)
    producer = "hydra-evaluation-producer.service"
    rpc = "hydra-evaluation-rpc.service"
    interrupted = "hydra-evaluation-controller.service"
    evaluator_address = "${addressFor nodes.evaluator}"

    def running_pid(node, unit):
        node.wait_until_succeeds(
            f'test "$(systemctl show --property=SubState --value {unit})" = running', timeout=timeout,
        )
        pid = int(node.succeed(f"systemctl show --property=MainPID --value {unit}", timeout=timeout).strip())
        assert pid > 0, (unit, pid)
        return pid

    with subtest("Observe and commit work from the first report while the producer is open"):
        evaluator.succeed("mkfifo ${producerGate}", timeout=timeout)
        evaluator.succeed(f"systemctl start {rpc}", timeout=timeout)
        evaluator.wait_for_open_port(${toString port}, timeout=timeout)
        original_rpc = running_pid(evaluator, rpc)
        evaluator.succeed(f"systemctl start {producer}", timeout=timeout)
        evaluator.wait_until_succeeds("test -s ${producerReady}", timeout=timeout)
        original_producer = running_pid(evaluator, producer)
        controller.succeed("mkfifo ${controllerGate}", timeout=timeout)
        controller.succeed(f"systemctl start {interrupted}", timeout=timeout)
        controller.wait_until_succeeds("test -s ${controllerReady}", timeout=timeout)

    with subtest("A fresh controller replays the page and grant after losing its cursor acknowledgement"):
        running_pid(controller, interrupted)
        controller.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {interrupted}", timeout=timeout)
        controller.wait_until_succeeds(
            f"systemctl is-failed --quiet {interrupted} && "
            f'test "$(systemctl show --property=Result --value {interrupted})" = signal && '
            f'test "$(systemctl show --property=ExecMainStatus --value {interrupted})" = 9',
            timeout=timeout,
        )
        assert running_pid(evaluator, producer) == original_producer
        controller.succeed(f"${verifier} resume {evaluator_address} ${sqlite} ${controllerStore}", timeout=timeout)
        assert running_pid(evaluator, producer) == original_producer

    with subtest("A late evaluation error leaves the earlier report and grant usable"):
        evaluator.succeed("printf 'finish\n' > ${producerGate}", timeout=timeout)
        evaluator.wait_until_succeeds(
            f'test "$(systemctl show --property=SubState --value {producer})" = exited && '
            f'test "$(systemctl show --property=ExecMainStatus --value {producer})" = 0',
            timeout=timeout,
        )
        evaluator.succeed(f"systemctl restart {rpc}", timeout=timeout)
        evaluator.wait_for_open_port(${toString port}, timeout=timeout)
        assert running_pid(evaluator, rpc) != original_rpc
        controller.succeed(f"${verifier} finish {evaluator_address} ${sqlite} ${controllerStore}", timeout=timeout)

    with subtest("Capture actual Iets reports and consume them over native Lean gRPC"):
        nix_environment = [
            "${pkgs.coreutils}/bin/env", "NIX_CONF_DIR=/etc/hydra-evaluator-iets", "NIX_USER_CONF_FILES=",
            "NIX_CONFIG=",
        ]
        evaluator.wait_for_unit("nix-daemon.socket", timeout=timeout)
        evaluator.wait_until_succeeds(
            shlex.join([*nix_environment, "${pkgs.nix}/bin/nix", "store", "info", "--store", "daemon"]),
            timeout=timeout,
        )
        evaluator.succeed(shlex.join([
            *nix_environment, "IETS_NIX_FALLBACK=never", "IETS_CACHE=false",
            *shlex.split("${verifier}"), "capture-iets", "${sqlite}", "${reports}", "${pkgs.lib.getExe iets}",
            *${builtins.toJSON evalArgs}, "${jobset}",
        ]), timeout=timeout)
        controller.succeed(f"${verifier} verify-iets {evaluator_address}", timeout=timeout)

    with subtest("A byte-limited reply preserves the fitting prefix and requested offsets"):
        evaluator.succeed("${verifier} seed-page-budget ${sqlite} ${reports}", timeout=timeout)
        controller.succeed(
            f"${pkgs.coreutils}/bin/env PATH=${pkgs.gzip}/bin ${verifier} verify-page-budget {evaluator_address}",
            timeout=timeout,
        )
  '';
}
