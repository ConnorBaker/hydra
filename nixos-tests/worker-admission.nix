{
  system,
  nixpkgs,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  verifier = "${pkgs.lib.getExe leanPrograms.hydra-check-suite} worker-admission";
  name = "hydra-worker-admission";
  directory = "/run/${name}";
  marker = "${directory}/admitted";
  gate = "${directory}/reply-gate";
  started = "${directory}/started";
  startGate = "${directory}/start-reply-gate";
  task = pkgs.writeShellScript "hydra-admission-contained-task" ''
    set -eu
    printf '%s\n' "$$" >> "$1"
    printf 'started\n'
    IFS= read -r -t 90 command
    test "$command" = stop
    exec 3<> "$3"
    printf '%s\n' "$$" > "$2"
    IFS= read -r -t 90 release <&3
    test "$release" = exit
  '';
  port = 50055;
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-lean-worker-admission";

  nodes.controller.virtualisation.memorySize = 2048;
  nodes.replacement.virtualisation.memorySize = 2048;
  nodes.worker = {
    virtualisation.memorySize = 2048;
    networking.firewall.allowedTCPPorts = [ port ];
    systemd.services.${name}.serviceConfig = {
      Type = "exec";
      StateDirectory = name;
      RuntimeDirectory = name;
      ExecStartPre = "${pkgs.coreutils}/bin/mkfifo ${gate} ${startGate} ${directory}/task-0.exit ${directory}/task-2.exit";
      ExecStart = "${verifier} serve 0.0.0.0 ${toString port} ${pkgs.sqlite}/bin/sqlite3 /var/lib/${name}/slots.sqlite ${task} ${directory}";
    };
  };

  testScript = { nodes, ... }: ''
    import shlex
    from datetime import timedelta

    start_all()
    timeout = timedelta(seconds=30)
    worker_unit = "${name}.service"
    address = ["${nodes.worker.networking.primaryIPAddress}", "${toString port}"]
    worker.succeed(f"systemctl start {worker_unit}")
    worker.wait_for_open_port(${toString port}, timeout=timeout)
    owner = worker.succeed(f"systemctl show --property=MainPID --value {worker_unit}").strip()
    assert int(owner) > 0, owner

    for node in [controller, replacement]:
        node.succeed("install -d ${directory}")

    def run(node, phase, *args):
        return node.succeed(shlex.join([*shlex.split("${verifier}"), phase, *address, *args]), timeout=timeout).strip()

    def launch(node, unit, reply, phase, *args):
        node.succeed(shlex.join([
            "${pkgs.systemd}/bin/systemd-run", f"--unit={unit}", "--property=Type=exec",
            "--property=RuntimeMaxSec=60s", f"--property=StandardOutput=append:{reply}",
            *shlex.split("${verifier}"), phase, *address, *args,
        ]))

    def begin_interruption(phase, marker):
        interrupted = f"hydra-{phase}.service"
        reply = f"${directory}/{phase}.reply"
        launch(controller, interrupted, reply, phase)
        worker.wait_until_succeeds(f"test -s {marker}", timeout=timeout)
        return interrupted, reply

    def lose_reply(interrupted, reply, gate):
        controller.succeed(f"systemctl is-active --quiet {interrupted}")
        controller.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {interrupted}")
        controller.wait_until_succeeds(
            f"systemctl is-failed --quiet {interrupted} && "
            f'test "$(systemctl show --property=ExecMainStatus --value {interrupted})" = 9',
            timeout=timeout,
        )
        controller.succeed(f"test ! -s {reply}")
        # Let the interrupted native transport handler finish after the caller has died.
        worker.succeed(f"printf '\n' > {gate}", timeout=timeout)

    def task_pid(index):
        trace = f"${directory}/task-{index}.starts"
        worker.succeed(f'test "$(wc -l < {trace})" = 1')
        pid = int(worker.succeed(f"cat {trace}").strip())
        assert pid > 0, pid
        worker.succeed(f"kill -0 {pid}")
        return pid

    def wait_for_stop(index, pid):
        stopping = f"${directory}/task-{index}.stopping"
        worker.wait_until_succeeds(f'test "$(cat {stopping})" = {pid}', timeout=timeout)
        worker.succeed(f"kill -0 {pid}")

    with subtest("A replacement controller recovers one admission after the first reply is lost"):
        interrupted, reply = begin_interruption("lose-admission", "${marker}")
        lose_reply(interrupted, reply, "${gate}")
        committed = worker.succeed("cat ${marker}").strip()
        recovered = run(replacement, "recover")
        assert recovered == committed, (recovered, committed)

    with subtest("Recover a lost Start reply while the exact external task still holds the slot"):
        interrupted, reply = begin_interruption("lose-start", "${started}")
        assert worker.succeed("cat ${started}").strip() == recovered
        first = task_pid(0)
        lose_reply(interrupted, reply, "${startGate}")
        run(replacement, "recover-start")
        wait_for_stop(0, first)
        run(replacement, "before-join")
        assert task_pid(0) == first
        worker.succeed("printf 'exit\n' > ${directory}/task-0.exit", timeout=timeout)
        run(replacement, "finish-first")
        worker.fail(f"kill -0 {first}")

    with subtest("Two controllers start one successor while a retired permission stays closed"):
        retired = run(controller, "retire-pending")
        ready, release, reply = [f"${directory}/contender.{suffix}" for suffix in ("ready", "gate", "reply")]
        callers = [controller, replacement]
        for node in callers:
            node.succeed(f"mkfifo {release}")
            launch(node, "hydra-start-contender.service", reply, "contend-start", ready, release)
            node.wait_until_succeeds(f"test -s {ready}", timeout=timeout)
        for node in callers:
            node.succeed(f"printf 'start\n' > {release}", timeout=timeout)
        responses = []
        for node in callers:
            node.wait_until_succeeds(f"test -s {reply}", timeout=timeout)
            responses.append(node.succeed(f"cat {reply}").strip())
        assert sorted(responses) == ["already-started", "started"], responses
        successor = task_pid(2)
        run(controller, "verify-retired", retired)
        worker.succeed("test ! -e ${directory}/task-1.starts")
        wait_for_stop(2, successor)
        worker.succeed("printf 'exit\n' > ${directory}/task-2.exit", timeout=timeout)
        run(controller, "finish-reused")
        worker.fail(f"kill -0 {successor}")
        remaining = worker.succeed(f"systemctl show --property=MainPID --value {worker_unit}").strip()
        assert remaining == owner, (owner, remaining)
  '';
}
