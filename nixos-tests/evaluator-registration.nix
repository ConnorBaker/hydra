{
  system,
  nixpkgs,
  iets,
  leanPrograms,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  check = "${pkgs.lib.getExe leanPrograms.hydra-check-suite} evaluator-registration";
  server = "${pkgs.lib.getExe leanPrograms.hydra-check-suite} evaluator-journal";
  sqlite = "${pkgs.sqlite}/bin/sqlite3";
  nix = "${pkgs.nix}/bin/nix";
  nixStore = "${pkgs.nix}/bin/nix-store";
  etc = "hydra-registration-test";
  run = "/run/hydra-registration-test";
  state = "/var/lib/hydra-registration-test";
  journal = "${state}/reports.sqlite";
  completion = "${state}/realization.sqlite";
  producerReady = "${run}/reports-ready";
  controllerReady = "${run}/registration-committed";
  controllerGate = "${run}/registration-reply";
  evaluationGate = "${run}/release.nix";
  rpcPort = 50053;
  cachePort = 50054;
  jobset = ./iets-parallel-jobs.nix;
  producerArgs = [
    "--impure"
    "--workers"
    "1"
    "--force-recurse"
    "--eval-store"
    "daemon"
    "--gc-roots-dir"
    "${run}/roots"
    "--option"
    "allow-import-from-derivation"
    "false"
    "--argstr"
    "system"
    system
    "--arg"
    "builder"
    ''builtins.storePath "${pkgs.bash}" + "/bin/bash"''
    "--argstr"
    "releaseGate"
    evaluationGate
    "${jobset}"
  ];
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-lean-evaluator-registration";

  nodes.evaluator = {
    virtualisation.memorySize = 2048;
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.settings.experimental-features = [ "nix-command" ];
    environment.etc."${etc}/nix.conf".text = "experimental-features = nix-command";
    networking.firewall.allowedTCPPorts = [
      rpcPort
      cachePort
    ];
    systemd.services.hydra-registration-rpc.serviceConfig = {
      ExecStart = "${server} serve 0.0.0.0:${toString rpcPort} ${sqlite} ${journal}";
      Type = "exec";
    };
    systemd.services.hydra-registration-cache.serviceConfig = {
      ExecStart = "${pkgs.python3}/bin/python3 -m http.server ${toString cachePort} --bind 0.0.0.0 --directory ${run}/cache";
      Type = "exec";
    };
  };

  nodes.controller.virtualisation.memorySize = 2048;

  nodes.worker = {
    virtualisation.memorySize = 2048;
    environment.etc."${etc}/nix.conf".text = "experimental-features = nix-command";
  };

  testScript = { nodes, ... }: ''
    import json
    import shlex
    from datetime import timedelta

    start_all()
    timeout = timedelta(seconds=40)
    host = "${nodes.evaluator.networking.primaryIPAddress}"
    port = "${toString rpcPort}"
    producer = "hydra-registration-producer.service"
    interrupted = "hydra-registration-controller.service"
    options = ["NIX_CONF_DIR=/etc/${etc}", "NIX_USER_CONF_FILES="]
    env = "${pkgs.coreutils}/bin/env"
    systemd_run = "${pkgs.systemd}/bin/systemd-run"

    def coordinator(phase, *args):
        return [*shlex.split("${check}"), phase, host, port, "${sqlite}", "${completion}", *args]

    evaluation_env = [env, *options, "NIX_CONFIG=substitute = false\nbuilders =",
                      "IETS_NIX_FALLBACK=never", "IETS_CACHE=false"]
    evaluator.wait_for_unit("nix-daemon.socket")
    evaluator.succeed("install -d ${state} ${run} && mkfifo ${evaluationGate}")
    controller.succeed("install -d ${state} ${run} && mkfifo ${controllerGate}")
    worker.succeed("install -d ${run}")
    evaluator.succeed("systemctl start hydra-registration-rpc.service")
    evaluator.wait_for_open_port(${toString rpcPort}, timeout=timeout)

    with subtest("Lose a controller after durable registration and before its second receipt"):
        evaluator.succeed(shlex.join([
            systemd_run, f"--unit={producer}", "--property=Type=exec",
            "--property=RuntimeMaxSec=150s", "--property=RemainAfterExit=yes",
            *evaluation_env,
            *shlex.split("${check}"), "capture", "${sqlite}", "${journal}", "${producerReady}",
            "${pkgs.lib.getExe iets}", *${builtins.toJSON producerArgs},
        ]))
        evaluator.wait_until_succeeds("test -s ${producerReady}", timeout=timeout)
        controller.wait_until_succeeds(shlex.join([
            "${pkgs.coreutils}/bin/timeout", "--kill-after=1s", "5s", *shlex.split("${check}"), "ready", host, port,
        ]), timeout=timeout)
        controller.succeed(shlex.join([
            systemd_run, f"--unit={interrupted}", "--property=Type=exec", "--property=RuntimeMaxSec=60s",
            *coordinator("register", "${controllerReady}", "${controllerGate}"),
        ]))
        controller.wait_until_succeeds("test -s ${controllerReady}", timeout=timeout)
        controller.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {interrupted}")
        controller.wait_until_succeeds(
            f"systemctl is-failed --quiet {interrupted} && "
            f'test "$(systemctl show --property=ExecMainStatus --value {interrupted})" = 9',
            timeout=timeout,
        )
        evaluator.succeed(f'test "$(systemctl show --property=SubState --value {producer})" = running', timeout=timeout)

    with subtest("Discover ungranted intents and bind the current authority"):
        capsules = controller.succeed(shlex.join(coordinator("resume")), timeout=timeout).strip()
        assignments = json.loads(capsules)
        assert len(assignments) == 2, assignments
        assert {(tuple(row["work"]["name"]), row["work"]["output"]) for row in assignments} == {
            (("ci", "first"), "out"), (("ci", "second"), "debug"),
        }, assignments
        assert len({(row["request"], row["generation"]) for row in assignments}) == 2, assignments

    with subtest("Realize both selected outputs on a separate guest before releasing Iets"):
        derivations = []
        outputs = []
        for assignment in assignments:
            work = assignment["work"]
            drv = work["report"]["derivation"]
            output = dict(work["report"]["outputs"])[work["output"]]
            assert drv.startswith("/nix/store/") and output.startswith("/nix/store/"), work
            root = f'${run}/roots/{drv.rsplit("/", 1)[1]}'
            evaluator.succeed(f'test "$(readlink {shlex.quote(root)})" = {shlex.quote(drv)}')
            derivations.append(drv)
            outputs.append(output)

        def check_evaluator_store():
            invalid = evaluator.succeed(shlex.join([
                *evaluation_env, "${nixStore}", "--store", "daemon", "--check-validity",
                "--print-invalid", "--", *derivations, *outputs,
            ]), timeout=timeout).splitlines()
            assert sorted(invalid) == sorted(outputs), (invalid, derivations, outputs)

        check_evaluator_store()
        origin_hashes = [evaluator.succeed(shlex.join([
            "${pkgs.coreutils}/bin/sha256sum", "--", drv,
        ]), timeout=timeout).split()[0] for drv in derivations]
        key = "${run}/key"
        evaluator.succeed("umask 077; " + shlex.join([
            *evaluation_env, "${nix}", "key", "generate-secret", "--key-name", "hydra-registration-test",
        ]) + f" > {key}")
        signing_key = evaluator.succeed(shlex.join([
            *evaluation_env, "${nix}", "key", "convert-secret-to-public",
        ]) + f" < {key}").strip()
        evaluator.succeed(shlex.join([
            *evaluation_env, "${nix}", "copy", "--from", "daemon", "--to",
            f"file://${run}/cache?secret-key={key}", "--derivation", "--", *derivations,
        ]), timeout=timeout)
        evaluator.succeed(f"unlink {key}")
        evaluator.succeed("systemctl start hydra-registration-cache.service")
        evaluator.wait_for_open_port(${toString cachePort}, timeout=timeout)
        cache = f"http://{host}:${toString cachePort}"

        def worker_env(public_key):
            return [env, *options, "NIX_CONFIG=substitute = false\nbuilders =\nrequire-sigs = true\n"
                    f"trusted-public-keys = {public_key}"]

        def realization_command(public_key, target_root):
            return shlex.join([
                *worker_env(public_key), *shlex.split("${check}"), "realize", "${nix}", "${nixStore}", cache,
                target_root, capsules,
            ])

        with subtest("Reject the signed cache without its trusted key"):
            wrong_key = worker.succeed(
                shlex.join([env, *options, "${nix}", "key", "generate-secret", "--key-name", "other-cache"])
                + " | " + shlex.join([env, *options, "${nix}", "key", "convert-secret-to-public"]),
                timeout=timeout,
            ).strip()
            assert wrong_key.startswith("other-cache:") and wrong_key != signing_key, wrong_key
            denied_root = "${run}/untrusted-store"
            status, diagnostic = worker.execute(realization_command(wrong_key, denied_root) + " 2>&1", timeout=timeout)
            assert status != 0 and "lacks a signature by a trusted key" in diagnostic, diagnostic
            invalid = worker.succeed(shlex.join([
                *worker_env(wrong_key), "${nixStore}", "--store", "local?root=" + denied_root, "--check-validity",
                "--print-invalid", "--", *outputs,
            ]), timeout=timeout).splitlines()
            assert sorted(invalid) == sorted(outputs), (invalid, outputs)

        built = worker.succeed(realization_command(signing_key, "${run}/worker-store"), timeout=timeout).strip()
        target_hashes = [worker.succeed(shlex.join([
            "${pkgs.coreutils}/bin/sha256sum", "--", "${run}/worker-store" + drv,
        ]), timeout=timeout).split()[0] for drv in derivations]
        assert target_hashes == origin_hashes, (derivations, origin_hashes, target_hashes)
        assert {entry["outputPath"] for entry in json.loads(built)} == set(outputs), built
        evaluator.succeed(f'test "$(systemctl show --property=SubState --value {producer})" = running', timeout=timeout)
        check_evaluator_store()

        with subtest("A mismatched second worker result leaves both assignments pending"):
            mismatched = json.loads(built)
            mismatched[1]["outputPath"] = mismatched[1]["dependency"]
            status, diagnostic = controller.execute(
                shlex.join(coordinator("complete", json.dumps(mismatched))) + " 2>&1", timeout=timeout,
            )
            assert status != 0 and "returned path differs from the admitted output" in diagnostic, diagnostic
            controller.succeed(shlex.join([*shlex.split("${check}"), "pending", "${sqlite}", "${completion}"]), timeout=timeout)

        controller.succeed(shlex.join(coordinator("complete", built)), timeout=timeout)

    with subtest("Replay both registrations and guarded receipts after the late Iets diagnostic"):
        released = "two outputs committed"
        evaluator.succeed(f"printf '%s\\n' {shlex.quote(json.dumps(released))} > ${evaluationGate}", timeout=timeout)
        evaluator.wait_until_succeeds(
            f'test "$(systemctl show --property=SubState --value {producer})" = exited && '
            f'test "$(systemctl show --property=ExecMainStatus --value {producer})" = 0',
            timeout=timeout,
        )
        controller.succeed(shlex.join(coordinator("history", released)), timeout=timeout)
  '';
}
