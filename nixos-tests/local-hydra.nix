{
  system,
  nixpkgs,
  localHydra,
  localWeb,
  direct,
  evaluator,
  worker,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  state = "/var/lib/hydra-local-test";
  name = "hydra-local-test";
  hydra = pkgs.lib.getExe localHydra;
  webBin = pkgs.lib.getExe localWeb;
  directBin = pkgs.lib.getExe direct;
  example = pkgs.lib.fileset.toSource {
    root = ../examples/local;
    fileset = pkgs.lib.fileset.unions [
      ../examples/local/deployment.json
      ../examples/local/gateway.json
      ../examples/local/jobs.nix
      ../examples/local/files/greeting.txt
    ];
  };
  evaluatorBin = pkgs.lib.getExe evaluator;
  workerBin = pkgs.lib.getExe worker;
  jobsFor =
    name:
    pkgs.writeText "${name}-jobs.nix" ''
      {
        ci.job = derivation {
          name = "${name}";
          system = "${system}";
          builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
          args = [ "-c" "printf '%s\\n' 'built through the local Hydra worker' > \"$out\"" ];
          allowSubstitutes = false;
        };
      }
    '';
  jobs = jobsFor "hydra-local-managed-artifact";
  webJobs = jobsFor "hydra-local-web-artifact";
  ordinaryJobs = jobsFor "hydra-local-ordinary-artifact";
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;

  nodes.machine = {
    virtualisation = {
      writableStore = true;
      memorySize = 3072;
      additionalPaths = [ pkgs.bash ];
    };
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      sandbox = true;
      substitute = false;
      sandbox-build-dir = "/build";
    };
    systemd.services.${name} = {
      after = [ "nix-daemon.socket" ];
      environment.IETS_CACHE = "false";
      serviceConfig = {
        Type = "exec";
        ExecStart = "${hydra} ${state}/deployment.json";
        # Only the supervisor receives TERM from systemd, so test its cleanup.
        KillMode = "process";
        SuccessExitStatus = [ 143 ];
      };
    };
  };

  testScript = ''
    import json
    import re
    import shlex
    from datetime import timedelta

    timeout = timedelta(seconds=70)
    machine.start()
    machine.wait_for_unit("nix-daemon.socket", timeout=timeout)
    state = "${state}"
    machine.succeed(f"install -d -m 0700 {state}")
    def cold_profile(source):
        drv = machine.succeed(shlex.join([
            "${pkgs.nix}/bin/nix-instantiate", "--store", "local", source, "-A", "ci.job",
        ])).strip()
        output = machine.succeed(shlex.join([
            "${pkgs.nix}/bin/nix-store", "--store", "local", "--query", "--outputs", drv,
        ])).strip()
        machine.fail(f"test -e {shlex.quote(output)}")
        return {
            "key": "local-artifact", "derivationPath": drv, "outputName": "out",
            "outputPath": output, "originStore": "local", "targetStore": "local",
        }

    profile = cold_profile("${jobs}")
    database = f"{state}/control.sqlite"
    journal = f"{state}/evaluator.sqlite"
    boundary = f"{state}/execution"
    args = ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"]
    evaluation = {"key": "local-evaluation", "source": "${jobs}", "evaluationArgs": args}
    loopback = "127.0.0.1"
    quota = {"pool": "local-realization", "slots": 1}

    def write_config(name, value):
        machine.succeed(
            "umask 077; " + shlex.join(["${pkgs.coreutils}/bin/printf", "%s", json.dumps(value)])
            + f" > {state}/{name}.json",
        )

    deployment = {
        "stateDirectory": ".", "gateway": "gateway.json",
        "evaluator": "evaluator.json", "worker": "worker.json",
    }
    write_config("deployment", deployment)
    write_config("evaluator", {"journal": journal, "profiles": [evaluation]})
    write_config("worker", {
        "ledger": quota | {"database": database, "durableLaunches": True},
        "managedNix": {"directory": boundary}, "profiles": [profile],
    })

    def gateway_config(source, database, profile):
        return {
            "tools": {"store": "local"},
            "jobsets": [{
                "project": "local", "name": "fixture", "source": source, "evaluationArgs": args,
                "selections": [{"name": ["ci", "job"], "output": "out"}],
            }],
            "remote": {
                "evaluator": {"authority": "local-fixture", "host": loopback, "port": 50060},
                "profiles": [{"project": "local", "jobset": "fixture", "profile": "local-evaluation"}],
                "registry": {"backend": "sqlite", "database": database},
                "reservations": quota,
                "realizationWorker": {"name": "local-worker", "host": loopback, "port": 50070,
                                      "profiles": [profile]},
            },
        }

    gateway = gateway_config("${jobs}", database, profile)
    write_config("gateway", gateway)

    health_probe = "${pkgs.lib.getExe pkgs.grpc-health-probe}"
    def health(number):
        return shlex.join([health_probe, f"-addr={loopback}:{number}"])

    curl = ["${pkgs.curl}/bin/curl", "--fail-with-body", "--silent", "--show-error", "--max-time", "5"]
    url = "http://127.0.0.1:3000/jobset/local/fixture"
    detail = shlex.join(curl + ["--header", "Accept: application/json", url])

    def successful_run(detail):
        machine.wait_until_succeeds(
            detail + " | ${pkgs.jq}/bin/jq -e '.latest.status == \"succeeded\"'", timeout=timeout,
        )
        return json.loads(machine.succeed(detail))["latest"]

    def check_run(expected):
        run = successful_run(detail)
        (build,) = run["builds"]
        assert run["evaluation"]["status"] == build["status"] == "succeeded", run
        assert build["selection"] == {"name": ["ci", "job"], "output": "out"}, build
        assert build["worker"] == "local-worker" and build["derivationPath"] == expected["derivationPath"], build
        assert build["outputPath"] == expected["outputPath"], build
        assert machine.succeed(shlex.join(["cat", build["outputPath"]])) == "built through the local Hydra worker\n"
        return run["id"]

    def trigger_from_form(url=url):
        html = machine.succeed(shlex.join(curl + ["--header", "Accept: text/html", url]))
        field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', html)
        assert field is not None, html
        return shlex.join(curl + [
            "--header", "Origin: http://127.0.0.1:3000", "--referer", url,
            "--data-urlencode", f"triggerId={field[1]}", "--output", "/dev/null",
            "--write-out", "%{http_code}", url,
        ])

    def query(path, sql):
        return machine.succeed(shlex.join([
            "${pkgs.sqlite}/bin/sqlite3", "-batch", "-noheader", path, sql,
        ])).strip()

    def check_workers():
        machine.wait_until_succeeds(health(50060), timeout=timeout)
        machine.wait_until_succeeds(health(50070), timeout=timeout)
        machine.wait_until_succeeds(detail, timeout=timeout)

    def check_stopped(unit="${name}", ports=(3000, 8089, 50060, 50070)):
        processes = f"/sys/fs/cgroup/system.slice/{unit}.service/cgroup.procs"
        machine.wait_until_succeeds(f"test ! -e {processes} || ! grep -q '[0-9]' {processes}", timeout=timeout)
        for number in ports:
            command = shlex.join(["${pkgs.iproute2}/bin/ss", "-Hln", "sport", "=", f":{number}"])
            machine.wait_until_succeeds(f'test -z "$({command})"', timeout=timeout)

    def stop_bundle():
        machine.succeed("systemctl stop ${name}.service")
        check_stopped()

    with subtest("direct mode refuses the service-backed gateway before starting the UI"):
        # Leave bundled roles out so the gateway itself sees the same remote
        # configuration that the full deployment will use below.
        write_config("typo", {("remtoe" if k == "remote" else k): v for k, v in gateway.items()})
        for config, field in [("gateway.json", "remote"), ("typo.json", "remtoe")]:
            write_config("wrong-mode", {"stateDirectory": "direct", "gateway": config})
            status, message = machine.execute(f"${directBin} {state}/wrong-mode.json 2>&1", timeout=timeout)
            assert status == 1 and f"unsupported direct gateway field {field}" in message, (status, message)
            assert "Hydra is available" not in message, message
            machine.succeed(f"test ! -e {database} && test ! -e {journal}")
            check_stopped()

    with subtest("direct mode builds the example greeting through the local daemon"):
        example = f"{state}/examples/local"
        machine.succeed(f"mkdir -p {state}/examples && cp -r ${example} {example}")
        store = ["${pkgs.nix}/bin/nix-store", "--store", "daemon"]
        candidates = machine.succeed("find /nix/store -maxdepth 1 -name '*-hydra-local-greeting*'").splitlines()
        if candidates:
            invalid = machine.succeed(shlex.join([*store, "--check-validity", "--print-invalid", "--", *candidates]))
            assert set(invalid.splitlines()) == set(candidates)
        unit = "hydra-direct-test"
        machine.succeed(shlex.join([
            "${pkgs.systemd}/bin/systemd-run", f"--unit={unit}", "--property=Type=exec",
            "--property=KillMode=process", "--property=SuccessExitStatus=143", "--setenv=IETS_CACHE=false",
            "${directBin}", f"{example}/deployment.json",
        ]))
        hello = "http://127.0.0.1:3000/jobset/local/hello"
        greeting_detail = shlex.join(curl + ["--header", "Accept: application/json", hello])
        machine.wait_until_succeeds(greeting_detail, timeout=timeout)
        assert json.loads(machine.succeed(greeting_detail))["latest"] is None
        assert machine.succeed(trigger_from_form(hello)).strip() == "303"
        run = successful_run(greeting_detail)
        assert run["evaluation"]["status"] == "succeeded", run
        (build,) = run["builds"]
        assert build["selection"] == {"name": ["greeting"], "output": "out"}, build
        drv, greeting = build["derivationPath"], build["outputPath"]
        assert build["status"] == "succeeded" and greeting.endswith("-hydra-local-greeting"), build
        assert machine.succeed(shlex.join([*store, "--query", "--outputs", drv])).splitlines() == [greeting]
        machine.succeed(shlex.join([*store, "--verify-path", drv, greeting]))
        assert machine.succeed(shlex.join(["cat", f"{greeting}/greeting.txt"])) == "Hello from Hydra!\n"
        machine.succeed(f"systemctl stop {unit}.service")
        check_stopped(unit)

    with subtest("standalone role commands remain available"):
        machine.succeed("${workerBin} --help")
        machine.succeed(shlex.join([
            "${pkgs.systemd}/bin/systemd-run", "--unit=standalone-hydra-evaluator", "--property=Type=exec",
            "${evaluatorBin}", f"{state}/evaluator.json", f"{loopback}:50061",
        ]))
        machine.wait_until_succeeds(health(50061), timeout=timeout)
        machine.succeed("systemctl stop standalone-hydra-evaluator.service")

    with subtest("one launcher owns the web and native worker processes"):
        machine.succeed("systemctl start ${name}.service")
        check_workers()
        assert json.loads(machine.succeed(detail))["latest"] is None
        output_message = machine.fail(f"${hydra} {state}/deployment.json 2>&1")
        assert "already owns" in output_message, output_message
        trigger = trigger_from_form()
        assert machine.succeed(trigger).strip() == "303"
        run_id = check_run(profile)
        assert query(journal, "SELECT count(*) FROM hydra_eval_attempts") == "1"
        assert query(database, "SELECT count(*) FROM hydra_worker_executions") == "1"
        boundary_id = machine.succeed(f"cat {boundary}/boundary.json")

    with subtest("stopping and restarting the launcher preserves exact worker receipts"):
        stop_bundle()
        machine.succeed("systemctl start ${name}.service")
        check_workers()
        assert check_run(profile) == run_id
        assert machine.succeed(trigger).strip() == "303"
        assert check_run(profile) == run_id
        assert machine.succeed(f"cat {boundary}/boundary.json") == boundary_id
        assert query(journal, "SELECT count(*) FROM hydra_eval_attempts") == "1"
        assert query(database, "SELECT count(*) FROM hydra_worker_executions") == "1"
        stop_bundle()

    def configure_services(source, prefix, **worker_options):
        artifact = cold_profile(source)
        database = f"{state}/{prefix}-control.sqlite"
        journal = f"{state}/{prefix}-evaluator.sqlite"
        write_config("worker", {
            **worker_options,
            "ledger": quota | {"database": database, "durableLaunches": True}, "profiles": [artifact],
        })
        write_config("evaluator", {
            "journal": journal, "profiles": [evaluation | {"source": source}],
        })
        write_config("gateway", gateway_config(source, database, artifact))
        return artifact, database, journal

    with subtest("the web-only launcher uses independently supervised services"):
        for role in ("evaluator", "worker", "scheduler"):
            write_config("unsupported", {role: f"{role}.json"})
            message = machine.fail(f"${webBin} {state}/unsupported.json 2>&1")
            assert f"To use {role}, set {role} = true in lib.mkLocalHydra" in message, message
        write_config("unsupported", {"planner": {"backend": "highs"}})
        message = machine.fail(f"${webBin} {state}/unsupported.json 2>&1")
        assert "To use highs planner, set highsPlanner = true in lib.mkLocalHydra" in message, message

        web_boundary = f"{state}/web-execution"
        machine.succeed(f"${workerBin} --init-managed-nix {web_boundary}")
        web_profile, web_database, web_journal = configure_services(
            "${webJobs}", "web", managedNix={"directory": web_boundary},
        )
        write_config("web", {"stateDirectory": "web", "gateway": "gateway.json"})
        for role, binary, number in [
            ("evaluator", "${evaluatorBin}", 50060), ("worker", "${workerBin}", 50070),
        ]:
            machine.succeed(shlex.join([
                "${pkgs.systemd}/bin/systemd-run", f"--unit=web-{role}", "--property=Type=exec",
                "--setenv=IETS_CACHE=false", binary, f"{state}/{role}.json", f"{loopback}:{number}",
            ]))
            machine.wait_until_succeeds(health(number), timeout=timeout)
        inspect_units = "systemctl show --property=InvocationID --value web-evaluator.service web-worker.service"
        invocations = machine.succeed(inspect_units)
        assert len(set(invocations.split())) == 2, invocations
        unit = "hydra-web-only-test"
        machine.succeed(shlex.join([
            "${pkgs.systemd}/bin/systemd-run", f"--unit={unit}", "--property=Type=exec",
            "--property=KillMode=process", "--property=SuccessExitStatus=143",
            "${webBin}", f"{state}/web.json",
        ]))
        machine.wait_until_succeeds(detail, timeout=timeout)
        assert json.loads(machine.succeed(detail))["latest"] is None
        assert machine.succeed(trigger_from_form()).strip() == "303"
        check_run(web_profile)
        assert query(web_journal, "SELECT count(*) FROM hydra_eval_attempts") == "1"
        assert query(web_database, "SELECT count(*) FROM hydra_worker_executions") == "1"
        machine.succeed(f"systemctl stop {unit}.service")
        check_stopped(unit, ports=(3000, 8089))
        machine.succeed(health(50060))
        machine.succeed(health(50070))
        assert machine.succeed(inspect_units) == invocations
        machine.succeed("systemctl stop web-evaluator.service web-worker.service")
        check_stopped("web-worker")
        check_stopped("web-evaluator", ports=())

    with subtest("the ordinary worker reports a result and retains its hold"):
        ordinary, database, journal = configure_services("${ordinaryJobs}", "ordinary")
        refused = machine.fail(f"${hydra} {state}/deployment.json 2>&1")
        assert "requires allowUnsettledWorker=true" in refused, refused
        write_config("deployment", deployment | {"allowUnsettledWorker": True})
        machine.succeed("systemctl start ${name}.service")
        check_workers()
        assert machine.succeed(trigger_from_form()).strip() == "303"
        check_run(ordinary)
        held = "SELECT count(*) FROM hydra_reserved_grants WHERE slot_held = 1"
        assert query(database, held) == "1"
        claims = "SELECT count(*) FROM hydra_worker_launches WHERE state IN ('claimed', 'retired-claimed')"
        assert query(database, claims) == "1"

    with subtest("an unexpected web leader exit stops its remaining process group"):
        leader = machine.succeed("systemctl show --property MainPID --value ${name}.service").strip()
        (web_leader,) = machine.succeed(shlex.join([
            "${pkgs.procps}/bin/pgrep", "-P", leader, "-f", "/bin/hydra-web .*gateway.json",
        ])).splitlines()
        machine.succeed(shlex.join(["kill", "-KILL", web_leader]))
        machine.wait_until_succeeds("systemctl is-failed --quiet ${name}.service", timeout=timeout)
        check_stopped()
        assert query(database, held) == "1"
  '';
}
