{
  system,
  nixpkgs,
  localHydra,
  evaluator,
  worker,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  state = "/var/lib/hydra-local-test";
  name = "hydra-local-test";
  hydra = pkgs.lib.getExe localHydra;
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
    output = profile["outputPath"]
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
    gateway = {
        "tools": {"store": "local"},
        "jobsets": [{
            "project": "local", "name": "fixture", "source": "${jobs}", "evaluationArgs": args,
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
    write_config("gateway", gateway)

    health_probe = "${pkgs.lib.getExe pkgs.grpc-health-probe}"
    def health(number):
        return shlex.join([health_probe, f"-addr={loopback}:{number}"])

    with subtest("standalone role commands remain available"):
        machine.succeed("${workerBin} --help")
        machine.succeed(shlex.join([
            "${pkgs.systemd}/bin/systemd-run", "--unit=standalone-hydra-evaluator", "--property=Type=exec",
            "${evaluatorBin}", f"{state}/evaluator.json", f"{loopback}:50061",
        ]))
        machine.wait_until_succeeds(health(50061), timeout=timeout)
        machine.succeed("systemctl stop standalone-hydra-evaluator.service")

    curl = ["${pkgs.curl}/bin/curl", "--fail-with-body", "--silent", "--show-error", "--max-time", "5"]
    url = "http://127.0.0.1:3000/jobset/local/fixture"
    detail = shlex.join(curl + ["--header", "Accept: application/json", url])

    def check_run(expected_output):
        machine.wait_until_succeeds(
            detail + " | ${pkgs.jq}/bin/jq -e '.latest.status == \"succeeded\"'", timeout=timeout,
        )
        run = json.loads(machine.succeed(detail))["latest"]
        (build,) = run["builds"]
        assert build["worker"] == "local-worker" and build["outputPath"] == expected_output, run
        return run["id"]

    def trigger_from_form():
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

    def check_stopped():
        processes = "/sys/fs/cgroup/system.slice/${name}.service/cgroup.procs"
        machine.wait_until_succeeds(f"test ! -e {processes} || ! grep -q '[0-9]' {processes}", timeout=timeout)
        for number in (3000, 8089, 50060, 50070):
            command = shlex.join(["${pkgs.iproute2}/bin/ss", "-Hln", "sport", "=", f":{number}"])
            machine.wait_until_succeeds(f'test -z "$({command})"', timeout=timeout)

    def stop_bundle():
        machine.succeed("systemctl stop ${name}.service")
        check_stopped()

    with subtest("one launcher owns the web and native worker processes"):
        machine.succeed("systemctl start ${name}.service")
        check_workers()
        assert json.loads(machine.succeed(detail))["latest"] is None
        output_message = machine.fail(f"${hydra} {state}/deployment.json 2>&1")
        assert "already owns" in output_message, output_message
        trigger = trigger_from_form()
        assert machine.succeed(trigger).strip() == "303"
        run_id = check_run(output)
        assert machine.succeed(shlex.join(["cat", output])) == "built through the local Hydra worker\n"
        assert query(journal, "SELECT count(*) FROM hydra_eval_attempts") == "1"
        assert query(database, "SELECT count(*) FROM hydra_worker_executions") == "1"
        boundary_id = machine.succeed(f"cat {boundary}/boundary.json")

    with subtest("stopping and restarting the launcher preserves exact worker receipts"):
        stop_bundle()
        machine.succeed("systemctl start ${name}.service")
        check_workers()
        assert check_run(output) == run_id
        assert machine.succeed(trigger).strip() == "303"
        assert check_run(output) == run_id
        assert machine.succeed(f"cat {boundary}/boundary.json") == boundary_id
        assert query(journal, "SELECT count(*) FROM hydra_eval_attempts") == "1"
        assert query(database, "SELECT count(*) FROM hydra_worker_executions") == "1"
        stop_bundle()

    with subtest("the ordinary worker reports a result and retains its hold"):
        ordinary = cold_profile("${ordinaryJobs}")
        database = f"{state}/ordinary-control.sqlite"
        journal = f"{state}/ordinary-evaluator.sqlite"
        write_config("worker", {
            "ledger": quota | {"database": database, "durableLaunches": True}, "profiles": [ordinary],
        })
        write_config("evaluator", {
            "journal": journal, "profiles": [evaluation | {"source": "${ordinaryJobs}"}],
        })
        gateway["jobsets"][0]["source"] = "${ordinaryJobs}"
        gateway["remote"]["registry"]["database"] = database
        gateway["remote"]["realizationWorker"]["profiles"] = [ordinary]
        write_config("gateway", gateway)
        refused = machine.fail(f"${hydra} {state}/deployment.json 2>&1")
        assert "requires allowUnsettledWorker=true" in refused, refused
        write_config("deployment", deployment | {"allowUnsettledWorker": True})
        machine.succeed("systemctl start ${name}.service")
        check_workers()
        assert machine.succeed(trigger_from_form()).strip() == "303"
        check_run(ordinary["outputPath"])
        assert machine.succeed(shlex.join(["cat", ordinary["outputPath"]])) == "built through the local Hydra worker\n"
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
