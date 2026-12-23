{
  system,
  nixpkgs,
  worker,
  leanPrograms,
  evidenced ? false,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  name = if evidenced then "hydra-managed-nix-evidence" else "hydra-managed-nix-worker";
  state = "/var/lib/${name}";
  port = 50070;
  workerBin = pkgs.lib.getExe worker;
  nix = "${pkgs.nix}/bin/nix";
  sqlite = "${pkgs.sqlite}/bin/sqlite3";
  systemdRun = "${pkgs.systemd}/bin/systemd-run";
  rejectBuildUnit = pkgs.writeShellScript "reject-hydra-build-unit" ''
    for argument in "$@"; do
      case "$argument" in
        --unit=hydra-build-*)
          printf '%s\n' "$argument" > "${state}/manager-rejected"
          exit 1
          ;;
      esac
    done
    exec ${systemdRun} "$@"
  '';
  driver = "${pkgs.lib.getExe leanPrograms.hydra-lean} --run ${./ManagedNixWorker.lean}";
  gatedInventorySqlite = pkgs.writeShellScript "sqlite-with-gated-worker-inventory" ''
    for argument in "$@"; do
      case "$argument" in
        *"JOIN hydra_worker_executions AS e USING (request_id, generation, assignment)"*"ORDER BY g.request_id, g.generation, g.assignment"*|\
        *"JOIN hydra_evidenced_worker_executions AS e USING (request_id, generation, assignment)"*"ORDER BY g.request_id, g.generation, g.assignment"*)
          if test -e "${state}/inventory-unavailable"; then
            printf '%s\n' unavailable >> "${state}/inventory-attempts"
            exit 1
          fi
          ;;
      esac
    done
    exec ${sqlite} "$@"
  '';
  reportProducer =
    scenario:
    pkgs.writeShellScript "managed-nix-${scenario}-report" ''
      exec ${pkgs.coreutils}/bin/cat "${state}/${scenario}-report.json"
    '';
  webReport = reportProducer "web";
  recoveryReport = reportProducer "web-recovery";
  scopedNix = pkgs.writeShellScript "nix-with-gated-descendant" ''
    set -eu
    args=("$@")
    ${pkgs.lib.optionalString evidenced ''
      # The managed command fixes its features explicitly. This fixture opts
      # its pinned Nix client into floating content-addressed derivations.
      for ((index = 0; index + 2 < ''${#args[@]}; index++)); do
        if [[ "''${args[index]}" = --option && "''${args[index + 1]}" = experimental-features ]]; then
          args[index + 2]="nix-command ca-derivations"
        fi
      done
    ''}
    for argument in "$@"; do
      if test "$argument" = build; then
        printf '%s\n' "$BASHPID" >> "${state}/build-invocations"
        (
          # Close the service's pipes, so only cgroup membership keeps it live.
          exec </dev/null >/dev/null 2>&1
          exec 4<> "${state}/descendant-release"
          printf '%s\n' "$BASHPID" > "${state}/descendant-started"
          IFS= read -r -t 85 release <&4
          test "$release" = release
          printf '%s\n' joined > "${state}/descendant-joined"
        ) &
        ${pkgs.lib.optionalString evidenced ''
          ${nix} "''${args[@]}" > "${state}/nix-report.json"
          exec ${pkgs.coreutils}/bin/cat "${state}/nix-report.json"
        ''}
        break
      fi
    done
    exec ${nix} "''${args[@]}"
  '';
  job = pkgs.writeText "managed-nix-worker-job.nix" ''
    { name ? "managed-nix-worker-output", fail ? false }:
    derivation {
      inherit name;
      system = "${system}";
      builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
      coreutils = builtins.storePath "${pkgs.coreutils}";
      allowSubstitutes = false;
      ${pkgs.lib.optionalString evidenced ''
        __contentAddressed = true;
        outputHashMode = "recursive";
        outputHashAlgo = "sha256";
      ''}
      args = [ "-c" ${builtins.toJSON ''
        set -eu
        "$coreutils/bin/mkfifo" "$PWD/release"
        exec 4<> "$PWD/release"
        IFS= read -r -t 85 release <&4
        test "$release" = release
        if test "$1" = failure; then
          exit 23
        fi
        printf '%s\n' 'completed by the original managed Nix executor' > "$out"
      ''} "managed-build" (if fail then "failure" else "success") ];
    }
  '';
  locateBuilder = pkgs.writeShellScript "find-scoped-nix-builder" ''
    set -eu
    unit="$1"
    scope="$(${pkgs.systemd}/bin/systemctl show --property=ControlGroup --value "$unit")"
    test -n "$scope"
    while read -r pid; do
      if test -p "/proc/$pid/root/build/release"; then
        printf '%s\n' "$pid"
        exit 0
      fi
    done < "/sys/fs/cgroup$scope/cgroup.procs"
    exit 1
  '';
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;

  nodes.machine = {
    virtualisation = {
      writableStore = true;
      memorySize = 2048;
      additionalPaths = [
        pkgs.bash
        pkgs.coreutils
      ]
      ++ (
        if evidenced then
          [
            leanPrograms.hydra-check-managed-nix-evidence
            leanPrograms.hydra-scheduler
          ]
        else
          [
            leanPrograms.hydra-lean
            leanPrograms.hydra-phase-collect
            leanPrograms.hydra-phase-forecast
            leanPrograms.hydra-lean-evaluator
            leanPrograms.hydra-web-gateway
          ]
      );
    };
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ] ++ pkgs.lib.optional evidenced "ca-derivations";
      sandbox = true;
      substitute = false;
      sandbox-build-dir = "/build";
    };
    systemd.services.${name} = {
      environment.TMPDIR = state;
      serviceConfig = {
        Type = "exec";
        ExecStart = "${workerBin} ${state}/worker.json 127.0.0.1:${toString port}";
      };
    };
  };

  testScript =
    if evidenced then
      import ./managed-nix-evidence-script.nix {
        inherit
          pkgs
          system
          name
          state
          port
          workerBin
          nix
          sqlite
          systemdRun
          scopedNix
          job
          locateBuilder
          gatedInventorySqlite
          leanPrograms
          ;
      }
    else
      ''
        import json
        import shlex
        from datetime import timedelta

        machine.start()
        timeout = timedelta(seconds=70)
        name = "${name}"
        state = "${state}"
        database = f"{state}/pool.sqlite"
        port = ${toString port}
        boundary = f"{state}/boundary"
        machine.succeed(f"install -d -m 0700 {state}")
        machine.succeed(f"${workerBin} --init-managed-nix {boundary}")
        machine.succeed(f"mkfifo -m 0600 {state}/descendant-release")

        drv = machine.succeed("${pkgs.nix}/bin/nix-instantiate --store local ${job}").strip()
        output = machine.succeed(f"${pkgs.nix}/bin/nix-store --store local --query --outputs {shlex.quote(drv)}").strip()
        output_file = shlex.quote(output)
        machine.fail(f"test -e {output_file}")
        ledger = {
            "executable": "${sqlite}", "database": database,
            "pool": name, "slots": 1, "durableLaunches": True,
        }
        managed_nix = {"directory": boundary, "systemdRun": "${systemdRun}"}
        config = {
            "nix": "${scopedNix}",
            "nixStore": "${pkgs.nix}/bin/nix-store",
            "ledger": ledger,
            "managedNix": managed_nix,
            "profiles": [{
                "key": "gated", "originStore": "local", "targetStore": "local",
                "derivationPath": drv, "outputName": "out", "outputPath": output,
            }],
        }

        def write_config(file, settings):
            machine.succeed(f"printf '%s\n' {shlex.quote(json.dumps(settings))} > {state}/{file}")

        config["profiles"][0]["targetStore"] = "daemon"
        write_config("unsupported.json", config)
        machine.succeed(
            f"! ${workerBin} {state}/unsupported.json 127.0.0.1:{port} 2>{state}/unsupported.log "
            f"&& grep -F 'managed Nix profiles require a prepared local store' {state}/unsupported.log",
            timeout=timeout,
        )
        config["profiles"][0]["targetStore"] = "local"
        write_config("worker.json", config | {"ledger": ledger | {"executable": "${gatedInventorySqlite}"}})

        def launch_descriptor(d, o):
            return "hydra-realization:1:" + json.dumps({
                "derivationPath": d, "originStore": "local", "outputName": "out",
                "outputPath": o, "profile": "gated", "storeDir": "/nix/store",
                "targetStore": "local",
            }, separators=(",", ":"), sort_keys=True)

        def control(mode, ledger_path=database, d=drv, o=output):
            args = [mode, str(port), "${sqlite}", ledger_path, name, d, o]
            machine.succeed(f"${driver} {shlex.join(args)}", timeout=timeout)

        def start_worker():
            machine.succeed(f"systemctl start {name}.service")
            machine.wait_for_open_port(port, timeout=timeout)
            return int(machine.succeed(f"systemctl show --property=MainPID --value {name}.service").strip())

        def unit_scope(directory):
            return "-".join(str(byte) for byte in json.loads(machine.succeed(f"cat {directory}/boundary.json")))

        scope = unit_scope(boundary)
        executor = f"hydra-executor-{scope}-11-0-0.service"
        build_unit = f"hydra-build-{scope}-11-0-0.service"
        original = start_worker()
        assert original > 0
        control("start")
        machine.wait_until_succeeds(f"${locateBuilder} {build_unit}", timeout=timeout)
        builder = machine.succeed(f"${locateBuilder} {build_unit}").strip()
        machine.succeed(f"systemctl is-active --quiet {executor} && systemctl is-active --quiet {build_unit}")
        with subtest("Record one interval while the sandboxed Nix builder waits on its FIFO"):
            def property_of_build(field):
                return machine.succeed(f"systemctl show --property={field} --value -- {build_unit}").strip()

            invocation = property_of_build("InvocationID")
            started = int(property_of_build("ExecMainStartTimestampMonotonic"))
            group = property_of_build("ControlGroup")
            assert started > 0 and group.endswith("/" + build_unit)
            clock = "${pkgs.python3}/bin/python3 -c 'import time; print(time.monotonic_ns() // 1000)'"
            cpu = f"awk '$1 == \"usage_usec\" {{print $2}}' /sys/fs/cgroup{group}/cpu.stat"
            recording = f"{state}/recording.json"
            request = {
                "boundary": boundary, "systemctl": "${pkgs.systemd}/bin/systemctl", "cgroupRoot": "/sys/fs/cgroup",
                "request": "11", "generation": "0", "operation": "14", "claimant": "17", "assignment": 0,
                "descriptor": launch_descriptor(drv, output), "worker": "local", "workKey": drv, "intervals": 1, "intervalMs": 50,
            }
            collect = f"${pkgs.lib.getExe leanPrograms.hydra-phase-collect} --recording {state}/collect.json"

            # Record this original launch independently and keep the same
            # evidence when the worker listener is replaced.
            boot = machine.succeed("cat /proc/sys/kernel/random/boot_id").strip()
            stat = "${pkgs.coreutils}/bin/stat"
            epoch = machine.succeed(f"{stat} -L -c %d:%i -- /sys/fs/cgroup{group}").strip()
            scope_id = f"{group.lstrip('/')}/@{boot}:{epoch}"
            population = {
                "provider": "linux-cgroup-v2", "identity": scope_id,
                "domain": "resourceGroup", "memoryBasis": "charged",
            }
            pin = {"stat": stat, "invocation": invocation, "scope": population, "launchUsec": started}
            request["pin"] = pin

            def reject_collection():
                machine.fail(f"{collect} > {state}/wrong.json 2> {state}/wrong.log", timeout=timeout)
                machine.succeed(f"test ! -s {state}/wrong.json && grep -F 'no exact managed admission' {state}/wrong.log")

            write_config("collect.json", request | {"descriptor": "other"})
            reject_collection()
            write_config("collect.json", request | {"pin": pin | {"launchUsec": started + 1}})
            machine.fail(f"{collect} > {state}/wrong.json", timeout=timeout)
            machine.succeed(f"test ! -s {state}/wrong.json")
            write_config("collect.json", request)
            initial = int(machine.succeed(cpu))
            before = int(machine.succeed(clock))
            machine.succeed(f"{collect} > {recording}", timeout=timeout)
            after = int(machine.succeed(clock))
            final = int(machine.succeed(cpu))
            assert property_of_build("InvocationID") == invocation
            assert machine.succeed(f"${locateBuilder} {build_unit}").strip() == builder
            record = json.loads(machine.succeed(f"cat {recording}"))
            profile = record["profile"]
            assert record["unit"] == build_unit and record["reference"] == "launch"
            assert record["stopped"] == "sampleLimit" and profile["kind"] == "realization"
            assert profile["clock"] == "elapsed" and profile["scope"] == population
            assert profile["execution"] == {
                "authority": machine.succeed(f"cat {boundary}/boundary.json").strip(),
                "attempt": "11/0", "occurrence": "11-0-0",
            }
            citation = profile["citation"]
            assert citation["build"] == invocation and citation["worker"] == "local" and citation["key"] == drv
            point, = profile["points"]
            width = point["runningUsec"]
            first = started + record["offsetUsec"]
            assert started <= before <= first < first + width <= after
            assert 0 <= point["cpuUsec"] <= final - initial
            assert point["memoryBytes"] > 0 and point["runnableMilli"] is None
        control("retire-active")

        machine.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {name}.service")
        machine.wait_until_succeeds(f"systemctl is-failed --quiet {name}.service", timeout=timeout)
        machine.succeed(f"systemctl is-active --quiet {executor} && systemctl is-active --quiet {build_unit}")
        assert machine.succeed(f"${locateBuilder} {build_unit}").strip() == builder
        replacement = start_worker()
        assert replacement > 0 and replacement != original
        assert property_of_build("InvocationID") == invocation
        with subtest("The original pinned build meter survives listener replacement"):
            resumed = json.loads(machine.succeed(collect, timeout=timeout))
            assert resumed["profile"]["scope"] == population and resumed["profile"]["execution"] == profile["execution"]
            assert resumed["profile"]["citation"]["build"] == invocation
            assert resumed["stopped"] == "sampleLimit" and resumed["reference"] == "launch"
            assert resumed["offsetUsec"] >= record["offsetUsec"] + width
            assert resumed["profile"]["points"][0]["cpuUsec"] is not None
        control("live")
        machine.fail(f"test -e {boundary}/11-0-0.quiescence")
        machine.fail(f"test -e {output_file}")

        machine.succeed(f"printf 'release\n' > /proc/{builder}/root/build/release", timeout=timeout)
        machine.wait_until_succeeds(f"test -f {output_file} && test -s {state}/descendant-started", timeout=timeout)
        machine.wait_until_succeeds(
            f'test "$(systemctl show --property=MainPID --value {build_unit})" = 0',
            timeout=timeout,
        )
        machine.succeed(f"systemctl is-active --quiet {build_unit}")
        machine.fail(f"test -e {boundary}/11-0-0.quiescence")
        control("live")
        with subtest("Retired successful work settles when periodic inventory becomes available"):
            machine.succeed(f"touch {state}/inventory-unavailable")
            machine.wait_until_succeeds(f"test -s {state}/inventory-attempts", timeout=timeout)
            machine.succeed(f"printf 'release\n' > {state}/descendant-release", timeout=timeout)
            machine.wait_until_succeeds(f"test -e {boundary}/11-0-0.quiescence", timeout=timeout)
            machine.fail(f"systemctl is-active --quiet {build_unit}")
            machine.succeed(f"test -s {state}/descendant-joined")
            assert machine.succeed(f"cat {output_file}") == "completed by the original managed Nix executor\n"

            count = f"${pkgs.coreutils}/bin/wc -l < {state}/inventory-attempts"
            blocked = int(machine.succeed(count))
            machine.wait_until_succeeds(f'test "$({count})" -gt {blocked}', timeout=timeout)
            slot = shlex.join(["${sqlite}", "-readonly", "-batch", "-noheader", "-cmd", ".timeout 5000",
                               database, "SELECT slot_held FROM hydra_reserved_grants"])
            assert machine.succeed(slot).strip() == "1"
            machine.succeed(f"rm {state}/inventory-unavailable")
            machine.wait_until_succeeds(f"{slot} | grep -x 0", timeout=timeout)
            control("joined")

        with subtest("Replay the measured interval after the original occurrence has settled"):
            reject_collection()
            # The idle baseline is a fixture input. Align the first reading to a
            # slot boundary, then move it one microsecond into the same slot.
            lag = record["offsetUsec"]
            offset = width - lag % width
            slots = (offset + lag) // width + 1
            cut = citation["recordedAtMs"]
            grid = {
                "originMs": cut, "slotUsec": width, "slots": slots, "clock": "elapsed",
                "series": [
                    {"worker": "local", "metric": metric, "limit": limit, "held": [0] * slots,
                     "measurement": {"domain": "resourceGroup", "memoryBasis": "charged"}}
                    for metric, limit in [("cpuMilli", 10000), ("memoryBytes", 2**31)]
                ],
            }

            def project(delay):
                offer = {
                    "request": "next", "alternative": "local", "worker": "local", "workKey": drv,
                    "kind": "realization", "reference": "launch", "offsetUsec": delay,
                    "profile": citation, "execution": profile["execution"], "maxAgeMs": 0,
                }
                write_config("replay.json", {
                    "history": "managed-nix", "recordings": [recording], "cutMs": cut,
                    "grid": grid, "offers": [offer],
                })
                return json.loads(machine.succeed(
                    f"${pkgs.lib.getExe leanPrograms.hydra-phase-forecast} {state}/replay.json", timeout=timeout,
                ))

            projected = project(offset)
            row, = projected["offers"]
            dimensions = [
                "phase:" + json.dumps(["local", [metric, slots - 1]], separators=(",", ":"))
                for metric in ("cpuMilli", "memoryBytes")
            ]
            assert [r["name"] for r in projected["resources"]] == dimensions
            assert row["charges"] == [(point["cpuUsec"] * 1000 + width - 1) // width, point["memoryBytes"]]
            assert projected["alignment"][0]["alignedUsec"] == lag + offset
            partial = project(offset + 1)
            assert not partial["resources"] and not partial["offers"]
            for dimension in dimensions:
                assert any(issue["request"] == "next" and issue["dimension"] == dimension and
                           issue["reason"] == "slot lacks full recorded coverage or a required reading"
                           for issue in partial["issues"])

        def exercise_web_realization(scenario, producer, replace_supervisor):
            machine.succeed(f"systemctl stop {name}.service")
            machine.succeed(f"rm {state}/descendant-started {state}/descendant-joined")
            before = machine.succeed(f"cat {state}/build-invocations").splitlines()
            web_database = f"{state}/{scenario}.sqlite"
            web_boundary = f"{state}/{scenario}-boundary"
            machine.succeed(f"${workerBin} --init-managed-nix {web_boundary}")
            web_drv = machine.succeed(
                f"${pkgs.nix}/bin/nix-instantiate --store local ${job} --argstr name managed-nix-{scenario}-output"
            ).strip()
            web_output = machine.succeed(
                f"${pkgs.nix}/bin/nix-store --store local --query --outputs {shlex.quote(web_drv)}"
            ).strip()
            web_output_file = shlex.quote(web_output)
            assert web_drv != drv and web_output != output
            machine.fail(f"test -e {web_output_file}")
            worker_profile = {
                "key": "web-managed", "originStore": "local", "targetStore": "local",
                "derivationPath": web_drv, "outputName": "out", "outputPath": web_output,
            }
            write_config("worker.json", config | {
                "ledger": ledger | {"database": web_database},
                "managedNix": managed_nix | {"directory": web_boundary},
                "profiles": [worker_profile],
            })
            web_worker = start_worker()

            evaluator_port, gateway_port = 50071, 8089
            write_config(f"{scenario}-report.json", {"attrPath": ["job"], "drvPath": web_drv, "outputs": {"out": web_output}})
            write_config(f"{scenario}-evaluator.json", {
                "iets": producer, "sqlite": "${sqlite}", "journal": f"{state}/{scenario}-reports.sqlite",
                "profiles": [{"key": "web-evaluation", "source": "${job}"}],
            })
            write_config(f"{scenario}-gateway.json", {
                "tools": {"iets": producer, "nix": "${nix}", "nixStore": "${pkgs.nix}/bin/nix-store",
                          "store": "local", "storeDir": "/nix/store"},
                "jobsets": [{"project": "managed", "name": scenario, "source": "${job}",
                             "selections": [{"name": ["job"], "output": "out"}]}],
                "remote": {
                    "evaluator": {"authority": f"{scenario}-evaluator", "host": "127.0.0.1", "port": evaluator_port},
                    "profiles": [{"project": "managed", "jobset": scenario, "profile": "web-evaluation"}],
                    "registry": {"backend": "sqlite", "executable": "${sqlite}", "database": web_database},
                    "reservations": {"pool": name, "slots": 1},
                    "realizationWorker": {"name": "managed", "host": "127.0.0.1", "port": port,
                                          "profiles": [worker_profile]},
                },
            })

            def start_service(label, program, address, probe_port):
                machine.succeed(shlex.join([
                    "${systemdRun}", "--unit", label, "--property=Type=exec", f"--setenv=TMPDIR={state}",
                    "--setenv=PATH=${pkgs.gzip}/bin",
                    program, f"{state}/{label}.json", str(address),
                ]), timeout=timeout)
                machine.wait_for_open_port(probe_port, addr="127.0.0.1", timeout=timeout)

            start_service(f"{scenario}-evaluator", "${pkgs.lib.getExe leanPrograms.hydra-lean-evaluator}", f"127.0.0.1:{evaluator_port}", evaluator_port)
            start_service(f"{scenario}-gateway", "${pkgs.lib.getExe leanPrograms.hydra-web-gateway}", gateway_port, gateway_port)
            url = f"http://127.0.0.1:{gateway_port}/api/v1/jobsets/managed/{scenario}"
            curl = ["${pkgs.curl}/bin/curl", "--fail-with-body", "--silent", "--show-error", "--max-time", "5"]
            trigger = shlex.join([*curl, "--header", "Content-Type: application/json", "--data",
                                  json.dumps({"force": False, "triggerId": "web-realization"}), url + "/trigger"])
            receipt = json.loads(machine.succeed(trigger, timeout=timeout))
            assert receipt["durable"] and not receipt["replayed"], receipt

            def ledger_query(statement):
                return shlex.join(["${sqlite}", "-readonly", "-batch", "-noheader", "-cmd", ".timeout 5000",
                                   web_database, statement])

            occurrence_query = ledger_query("SELECT CAST(occurrence AS TEXT) FROM hydra_worker_executions")
            machine.wait_until_succeeds(f"{occurrence_query} | grep -Ex '[0-9]+-[0-9]+-[0-9]+'", timeout=timeout)
            occurrence = machine.succeed(occurrence_query, timeout=timeout).strip()
            web_unit = f"hydra-build-{unit_scope(web_boundary)}-{occurrence}.service"
            machine.wait_until_succeeds(f"${locateBuilder} {web_unit}", timeout=timeout)
            web_builder = machine.succeed(f"${locateBuilder} {web_unit}").strip()
            started = machine.succeed(f"cat {state}/build-invocations").splitlines()
            assert len(started) == len(before) + 1 and started[:-1] == before, started
            held_and_evidence = ledger_query(
                "SELECT g.slot_held, COALESCE(CAST(e.quiet_evidence AS TEXT), 'unconfirmed') "
                "FROM hydra_reserved_grants AS g JOIN hydra_worker_executions AS e "
                "USING (request_id, generation, assignment)"
            )
            assert machine.succeed(held_and_evidence).strip() == "1|unconfirmed"

            if replace_supervisor:
                machine.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {name}.service")
                machine.wait_until_succeeds(f"systemctl is-failed --quiet {name}.service", timeout=timeout)
                assert machine.succeed(f"${locateBuilder} {web_unit}").strip() == web_builder
                replacement_worker = start_worker()
                assert replacement_worker > 0 and replacement_worker != web_worker
                assert machine.succeed(f"${locateBuilder} {web_unit}").strip() == web_builder
                assert machine.succeed(held_and_evidence).strip() == "1|unconfirmed"

            machine.succeed(f"printf 'release\n' > /proc/{web_builder}/root/build/release", timeout=timeout)
            machine.wait_until_succeeds(f"test -f {web_output_file} && test -s {state}/descendant-started", timeout=timeout)
            machine.wait_until_succeeds(
                f'test "$(systemctl show --property=MainPID --value {web_unit})" = 0', timeout=timeout,
            )
            machine.succeed(f"systemctl is-active --quiet {web_unit}")
            machine.fail(f"test -e {web_boundary}/{occurrence}.quiescence")
            assert machine.succeed(held_and_evidence).strip() == "1|unconfirmed"

            machine.succeed(f"printf 'release\n' > {state}/descendant-release", timeout=timeout)
            machine.wait_until_succeeds(f"test -f {web_boundary}/{occurrence}.quiescence", timeout=timeout)
            machine.wait_until_succeeds(f"{held_and_evidence} | grep -Fx '0|whole-action-joined'", timeout=timeout)
            machine.succeed(f"test -s {state}/descendant-joined")
            machine.fail(f"systemctl is-active --quiet {web_unit}")
            read = shlex.join([*curl, url])
            complete = shlex.join(["${pkgs.jq}/bin/jq", "-e", '.jobset.latest.status == "succeeded"'])
            machine.wait_until_succeeds(f"{read} | {complete}", timeout=timeout)
            run = json.loads(machine.succeed(read, timeout=timeout))["jobset"]["latest"]
            assert run["id"] == receipt["runId"], run
            build, = run["builds"]
            assert build["status"] == "succeeded" and build["outputPath"] == web_output and build["worker"] == "managed", build
            assert machine.succeed(held_and_evidence).strip() == "0|whole-action-joined"
            assert machine.succeed(f"cat {state}/build-invocations").splitlines() == started
            assert machine.succeed(f"cat {web_output_file}") == "completed by the original managed Nix executor\n"
            machine.succeed(f"systemctl stop {scenario}-gateway.service {scenario}-evaluator.service", timeout=timeout)

        with subtest("Web native realization releases capacity after the whole build cgroup closes"):
            exercise_web_realization("web", "${webReport}", False)

        with subtest("Web recovers the selected result and releases capacity after managed supervisor loss"):
            exercise_web_realization("web-recovery", "${recoveryReport}", True)

        with subtest("Managed recovery reaps a joined failed command while its logical outcome stays pending"):
            machine.succeed(f"systemctl stop {name}.service")
            machine.succeed(f"rm {state}/descendant-started {state}/descendant-joined")
            before = machine.succeed(f"cat {state}/build-invocations").splitlines()
            failure_database = f"{state}/failure.sqlite"
            failure_boundary = f"{state}/failure-boundary"
            machine.succeed(f"${workerBin} --init-managed-nix {failure_boundary}")
            failed_drv = machine.succeed(
                "${pkgs.nix}/bin/nix-instantiate --store local ${job} "
                "--argstr name managed-nix-worker-failed-output --arg fail true"
            ).strip()
            failed_output = machine.succeed(
                f"${pkgs.nix}/bin/nix-store --store local --query --outputs {shlex.quote(failed_drv)}"
            ).strip()
            write_config("worker.json", config | {
                "ledger": ledger | {"database": failure_database},
                "managedNix": managed_nix | {"directory": failure_boundary},
                "profiles": [config["profiles"][0] | {"derivationPath": failed_drv, "outputPath": failed_output}],
            })
            old = start_worker()
            control("start", failure_database, failed_drv, failed_output)
            failure_unit = f"hydra-build-{unit_scope(failure_boundary)}-11-0-0.service"
            machine.wait_until_succeeds(f"${locateBuilder} {failure_unit}", timeout=timeout)
            failure_builder = machine.succeed(f"${locateBuilder} {failure_unit}").strip()
            machine.succeed(f"printf 'release\n' > /proc/{failure_builder}/root/build/release", timeout=timeout)
            machine.wait_until_succeeds(
                f'test "$(systemctl show --property=MainPID --value {failure_unit})" = 0',
                timeout=timeout,
            )
            machine.succeed(f"systemctl is-active --quiet {failure_unit}")
            machine.fail(f"test -e {shlex.quote(failed_output)}")
            machine.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {name}.service")
            machine.wait_until_succeeds(f"systemctl is-failed --quiet {name}.service", timeout=timeout)
            assert start_worker() != old
            machine.succeed(f"systemctl is-active --quiet {failure_unit}")
            control("failed-running", failure_database, failed_drv, failed_output)
            receipt_file = f"{failure_boundary}/11-0-0.quiescence"
            machine.fail(f"test -e {receipt_file}")
            machine.succeed(f"printf 'release\n' > {state}/descendant-release", timeout=timeout)
            machine.wait_until_succeeds(f"test -e {receipt_file}", timeout=timeout)
            machine.succeed(f"test -s {state}/descendant-joined")
            sealed = json.loads(json.loads(machine.succeed(f"cat {receipt_file}"))["result"])
            assert sealed["exitCode"] > 0 and sealed["work"]["derivationPath"] == failed_drv, sealed
            released = shlex.join(["${sqlite}", "-readonly", "-batch", "-noheader", "-cmd", ".timeout 5000",
                                   failure_database, "SELECT slot_held FROM hydra_reserved_grants"])
            machine.wait_until_succeeds(f"{released} | grep -x 0", timeout=timeout)
            control("failed-reaped", failure_database, failed_drv, failed_output)
            machine.fail(f"test -e {shlex.quote(failed_output)}")
            assert machine.succeed(f"cat {state}/build-invocations").splitlines()[:-1] == before

        with subtest("An unconfirmed build service call keeps the exact capacity hold"):
            machine.succeed(f"systemctl stop {name}.service")
            before = machine.succeed(f"cat {state}/build-invocations").splitlines()
            rejected_database = f"{state}/manager-rejected.sqlite"
            rejected_boundary = f"{state}/manager-rejected-boundary"
            machine.succeed(f"${workerBin} --init-managed-nix {rejected_boundary}")
            write_config("worker.json", config | {
                "ledger": ledger | {"database": rejected_database},
                "managedNix": {"directory": rejected_boundary, "systemdRun": "${rejectBuildUnit}"},
                "profiles": [config["profiles"][0] | {"derivationPath": failed_drv, "outputPath": failed_output}],
            })
            old = start_worker()
            control("start", rejected_database, failed_drv, failed_output)
            machine.wait_until_succeeds(f"test -s {state}/manager-rejected", timeout=timeout)
            machine.succeed(f"test -e {rejected_boundary}/11-0-0.decision")
            machine.succeed(f"systemctl kill --kill-whom=main --signal=SIGKILL {name}.service")
            machine.wait_until_succeeds(f"systemctl is-failed --quiet {name}.service", timeout=timeout)
            assert start_worker() != old
            control("failed-running", rejected_database, failed_drv, failed_output)
            machine.fail(f"test -e {rejected_boundary}/11-0-0.quiescence")
            assert machine.succeed(f"cat {state}/build-invocations").splitlines() == before
      '';
}
