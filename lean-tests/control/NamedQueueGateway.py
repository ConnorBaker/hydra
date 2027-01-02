"""Trigger a real gated Iets run and realize its early report through the named queue."""

from contextlib import ExitStack, closing, contextmanager, suppress
from http.client import HTTPConnection
import json
import os
from pathlib import Path
import runpy
import socket
import sqlite3
import subprocess
import sys


def fixture(helpers, gateway, evaluator, scheduler, worker, sqlite, iets, nix, nix_store, bash, system, directory,
            native=False, *, competition=None, alternate=None, restart=False, publication=None):
    common = runpy.run_path(helpers)
    stop, wait_for, request = common["stop"], common["wait_for"], common["request"]
    work = Path(directory).resolve(strict=True)
    root = work / "store"
    store = f"local?store={root}&state={work / 'state'}&log={work / 'log'}"
    env = os.environ | {
        "NIX_CONF_DIR": str(work / "nix-conf"), "NIX_USER_CONF_FILES": "", "NIX_PATH": "",
        "NIX_CONFIG": ("experimental-features = nix-command\nplugin-files =\nbuilders =\n"
                       "max-jobs = 1\nbuild-users-group =\nsandbox = false\nsubstitute = false\n"),
        "XDG_CACHE_HOME": str(work / "cache"), "IETS_OFFLINE": "1", "IETS_CACHE": "false", "IETS_PROGRESS": "false",
    }
    tail, build = work / "tail.nix", work / "build"
    for gate in (tail, build):
        os.mkfifo(gate)

    def release(gate):
        with open(os.open(gate, os.O_WRONLY | os.O_NONBLOCK), "w") as writer:
            print("true", file=writer)
        return True

    source = work / "job.nix"
    gated = f"""
      let job = derivation {{
        name = "scheduled-early";
        system = {json.dumps(system)};
        builder = {json.dumps(bash)};
        gate = {json.dumps(str(build))};
        args = [ "-c" ''
          set -eu
          exec 3<> "$gate"
          printf ready > "$gate.ready"
          IFS= read -r -t 60 release <&3
          test "$release" = true
          printf realized > "$out"
        '' ];
      }}; in {{
        inherit job;
        tail = assert import {json.dumps(str(tail))}; job;
      }}
    """
    if competition:
        env["NIX_REMOTE"] = store
        source.write_text(f"""{{ job = derivation {{
          name = "placed";
          system = {json.dumps(system)};
          builder = {json.dumps(bash)};
          args = [ "-c" "printf realized > $out" ];
        }}; }}""")
    else:
        source.write_text(gated)
    # Provision only the derivation. The evaluator must report this exact path.
    drv = subprocess.check_output([Path(nix).with_name("nix-instantiate"), "--store", store,
                                   "--eval-store", store, "-A", "job", source], env=env, text=True, timeout=15).strip()
    output = Path(subprocess.check_output([nix_store, "--store", store, "-q", "--outputs", drv],
                                          env=env, text=True, timeout=15).strip())
    assert not output.exists()
    with ExitStack() as stack:
        sockets = [stack.enter_context(socket.socket()) for _ in range(6 if competition else 4)]
        for listener in sockets:
            listener.bind(("127.0.0.1", 0))
        web, replacement, producer, builder, *extra = [listener.getsockname()[1] for listener in sockets]
    inputs = {"source": str(source), "evaluationArgs": ["--impure", "--workers", "1", "--no-instantiate"]}
    journal, ledger, registrations = work / "journal.sqlite", work / "ledger.sqlite", work / "registrations.sqlite"
    shared = {"pool": "queue", "resourceLimits": [{"name": "eval", "maximum": 1}, {"name": "build", "maximum": 1}]}
    if restart:
        shared["resourceLimits"][0]["maximum"] = 2

    def evaluator_settings(database, protected):
        profile = inputs | {"key": "jobs"}
        if alternate:
            profile = profile | {"bindingDescriptor": {"nixEvalJobs": alternate}}
        settings = {"iets": iets, "sqlite": sqlite, "journal": str(database), "profiles": [profile]}
        if protected:
            path = database.with_suffix(".json")
            path.write_text(json.dumps(settings))
            settings["prelaunchAuthority"] = subprocess.check_output(
                [evaluator, "--provision-journal", path], env=env, text=True, timeout=10).strip()
        return settings

    primary = evaluator_settings(journal, protected=not native)
    authority = primary.get("prelaunchAuthority", "journal")
    route = {"host": "127.0.0.1", "port": producer, "authority": authority}
    selection = {"name": ["job"], "output": "out"}
    scheduled: dict = shared | {"ledger": str(ledger), "evaluationPlacement": {
        "worker": "evaluator", "claimant": "7", "operation": "17", "demand": [{"name": "eval", "units": 1}]}}
    config = {
        "tools": {"iets": iets, "nix": nix, "nixStore": nix_store, "store": store, "storeDir": str(root)},
        "jobsets": [inputs | {"project": "demo", "name": "native", "selections": [selection]}],
        "remote": {
            "evaluator": route | {"iets": iets},
            "profiles": [{"project": "demo", "jobset": "native", "profile": "jobs"}],
            "registry": {"backend": "sqlite", "database": str(registrations), "executable": sqlite},
            "namedQueue": scheduled,
        },
    }
    queue: dict = shared | {
        "sqlite": sqlite, "ledger": str(ledger), "registrations": str(registrations),
        "evaluationScopes": ['["demo","native"]'],
        "evaluators": [route | {"claimant": "7", "trustDirectSuccess": True, "enablePrelaunch": not native}],
        "materialization": {"reportPage": 1, "selections": [selection | {
            "authority": authority, "profile": "jobs", "originStore": store, "storeDir": str(root),
            "placements": [{"id": "one", "worker": "native", "claimant": "19", "operation": "29",
                            "profile": "builder", "targetStore": store, "demand": [{"name": "build", "units": 1}]}]}]},
        "realizationWorkers": [{"host": "127.0.0.1", "port": builder, "claimant": "19"}],
    }
    if restart:
        # Materialization fixes its selection policy before the first report.
        # Provision the spare authority now but keep its journal offline.
        fresh = evaluator_settings(work / "successor.sqlite", True)
        successor = fresh["prelaunchAuthority"]
        assert successor != authority
        queue["evaluators"].append(queue["evaluators"][0] | {"authority": successor})
        rules = queue["materialization"]["selections"]
        rules.append(rules[0] | {"authority": successor})
    if competition:
        backup = evaluator_settings(work / "backup.sqlite", True)
        if alternate:
            config["remote"]["profiles"][0]["nixEvalJobs"] = alternate
        configure, exercise = competition
        configure(config, queue, backup["prelaunchAuthority"], *extra)
    if not (native or restart or competition):
        queue["registrationPageSize"] = 1
    schedule = work / "queue.json"
    schedule.write_text(json.dumps(queue))

    def once(command):
        subprocess.run([scheduler, command, schedule, "--once"], check=True, timeout=15, env=env)

    def rows(db, statement):
        with closing(sqlite3.connect(f"file:{db}?mode=ro", uri=True)) as connection:
            return connection.execute(statement).fetchall()

    with ExitStack() as stack:
        def start(program, settings, port, label, environment=env):
            path = work / f"{label}.json"
            path.write_text(json.dumps(settings))
            address = str(port) if program == gateway else f"127.0.0.1:{port}"
            log = stack.enter_context((work / f"{label}.log").open("w"))
            process = subprocess.Popen([program, path, address], env=environment, stdout=log, stderr=subprocess.STDOUT)
            stack.callback(stop, process)

            def ready():
                if process.poll() is not None:
                    raise RuntimeError((work / f"{label}.log").read_text())
                with socket.create_connection(("127.0.0.1", port), timeout=0.2):
                    return True

            wait_for(ready, label)
            return process

        def serve(settings, label):
            return start(evaluator, settings, producer, label, env | {"NIX_STORE_DIR": str(root)})

        listener = serve(primary, "evaluation")

        def cleanup():
            for gate in (build, tail):
                with suppress(OSError):
                    release(gate)

        if native:
            # The worker can be busy after the first advance. Revisit the
            # original grant without waiting for a journal seal or restart.
            del config["remote"]["namedQueue"]
            config["remote"].update({
                "reservations": {"pool": "native", "slots": 1},
                "realizationWorker": {"name": "native", "host": "127.0.0.1", "port": builder,
                                      "profiles": [{"key": "fixed", "derivationPath": drv, "outputName": "out",
                                                    "outputPath": str(output), "targetStore": store}]},
            })
            frontend = start(gateway, config, web, "gateway")
            agent = start(worker, {
                "nix": nix, "nixStore": nix_store,
                "ledger": {"database": str(registrations), "executable": sqlite, "pool": "native",
                           "slots": 1, "durableLaunches": True},
                "profiles": [{"key": "fixed", "derivationPath": drv, "outputName": "out", "outputPath": str(output),
                              "storeDir": str(root), "originStore": store, "targetStore": store}],
            }, builder, "worker")
            stack.callback(cleanup)
            assert request(web, "native-token")["accepted"]
            try:
                wait_for((work / "build.ready").exists, "native Nix build started")
            except RuntimeError:
                # Keep both gates closed while identifying the last durable step.
                print("Expected derivation", drv, file=sys.stderr)
                for label, process in (("evaluation", listener), ("gateway", frontend), ("worker", agent)):
                    print(label, process.poll(), (work / f"{label}.log").read_text()[-1500:], file=sys.stderr)
                for db, query in (
                    (journal, "SELECT next_ordinal, outcome FROM hydra_eval_attempts"),
                    (journal, "SELECT ordinal, report FROM hydra_eval_reports"),
                    (registrations, "SELECT request_id, ordinal FROM hydra_realization_intents"),
                    (registrations, "SELECT request_id, slot_held FROM hydra_reserved_grants"),
                    (registrations, "SELECT request_id, state FROM hydra_worker_launches"),
                ):
                    with suppress(sqlite3.Error):
                        print(query, str(rows(db, query))[:1500], file=sys.stderr)
                with suppress(OSError):
                    print("Latest", request(web), file=sys.stderr)
                raise
            state = "SELECT next_ordinal, outcome IS NULL FROM hydra_eval_attempts"
            assert rows(journal, state) == [(1, 1)]
            wait_for(lambda: request(web)["jobset"]["latest"]["builds"][0]["status"] == "pending",
                     "first native advance returned without a result")
            wait_for(lambda: release(build), "native build released")
            wait_for(lambda: output.read_text() == "realized", "native Nix result")

            def complete():
                latest = request(web)["jobset"]["latest"]
                return latest["builds"][0]["status"] == "succeeded"

            wait_for(complete, "native decision during open evaluation", seconds=12)
            assert rows(journal, state) == [(1, 1)]
            # Scalar direct execution has no whole-attempt attestation.
            # Retirement fences another launch but cannot release this hold.
            retirement = """SELECT l.state, g.slot_held FROM hydra_worker_launches l
                            JOIN hydra_reserved_grants g USING (request_id, generation, assignment)"""
            wait_for(lambda: rows(registrations, retirement) == [("retired-claimed", 1)],
                     "retired native launch remains charged", seconds=12)
            wait_for(lambda: release(tail), "native evaluator released")
            wait_for(lambda: request(web)["jobset"]["latest"]["status"] == "succeeded", "native sealed run")
            assert rows(registrations, retirement) == [("retired-claimed", 1)]
            return

        worker_settings = {
            "nix": nix, "nixStore": nix_store,
            "ledger": shared | {"backend": "named-sqlite", "database": str(ledger), "executable": sqlite,
                                "durableLaunches": True, "claimant": "19", "trustDirectSuccess": True},
            "launchScopes": [{"key": "builder", "originStore": store, "targetStore": store,
                              "storeDir": str(root), "systems": [system]}],
        }
        if competition:
            start(evaluator, backup, extra[0], "backup-evaluator", env | {"NIX_STORE_DIR": str(root)})
            start(gateway, config, web, "gateway")
            agents = {}
            for worker_route in queue["realizationWorkers"]:
                claimant = worker_route["claimant"]
                settings = worker_settings | {"ledger": worker_settings["ledger"] | {"claimant": claimant}}
                agents[claimant] = start(worker, settings, worker_route["port"], f"worker-{claimant}")
            exercise(config, queue, [journal, work / "backup.sqlite"], drv, output, rows, once, wait_for,
                     lambda token=None: request(web, token), lambda claimant: stop(agents[claimant]))
            assert agents["19"].poll() is None
            return

        # Both services must refuse a routed scalar ledger before trying
        # any SQL. Keep the named capacity, proposal and launch authority intact.
        service = {"service": "writer", "serviceFile": str(work / "unused.conf")}
        route_config = {"scope": "queue", "writers": [service | {"writer": "primary"}],
                        "postgres": service | {"service": "routes", "database": "routes",
                                               "systemId": 2, "dataSystemId": 1}}
        registry = {"backend": "postgres", "postgresRoute": route_config}
        bad_web = config | {"remote": config["remote"] | {"registry": registry}}
        bad_worker = worker_settings | {"ledger": worker_settings["ledger"] | {"postgresRoute": route_config}}
        for program, settings, address, reason in [
            (gateway, bad_web, str(web), "namedQueue requires SQLite and exclusive scheduler control"),
            (worker, bad_worker, f"127.0.0.1:{builder}", "named-sqlite requires durable launches without scalar slots or PostgreSQL"),
        ]:
            invalid = work / "rejected-route.json"
            invalid.write_text(json.dumps(settings))
            rejected = subprocess.run([program, invalid, address], env=env, capture_output=True,
                                      text=True, timeout=10)
            assert rejected.returncode != 0 and reason in rejected.stderr, rejected

        # This scheduler wakes on a pristine source before a gateway pins it.
        # A cached startup check must not authorize later enrollments.
        stray = work / "stray.sqlite"
        stray_settings = work / "stray.json"
        stray_settings.write_text(json.dumps(queue | {"ledger": str(stray), "interval": 100}))
        stray_log = stack.enter_context((work / "stray.log").open("w"))
        stale = subprocess.Popen([scheduler, "reconcile", stray_settings], env=env,
                                 stdout=stray_log, stderr=subprocess.STDOUT)
        stack.callback(stop, stale)
        wait_for(lambda: stray.exists() and rows(stray,
                 "SELECT name FROM sqlite_schema WHERE name='hydra_resource_worker_launch_authority'"),
                 "scheduler opened before gateway")
        first = start(gateway, config, web, "gateway")
        worker_settings["recordActivities"] = True
        worker_settings["retainObservations"] = True
        agent = start(worker, worker_settings, builder, "worker")

        def registrations_snapshot():
            return rows(registrations, "SELECT invocation, scope, trigger, submission, binding FROM hydra_jobset_runs")

        def check_holds(port, expected):
            with closing(HTTPConnection("127.0.0.1", port, timeout=4)) as client:
                client.request("GET", "/api/v1/operations")
                response = client.getresponse()
                assert response.status == 200, response.status
                ops = json.load(response)["operations"]
            assert ops.get("realizationChecks") is None and ops.get("resources") is None, ops
            if expected is None:
                assert ops.get("realizationHolds") is None, ops
            else:
                assert ops["realizationRoutes"] == ["19"], ops
                assert ops["realizationHolds"] == [{"claimant": "19", "held": expected}], ops

        def exchange(port, path, data, expected):
            # A failed first response may still have committed the run. Never
            # retry here, since a successful replay could hide that failure.
            with closing(HTTPConnection("127.0.0.1", port, timeout=4)) as client:
                client.request("POST" if data is not None else "GET", "/api/v1/jobsets/demo/native/" + path,
                               json.dumps(data) if data is not None else None, {"Content-Type": "application/json"})
                response = client.getresponse()
                body = response.read()
            if response.status != expected:
                label = "gateway" if port == web else "replacement"
                log = (work / f"{label}.log").read_text()[-1500:]
                raise AssertionError((label, data, response.status, body, registrations_snapshot(), log))
            return json.loads(body)

        def trigger(port, *, force=False):
            return exchange(port, "trigger", {"triggerId": "browser-token", "force": force}, 409 if force else 202)

        stack.callback(cleanup)
        check_holds(web, None)
        assert not registrations_snapshot()
        first_trigger = trigger(web)
        assert isinstance(first_trigger.get("epoch"), str) and first_trigger["epoch"], first_trigger
        created = {"accepted": True, "durable": True, "replayed": False, "runId": 1, "epoch": first_trigger["epoch"]}
        replay = created | {"replayed": True}
        assert first_trigger == created
        retained = registrations_snapshot()
        ((invocation, scope, token, submission, binding),) = retained
        assert (invocation, scope, token, submission) == (1, b'["demo","native"]', b"browser-token", b"false")
        launch = json.loads(binding)
        assert first_trigger["epoch"] == launch["producer"]["historyEpoch"]
        assert launch["evaluationPlacement"] == scheduled["evaluationPlacement"]
        assert launch["source"] == str(source) and launch["arguments"] == [*inputs["evaluationArgs"], str(source)]
        assert launch["selections"] == [selection] and launch["producer"]["authority"] == authority
        stop(first)
        wait_for(lambda: "different named ledger" in (work / "stray.log").read_text(),
                 "pre-existing scheduler rechecked the ledger pin")
        stop(stale)
        assert not rows(stray, "SELECT operation FROM hydra_resource_reserved_grants")
        scheduled["evaluationPlacement"]["operation"] = "999"
        scheduled["resultWorkers"] = [queue["realizationWorkers"][0] | {"timeoutMs": 1000}]
        scheduled["readActivities"] = True
        scheduled["readRouteHolds"] = True
        scheduled["schedulerRoster"] = {k: queue[k] for k in
                                        ("ledger", "registrations", "pool", "resourceLimits", "realizationWorkers")}
        frontend = start(gateway, config, replacement, "replacement")
        assert registrations_snapshot() == retained
        assert trigger(replacement) == replay
        assert registrations_snapshot() == retained
        assert trigger(replacement, force=True)["code"] == "trigger_conflict"
        assert registrations_snapshot() == retained
        assert rows(journal, "SELECT invocation FROM hydra_eval_attempts") == []

        def latest():
            return request(replacement)["jobset"]["latest"]

        once("reconcile")
        once("execute-evaluations")
        state = "SELECT next_ordinal, outcome IS NULL FROM hydra_eval_attempts WHERE invocation='1' AND number='0'"
        wait_for(lambda: rows(journal, state) == [(1, 1)], "early Iets report")
        once("execute-evaluations")
        check_holds(replacement, 0)
        early = latest()
        assert early["evaluation"]["status"] == "pending" and len(early["builds"]) == 1, early
        assert early["builds"][0]["derivationPath"] == drv and not output.exists(), early

        # The replacement changed the placement operation. Recover both the
        # original grant and the distinct producer token from the first run.
        run = str(invocation)
        placement = launch["evaluationPlacement"]
        producer_binding = launch["producer"]
        operation = bytes(producer_binding["operation"])
        profile = bytes(producer_binding["journalSource"])
        assert len(operation) == 32 and producer_binding["profile"] == "jobs"
        assert json.loads(profile) == inputs | {"profile": "jobs", "executable": iets}
        attributed = b"\0hydra.jobset-operation.v1" + operation + profile
        grants = """SELECT request_id, generation, operation, claimant, expected, assignment, slot_held, descriptor
                    FROM hydra_resource_reserved_grants ORDER BY request_id"""
        (evaluation_grant,) = rows(ledger, grants)
        assert evaluation_grant[:-1] == (run, "0", placement["operation"], placement["claimant"], None, "0", 1)
        charged = json.loads(evaluation_grant[-1])
        assert charged["demand"] == placement["demand"]
        assert json.loads(charged["work"]) == {
            "invocation": run, "attempt": "0", "authority": authority, "profile": producer_binding["profile"],
            "operation": list(operation), "profileBinding": profile.decode(), "requiresAuthority": True,
        }
        assert rows(journal, "SELECT invocation, number, source FROM hydra_eval_attempts") == [(run, "0", attributed)]
        reports = "SELECT invocation, number, ordinal, report FROM hydra_eval_reports"
        ((parent, number, ordinal, line),) = rows(journal, reports)
        assert (parent, number, ordinal) == (run, "0", 0)
        report = json.loads(line)
        assert report["attrPath"] == selection["name"] and report["drvPath"] == drv
        assert report["outputs"] == {"out": str(output)}
        intents = """SELECT request_id, invocation, attempt_number, job_name, selection, ordinal, evidence
                     FROM hydra_realization_intents"""
        ((key, parent, number, name, selected, position, evidence),) = rows(registrations, intents)
        assert (parent, number, json.loads(name), selected.decode(), position) == (run, "0", ["job"], "out", str(ordinal))
        recorded = "SELECT request_id, generation, operation, ordinal, name, report FROM hydra_queue_report_rows"
        assert rows(ledger, recorded) == [(run, "0", placement["operation"], str(ordinal), name, line)]
        registered = json.loads(evidence)
        assert registered["headlessReport"] == selection | {
            "invocation": run, "attempt": "0", "ordinal": str(ordinal), "operation": placement["operation"],
            "assignment": "0", "authority": authority, "binding": attributed.hex(), "originStore": store,
            "derivation": drv, "outputs": [["out", str(output)]],
        }
        (offer,) = registered["placements"]
        (rule,) = queue["materialization"]["selections"][0]["placements"]
        for field in ("id", "worker", "claimant", "operation", "demand"):
            assert offer[field] == rule[field]
        assert offer["descriptor"].startswith("hydra-realization:1:")
        assert json.loads(offer["descriptor"].removeprefix("hydra-realization:1:")) == {
            "derivationPath": drv, "outputName": "out", "outputPath": str(output), "profile": "builder",
            "originStore": store, "targetStore": store, "storeDir": str(root),
        }
        once("reconcile")
        # SQLite stores registration IDs biased into its signed integer range.
        request_id = str(2**63 + key)
        original, realization = rows(ledger, grants)
        assert original == evaluation_grant
        assert realization[:-1] == (request_id, "0", offer["operation"], offer["claimant"], None, "0", 1)
        assert json.loads(realization[-1]) == {"work": offer["descriptor"], "demand": offer["demand"]}
        check_holds(replacement, 1)  # Granted before worker dispatch.
        once("execute-realizations")
        wait_for((work / "build.ready").exists, "Nix builder entered the derivation")
        assert rows(ledger, "SELECT request_id, generation, assignment, state FROM hydra_resource_worker_launches") == [
            (request_id, "0", "0", "claimed")]
        claims = "SELECT operation, slot_held FROM hydra_resource_reserved_grants ORDER BY operation"
        assert rows(ledger, claims) == [("17", 1), ("29", 1)]
        check_holds(replacement, 1)
        claimed = latest()["builds"][0]
        assert claimed["status"] == "pending" and "claimed launch permission" in claimed["message"], claimed
        assert claimed["reportedPath"] is None and claimed["outputPath"] is None and claimed["worker"] is None
        assert claimed["activities"] is None, claimed
        once("execute-realizations")
        wait_for(lambda: release(build), "builder released")

        def succeeded():
            once("execute-realizations")
            return latest()["builds"][0]["status"] == "succeeded"

        wait_for(succeeded, "charged worker completed the early output")
        assert output.read_text() == "realized"
        assert rows(journal, state) == [(1, 1)] and rows(ledger, claims) == [("17", 1), ("29", 0)]

        check_holds(replacement, 0)  # The evaluator still has its separate hold.

        def check_result(run, observed, *, trace=False, invocation=1):
            assert run["id"] == invocation, run
            (result,) = run["builds"]
            assert result["status"] == "succeeded" and result["selection"] == selection, result
            assert result["derivationPath"] == drv and result["reportedPath"] == str(output), result
            assert result["publication"] is None, result
            assert result["outputPath"] == (str(output) if observed else None), result
            assert result["worker"] == ("claimant 19" if observed else None), result
            # The gate was entered by a fresh local build with substitution disabled.
            if trace:
                step = {"kind": "build", "subject": drv, "closed": True,
                        "provider": None, "status": None, "elapsedMs": None, "observedElapsedMs": None}
                assert step in (result["activities"] or []), result
            else:
                assert result["activities"] is None, result
            diagnostic = "Worker-observed result. Current availability and retention are unverified."
            assert result["message"] == (diagnostic if observed else None), result

        pending = latest()
        assert pending["status"] == "pending" and pending["evaluation"]["status"] == "pending", pending
        check_result(pending, True, trace=True)

        def restart_after_loss():
            """Keep the admitted prefix and charge while a separate invocation rebuilds the same output."""
            def snapshot():
                return {table: set(rows(db, f"SELECT * FROM hydra_{table}")) for db, tables in (
                    (registrations, ["jobset_runs", "realization_intents"]),
                    (ledger, ["resource_reserved_requests", "resource_reserved_grants", "resource_reserved_charges",
                              "resource_worker_launches", "queue_report_rows", "queue_report_cursor"]),
                ) for table in tables}

            original = snapshot()
            epoch = request(replacement)["jobset"]["epoch"]
            assert epoch == launch["producer"]["historyEpoch"]
            command = {"triggerId": "retry", "force": False, "epoch": epoch, "runId": 1}
            # Changing the placement operation alone still targets the old journal.
            assert exchange(replacement, "restart", command, 409)["code"] == "trigger_conflict"
            stop(frontend)
            stop(agent)
            listener.kill()
            listener.wait(timeout=10)
            # The blocked Iets reader can outlive its listener. Give the
            # successor a separate pipe even though its profile is identical.
            wait_for(lambda: release(tail), "orphaned Iets sibling released")
            tail.unlink()
            os.mkfifo(tail)
            journal.unlink()
            for suffix in ("-wal", "-shm", "-journal"):
                Path(str(journal) + suffix).unlink(missing_ok=True)
            subprocess.run([nix_store, "--store", store, "--delete", output], env=env, check=True, timeout=15)
            (work / "build.ready").unlink()
            assert not output.exists()

            new_journal = Path(fresh["journal"])
            serve(fresh, "successor")
            assert not rows(new_journal, "SELECT * FROM hydra_eval_attempts")
            remote = config["remote"]
            remote["retainedEvaluators"] = [route]
            remote["evaluator"]["authority"] = successor
            start(worker, worker_settings, builder, "cold-worker")

            def conflict(body, path="restart"):
                assert exchange(web, path, body, 409)["code"] == "trigger_conflict"

            def detail(history_epoch, invocation):
                page = exchange(web, f"runs/{history_epoch}/{invocation}", None, 200)
                assert (page["project"], page["name"], page["epoch"]) == ("demo", "native", history_epoch)
                assert page["run"]["id"] == invocation and page["run"]["source"] == str(source)
                return page

            def prior():
                page = detail(epoch, 1)
                assert "parent" not in page
                run = page["run"]
                assert run["evaluation"]["status"] == "pending", run
                assert "wrong evaluator authority" in run["evaluation"]["message"], run
                check_result(run, False)
                return run

            changed = config["jobsets"][0] | {"selections": [selection | {"name": ["tail"]}]}
            other = start(gateway, config | {"jobsets": [changed]}, web, "changed")
            conflict(command)
            stop(other)
            cold = start(gateway, config, web, "cold")
            previous = prior()
            assert trigger(web) == replay
            conflict(command | {"epoch": "20" if epoch != "20" else "21"})
            conflict(command | {"runId": 2})
            conflict(command | {"triggerId": "browser-token"})
            assert snapshot() == original
            response = exchange(web, "restart", command, 202)
            assert response == created | {"runId": 2, "epoch": response["epoch"]}
            stop(cold)
            start(gateway, config, web, "reopened")
            # A fresh reader follows the latest run before any command replay.
            latest_job = request(web)["jobset"]
            child_epoch = latest_job["epoch"]
            assert latest_job["latest"]["id"] == 2
            parent = {"epoch": epoch, "id": 1}
            assert detail(child_epoch, 2)["parent"] == parent
            assert prior() == previous
            assert exchange(web, "restart", command, 202) == response | {"replayed": True}
            conflict(command | {"force": True})
            conflict(command | {"epoch": response["epoch"], "runId": 2})
            conflict({"triggerId": "retry", "force": False}, "trigger")
            first_row, second_row = sorted(registrations_snapshot())
            assert [first_row] == retained and second_row[:3] == (2, scope, b"retry")
            assert json.loads(second_row[3]) == {"epoch": epoch, "runId": 1, "force": False}
            fresh_launch = json.loads(second_row[4])
            for key in ("source", "arguments", "selections"):
                assert fresh_launch[key] == launch[key]
            fresh_producer = fresh_launch["producer"]
            assert child_epoch == response["epoch"] == fresh_producer["historyEpoch"] != epoch
            assert fresh_producer["authority"] == successor
            assert fresh_producer["journalSource"] == launch["producer"]["journalSource"]
            assert fresh_producer["operation"] != launch["producer"]["operation"]
            assert not rows(new_journal, "SELECT * FROM hydra_eval_attempts")
            once("reconcile")
            assert rows(ledger, claims) == [("17", 1), ("29", 0), ("999", 1)]

            def advance():
                # The old authority still fails on each sweep.
                result = subprocess.run([scheduler, "execute-evaluations", schedule, "--once"],
                                        capture_output=True, text=True, timeout=15, env=env)
                assert result.returncode > 0 and "wrong evaluator authority" in result.stderr, result
                assert "held evaluation 1:0:17:" in result.stderr and "evaluation reports 1:0:17:" in result.stderr

            advance()
            wait_for(lambda: release(tail), "successor Iets sibling released")
            sealed = "SELECT invocation,number,source,next_ordinal,outcome FROM hydra_eval_attempts"
            binding = b"\0hydra.jobset-operation.v1" + bytes(fresh_producer["operation"] + fresh_producer["journalSource"])
            wait_for(lambda: rows(new_journal, sealed) == [("2", "0", binding, 2, b'"completed"')], "successor sealed")
            advance()
            cursor = "SELECT next_ordinal,report_count FROM hydra_queue_report_cursor WHERE request_id='2'"
            if rows(ledger, cursor) != [("2", "2")]:
                advance()
            assert rows(ledger, cursor) == [("2", "2")]
            once("reconcile")
            once("execute-realizations")
            wait_for((work / "build.ready").exists, "successor Nix build")
            wait_for(lambda: release(build), "successor Nix builder released")

            def done():
                once("execute-realizations")
                run = request(web)["jobset"]["latest"]
                return run if run["status"] == "succeeded" else None

            result = wait_for(done, "successor evaluation and build accounted")
            assert result["id"] == 2 and result["source"] == str(source)
            assert result["evaluation"]["status"] == "succeeded" and output.read_text() == "realized"
            check_result(result, True, trace=True, invocation=2)
            child = detail(child_epoch, 2)
            assert child["parent"] == parent and child["run"] == result
            assert prior() == previous
            final = snapshot()
            assert all(original[key] <= final[key] for key in original)
            assert rows(ledger, claims) == [("17", 1), ("29", 0), ("29", 0), ("999", 0)]
            assert len(final["resource_worker_launches"]) == 2
            intents = "SELECT request_id,evidence FROM hydra_realization_intents ORDER BY invocation"
            first, second = rows(registrations, intents)
            citation = json.loads(second[1])["headlessReport"]
            assert citation["authority"] == successor and citation["binding"] == binding.hex()
            assert (citation["invocation"], citation["operation"], citation["assignment"]) == ("2", "999", "0")
            assert final["resource_reserved_charges"] == {
                ("1", "0", "17", b"eval", 1), ("2", "0", "999", b"eval", 1),
                (str(2**63 + first[0]), "0", "29", b"build", 1), (str(2**63 + second[0]), "0", "29", b"build", 1),
            }
            assert trigger(web) == replay
            assert exchange(web, "restart", command, 202) == response | {"replayed": True}
            once("reconcile")
            advance()
            once("execute-realizations")
            assert snapshot() == final
            assert rows(new_journal, sealed) == [("2", "0", binding, 2, b'"completed"')]
            assert request(web)["jobset"]["latest"] == result

            # The preceding run is a sibling, so linking to the last row would be wrong.
            sibling = exchange(web, "restart", command | {"triggerId": "another-retry"}, 202)
            assert sibling["runId"] == 3 and not sibling["replayed"]
            assert detail(sibling["epoch"], 3)["parent"] == parent
            assert detail(child_epoch, 2) == child
            assert prior() == previous

        if restart:
            return restart_after_loss()

        wait_for(lambda: release(tail), "Iets sibling released")
        wait_for(lambda: rows(journal, state) == [(2, 0)], "sealed Iets journal")
        # Change only the listener behind the gateway's existing address.
        # Both replacements have the identical sealed attempt and reports,
        # including the original source and operation. Neither owns the route.
        stop(listener)
        for label, protected, reason in (("foreign", True, "wrong evaluator authority"),
                                         ("legacy", False, "ReadPageAtAuthority")):
            database = work / f"{label}.sqlite"
            settings = evaluator_settings(database, protected)
            assert settings.get("prelaunchAuthority") != authority
            listener = serve(settings, label)
            with closing(sqlite3.connect(database)) as target, target:
                target.execute("ATTACH DATABASE ? AS original", (str(journal),))
                for table in ("hydra_eval_attempts", "hydra_eval_reports"):
                    target.execute(f"INSERT INTO main.{table} SELECT * FROM original.{table}")
            assert rows(database, state) == [(2, 0)]
            observed = latest()["evaluation"]
            assert observed["status"] == "pending" and reason in observed["message"], observed
            assert rows(ledger, claims) == [("17", 1), ("29", 0)]
            stop(listener)
        serve(primary, "restored")
        once("execute-evaluations")
        once("reconcile")
        wait_for(lambda: latest()["status"] == "succeeded", "accounted terminal run")
        assert rows(ledger, claims) == [("17", 0), ("29", 0)]
        assert trigger(replacement) == replay
        assert registrations_snapshot() == retained
        check_result(latest(), True, trace=True)

        # The same completed invocation still yields its checked output without an activity read.
        scheduled["readRetainedObservations"] = True
        scheduled.pop("readActivities")
        plain = start(gateway, config, web, "without-activities")
        check_result(request(web)["jobset"]["latest"], True)
        stop(plain)

        if publication:
            # Read only a provisioned historical occurrence. The worker and
            # checkpoint are real. The peer supplies synthetic retention.
            lean, peer = publication
            ack = work / "ack"
            sidecar, calls = work / "ack.publication", work / "ack.calls"
            ((history, scope),) = rows(ledger, """SELECT lower(hex(l.identity)), lower(hex(w.identity))
                FROM hydra_resource_reserved_lineage l JOIN hydra_resource_worker_scope w USING(singleton)""")
            with socket.socket() as channel:
                channel.bind(("127.0.0.1", 0))
                port = channel.getsockname()[1]
            receiver = subprocess.Popen([lean, "--run", peer, sqlite, registrations, ledger,
                                         history, scope, ack, str(port)], env=env)
            stack.callback(stop, receiver)

            def listening():
                assert receiver.poll() is None
                with socket.create_connection(("127.0.0.1", port), timeout=0.2):
                    return True

            wait_for(listening, "named publication receiver")
            epoch = launch["producer"]["historyEpoch"]
            config["remote"]["namedPublication"] = {
                "receiver": "receiver", "host": "127.0.0.1", "port": port, "maxBytes": 1048576, "deadlineMs": 2000,
                "acknowledgements": [{"project": "demo", "jobset": "native", "invocation": "1",
                                      "job": selection["name"], "output": "out", "path": str(ack)}],
            }
            enabled = start(gateway, config, web, "with-receiver")
            receiver_config = config["remote"].pop("namedPublication")

            def historical(address=web):
                page = exchange(address, f"runs/{epoch}/1", None, 200)
                assert (page["project"], page["name"], page["epoch"]) == ("demo", "native", epoch)
                run = page["run"]
                assert run["id"] == 1 and run["source"] == str(source), run
                return run["builds"]

            worker_only = request(web)["jobset"]["latest"]
            check_result(worker_only, True)
            (row,) = worker_only["builds"]
            exchange(web, f"runs/{int(epoch) + 1}/1", None, 404)
            exchange(web, f"runs/{epoch}/2", None, 404)
            assert not calls.exists()
            enriched = row | {"message": None, "publication": {
                "destination": "receiver", "retained": True, "message": None}}
            actual = historical()
            assert actual == [enriched], actual
            assert calls.read_text() == "call\n"
            saved_event = sidecar.read_bytes()
            sidecar.unlink()
            assert historical() == [row]
            for field in ("epoch", "placement", "winner", "selection", "ordinal"):
                event = json.loads(saved_event)
                if field == "epoch":
                    event["registration"]["producer"]["historyEpoch"] = str(int(epoch) + 1)
                elif field == "placement":
                    event["registration"]["evaluationPlacement"]["operation"] = "999"
                elif field == "winner":
                    event["winner"]["assignment"] = 1
                elif field == "selection":
                    event["request"]["selection"]["trigger"] = "another-token"
                else:
                    event["evidence"]["ordinal"] = "1"
                sidecar.write_text(json.dumps(event, separators=(",", ":"), sort_keys=True))
                assert historical() == [row], field
            assert calls.read_text() == "call\n"
            sidecar.write_bytes(saved_event)
            assert historical() == [enriched] and calls.read_text() == "call\ncall\n"
            stop(enabled)

        # The same successful assignment is still in the live worker cache.
        # A gateway without an eligible route cannot recover its local reply.
        routes = scheduled.pop("resultWorkers")
        fallback = start(gateway, config, web, "without-results")
        check_result(request(web)["jobset"]["latest"], False)
        stop(fallback)
        scheduled["resultWorkers"] = [queue["realizationWorkers"][0] | {"claimant": "18"}]
        wrong = start(gateway, config, web, "other-claimant")
        check_result(request(web)["jobset"]["latest"], False)
        stop(wrong)

        # The replacement gateway still reads the live worker. The second
        # reader also has permission to look up the retained dispatch.
        scheduled.update(resultWorkers=routes, readActivities=True)
        start(gateway, config, web, "retained")
        def saved():
            return request(web)["jobset"]["latest"]
        check_result(saved(), True, trace=True)
        @contextmanager
        def missing_observation():
            with closing(sqlite3.connect(ledger)) as db:
                with db:
                    db.execute("CREATE TEMP TABLE archive AS SELECT * FROM hydra_resource_worker_observations")
                    deleted = db.execute("DELETE FROM hydra_resource_worker_observations").rowcount
                    assert deleted == 1
                try:
                    yield
                finally:
                    with db:
                        db.execute("INSERT INTO hydra_resource_worker_observations SELECT * FROM archive")

        # Removing the row alone permits the live probe.
        with missing_observation():
            check_result(saved(), True, trace=True)
        # A malformed observation must not be patched up from a different
        # source, even while the original live worker can still answer.
        [(reply,)] = rows(ledger, "SELECT reply FROM hydra_resource_worker_observations")
        with closing(sqlite3.connect(ledger)) as db, db:
            db.execute("UPDATE hydra_resource_worker_observations SET reply=X'01'")
        check_result(saved(), False)
        check_result(latest(), True, trace=True)
        with closing(sqlite3.connect(ledger)) as db, db:
            db.execute("UPDATE hydra_resource_worker_observations SET reply=?", (reply,))

        # A prior observation is no promise of continued availability.
        subprocess.run([nix_store, "--store", store, "--delete", output], env=env, check=True, timeout=15)
        assert not output.exists()
        check_result(latest(), True, trace=True)
        original = saved()["builds"]
        stop(agent)
        check_result(latest(), False)
        assert saved()["builds"] == original
        if publication:
            # The worker process and output are both gone. The same receiver
            # still answers only pinned Observe calls, with synthetic evidence.
            assert not output.exists() and agent.poll() is not None
            assert historical() == original  # No receiver hook on this gateway.
            history_port = common["allocate_port"]()

            def offline(label, queue_config):
                remote = config["remote"] | {"namedPublication": receiver_config, "namedQueue": queue_config}
                reader = start(gateway, config | {"remote": remote}, history_port, label)
                try:
                    return historical(history_port)
                finally:
                    stop(reader)

            archived = scheduled | {"readActivities": False}
            count = calls.read_text()
            assert count == "call\n" * 2

            def absent(label, settings):
                assert offline(label, settings) == [row | {
                    "worker": None, "outputPath": None, "message": None,
                }]
                assert calls.read_text() == count

            for label, denied in (
                ("no-retained", archived | {"readRetainedObservations": False}),
                ("no-route", archived | {"resultWorkers": []}),
                ("wrong-route", archived | {"resultWorkers": [routes[0] | {"claimant": "18"}]}),
            ):
                absent(label, denied)
            with missing_observation():
                absent("missing-observation", archived)
            assert offline("offline-publication", archived) == [enriched]
            assert calls.read_text() == count + "call\n"
            stop(receiver)
            assert offline("lost-receiver", archived) == [row]
            assert not output.exists() and agent.poll() is not None
        start(worker, worker_settings, builder, "worker-restarted")
        assert trigger(replacement) == replay
        final = latest()
        assert final["status"] == "succeeded", final
        check_result(final, False)
        recovered = saved()
        check_result(recovered, True, trace=True)
        assert recovered["builds"] == original
        assert not output.exists() and registrations_snapshot() == retained
        assert rows(ledger, claims) == [("17", 0), ("29", 0)]
        assert len(rows(registrations, "SELECT invocation FROM hydra_realization_intents")) == 1
        assert len(rows(ledger, "SELECT request_id FROM hydra_resource_worker_launches")) == 1

    # A fresh file at the identical path must not become a second authority
    # for already consumed launch permissions.
    ledger.rename(work / "original.sqlite")
    refused_scheduler = subprocess.run([scheduler, "reconcile", schedule, "--once"], capture_output=True,
                                      text=True, timeout=10, env=env)
    assert refused_scheduler.returncode != 0 and "different named ledger" in refused_scheduler.stderr, refused_scheduler
    assert not rows(ledger, "SELECT operation FROM hydra_resource_reserved_grants")
    refused = subprocess.run([gateway, work / "replacement.json", str(web)], capture_output=True,
                             text=True, timeout=10, env=env)
    assert refused.returncode != 0 and "different" in refused.stderr, refused
    assert registrations_snapshot() == retained


if __name__ == "__main__":
    native = Path(sys.argv[-1]) / "native"
    native.mkdir()
    fixture(*sys.argv[1:-3], native, native=True)
    recovery = Path(sys.argv[-1]) / "restart"
    recovery.mkdir()
    fixture(*sys.argv[1:-3], recovery, restart=True)
    fixture(*sys.argv[1:-3], sys.argv[-1], publication=sys.argv[-3:-1])
