"""Trigger a real gated Iets run and realize its early report through the named queue."""

from contextlib import ExitStack, closing, suppress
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
            native=False, *, competition=None, alternate=None):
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
    if competition:
        backup = evaluator_settings(work / "backup.sqlite", True)
        if alternate:
            config["remote"]["profiles"][0]["nixEvalJobs"] = alternate
        configure, exercise = competition
        configure(config, queue, backup["prelaunchAuthority"], *extra)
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
            assert rows(journal, state) == [("1", 1)]
            wait_for(lambda: request(web)["jobset"]["latest"]["builds"][0]["status"] == "pending",
                     "first native advance returned without a result")
            wait_for(lambda: release(build), "native build released")
            wait_for(lambda: output.read_text() == "realized", "native Nix result")

            def complete():
                latest = request(web)["jobset"]["latest"]
                return latest["builds"][0]["status"] == "succeeded"

            wait_for(complete, "native decision during open evaluation", seconds=12)
            assert rows(journal, state) == [("1", 1)]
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

        def trigger(port, *, force=False):
            # A failed first response may still have committed the run. Never
            # retry here, since a successful replay could hide that failure.
            data = json.dumps({"triggerId": "browser-token", "force": force})
            with closing(HTTPConnection("127.0.0.1", port, timeout=4)) as client:
                client.request("POST", "/api/v1/jobsets/demo/native/trigger", data, {"Content-Type": "application/json"})
                response = client.getresponse()
                body = response.read()
            if response.status != (409 if force else 202):
                label = "gateway" if port == web else "replacement"
                log = (work / f"{label}.log").read_text()[-1500:]
                raise AssertionError((label, data, response.status, body, registrations_snapshot(), log))
            return json.loads(body)

        stack.callback(cleanup)
        assert not registrations_snapshot()
        created = {"accepted": True, "durable": True, "replayed": False, "runId": 1}
        replay = created | {"replayed": True}
        assert trigger(web) == created
        retained = registrations_snapshot()
        ((invocation, scope, token, submission, binding),) = retained
        assert (invocation, scope, token, submission) == (1, b'["demo","native"]', b"browser-token", b"false")
        launch = json.loads(binding)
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
        start(gateway, config, replacement, "replacement")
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
        wait_for(lambda: rows(journal, state) == [("1", 1)], "early Iets report")
        once("execute-evaluations")
        early = latest()
        assert early["evaluation"]["status"] == "pending" and len(early["builds"]) == 1, early
        assert early["builds"][0]["derivationPath"] == drv and not output.exists(), early
        once("reconcile")
        once("execute-realizations")
        wait_for((work / "build.ready").exists, "Nix builder entered the derivation")
        claims = "SELECT operation, slot_held FROM hydra_resource_reserved_grants ORDER BY operation"
        assert rows(ledger, claims) == [("17", 1), ("29", 1)]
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
        assert rows(journal, state) == [("1", 1)] and rows(ledger, claims) == [("17", 1), ("29", 0)]
        def check_result(run, observed, *, trace=False):
            assert run["id"] == 1, run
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
        wait_for(lambda: release(tail), "Iets sibling released")
        wait_for(lambda: rows(journal, state) == [("2", 0)], "sealed Iets journal")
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
            assert rows(database, state) == [("2", 0)]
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
        # Removing the row alone permits the live probe.
        with closing(sqlite3.connect(ledger)) as db:
            with db:
                db.execute("CREATE TEMP TABLE archive AS SELECT * FROM hydra_resource_worker_observations")
                db.execute("DELETE FROM hydra_resource_worker_observations")
            check_result(saved(), True, trace=True)
            with db:
                db.execute("INSERT INTO hydra_resource_worker_observations SELECT * FROM archive")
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
    fixture(*sys.argv[1:-1], native, native=True)
    fixture(*sys.argv[1:])
