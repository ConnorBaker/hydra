"""Replay browser triggers through independent and attached registration listeners."""

from contextlib import ExitStack, closing
from copy import deepcopy
import gzip
import json
import os
from pathlib import Path
import runpy
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


def ports(count):
    with ExitStack() as stack:
        sockets = [stack.enter_context(socket.socket()) for _ in range(count)]
        for listener in sockets:
            listener.bind(("127.0.0.1", 0))
        return [listener.getsockname()[1] for listener in sockets]


def until(observe, note):
    deadline = time.monotonic() + 10
    while time.monotonic() < deadline:
        try:
            if result := observe():
                return result
        except (OSError, KeyError, TypeError):
            pass
        time.sleep(0.05)
    raise RuntimeError(note)


def ready(process, port):
    def probe():
        if process.poll() is not None:
            raise AssertionError("listener exited before accepting connections")
        with socket.create_connection(("127.0.0.1", port), timeout=0.25):
            return True

    until(probe, f"listener at {port} never became ready")


def stop(process):
    if process.poll() is None:
        process.terminate()
        try:
            process.wait(timeout=3)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait(timeout=3)


def run(helpers, gateway, evaluator, registry, sqlite, nix_eval_jobs=None, iets=None):
    directory = Path(tempfile.mkdtemp(prefix="trigger-gateway-", dir=os.environ["TMPDIR"])).resolve()
    print(f"Trigger registry gateway fixture: {directory}", flush=True)
    database = directory / "gateway.sqlite"
    launches = directory / "launches"
    source_file = directory / "input.nix"
    source_file.write_text(
        '{ "one.job" = derivation { name = "test"; system = "x86_64-linux"; builder = "/bin/sh"; }; }'
    )
    source = str(source_file)
    options = ["--workers", "1", "--no-instantiate"]

    def instrument(name, executable, arguments, *, log=launches, resume=None):
        sample = json.dumps({"attrPath": ["one.job"], "drvPath": "test.drv", "outputs": {"out": None}})
        program = directory / name
        program.write_text(
            f"#!{sys.executable}\n"
            "import os, sys, time\n"
            f"assert sys.argv[1:] == {arguments!r}\n"
            f"with open({str(log)!r}, 'a') as log:\n"
            f"    print({name!r}, file=log)\n"
            f"resume = {str(resume) if resume else None!r}\n"
            "deadline = time.monotonic() + 60\n"
            "while resume and not os.path.exists(resume):\n"
            "    if time.monotonic() >= deadline: sys.exit(1)\n"
            "    time.sleep(0.05)\n"
            f"executable = {executable!r}\n"
            "if executable:\n"
            "    os.execv(executable, [executable, *sys.argv[1:]])\n"
            f"print({sample!r})\n"
        )
        program.chmod(0o700)
        return str(program)

    producer = instrument("iets", iets, ["eval-jobs", *options, source])
    replacement = instrument("nix-eval-jobs", nix_eval_jobs, [*options, source])
    primary, secondary, unrelated, web, evaluation, new_evaluation, invalid_web, relay = ports(8)
    authority = "configured-shared-trigger-journal"
    label = "demo"
    trigger = "exact retry"
    config = {
        "tools": {"iets": producer, "nix": producer, "nixStore": producer,
                  "store": "daemon", "storeDir": "/nix/store"},
        "jobsets": [{"project": label, "name": "jobs", "enabled": True, "source": source, "evaluationArgs": options,
                     "selections": [{"name": ["unreported"], "output": "out"}]}],
        "remote": {
            "registry": {"backend": "sqlite", "database": str(database), "executable": sqlite},
            "triggerRegistry": {"authority": authority, "listeners": [{"port": primary}, {"port": secondary}]},
            "evaluator": {"authority": "fixture-evaluator", "host": "127.0.0.1", "port": evaluation,
                          "iets": producer},
            "retainedEvaluators": [{"authority": "next-evaluator", "host": "127.0.0.1", "port": new_evaluation}],
            "profiles": [{"project": label, "jobset": "jobs", "profile": "jobs"}],
            "evaluationAdmission": {"pool": "keep-this-policy", "slots": 1},
        },
    }

    def request(token=None, *, suffix=""):
        url = f"http://127.0.0.1:{web}/api/v1/jobsets/{label}/jobs{suffix}"
        body = None
        if token is not None:
            url += "/trigger"
            body = json.dumps({"triggerId": token, "force": False}).encode()
        with urlopen(Request(url, body, {"Content-Type": "application/json"}), timeout=5) as response:
            return json.load(response)

    def rows(path=database):
        return subprocess.check_output(
            [sqlite, "-readonly", "-cmd", ".timeout 1000", path,
             "SELECT invocation || ':' || lower(hex(binding)) FROM hydra_jobset_runs ORDER BY invocation"],
            text=True, timeout=3,
        ).splitlines()

    def accounted(run, invocation):
        # Both journals seal successfully without the selected output. Only
        # accounting for the whole journal makes that omission conclusive.
        return (run["id"] == invocation and run["evaluation"]["status"] == "succeeded"
                and run["status"] == "failed" and run["builds"] == [])

    def accounted_epoch(invocation):
        jobset = request()["jobset"]
        return accounted(jobset["latest"], invocation) and jobset["epoch"]

    def historical(epoch, invocation):
        return request(suffix=f"/runs/{epoch}/{invocation}")["run"]

    with ExitStack() as stack:
        def launch(executable, settings, bind, name):
            file = directory / f"{name}.json"
            file.write_text(json.dumps(settings))
            log = stack.enter_context((directory / f"{name}.log").open("w"))
            process = subprocess.Popen([executable, file, str(bind)], stdout=log, stderr=subprocess.STDOUT)
            stack.callback(stop, process)
            return process

        def listener(name, port, storage=database):
            settings = {"backend": "sqlite", "authority": authority, "executable": sqlite,
                        "database": str(storage), "colocatedGateway": True}
            process = launch(registry, settings, f"127.0.0.1:{port}", name)
            ready(process, port)
            return process

        def refused(settings, name, diagnostic):
            process = launch(gateway, settings, invalid_web, name)
            status = process.wait(timeout=8)
            output = (directory / f"{name}.log").read_text()
            assert status != 0 and diagnostic in output, (
                f"{name} expected refusal containing {diagnostic!r}, got exit {status} and {output!r}"
            )

        def refused_policy(settings, name):
            # Check the same ledger without a listener startup probe that
            # can fail before the gateway reaches the policy comparison.
            direct = deepcopy(settings)
            del direct["remote"]["triggerRegistry"]
            refused(direct, name, "cannot change its evaluator admission policy: different")

        # Lose the actual Ensure reply after the SQLite commit. Use one
        # listener until both its process and the calling gateway are gone.
        def one(path, query):
            with closing(sqlite3.connect(path.as_uri() + "?mode=ro", uri=True)) as db:
                row, = db.execute(query)
                return row

        def registration(path=database):
            return one(path, "SELECT invocation, scope, trigger, submission, binding FROM hydra_jobset_runs")

        # The first gateway run pins the ledger before probing its listener.
        independent = deepcopy(config)
        remote = independent["remote"]
        ledger_db = directory / "ledger.sqlite"
        registry_db = directory / "independent.sqlite"
        del remote["triggerRegistry"]
        remote["registry"]["database"] = str(ledger_db)
        alternate = "alternate-owner"
        ranges = [{"authority": authority, "first": 51, "last": 60},
                  {"authority": alternate, "first": 61, "last": 70}]
        observed = directory / "independent-launches"
        resume = directory / "independent-resume"
        gated = instrument("independent-iets", iets, ["eval-jobs", *options, source], log=observed, resume=resume)
        remote["evaluator"].update(authority="independent-evaluator", iets=gated)
        owners = [{"project": "tools", "jobset": "other", "authority": alternate},
                  {"project": "demo", "jobset": "jobs", "authority": authority}]
        remote["independentRegistry"] = {
            "scopeOwners": owners,
            "authority": authority, "host": "127.0.0.1", "port": primary, "invocationRanges": ranges,
        }
        for name, entries, diagnostic in [
            ("null", None, "invalid scopeOwners"),
            ("duplicate", owners + [owners[0] | {"authority": authority}], "duplicate jobset scope"),
            ("unknown", [owners[0] | {"authority": "absent"}, owners[1]], "known registry authority"),
            ("foreign", [owners[0] | {"authority": authority}], "outside the configured registry scope"),
            ("unowned", owners[:1], "no scope assigned"),
        ]:
            invalid = deepcopy(independent)
            invalid["remote"]["independentRegistry"]["scopeOwners"] = entries
            refused(invalid, f"independent-{name}", diagnostic)
        bootstrap = launch(gateway, independent, invalid_web, "independent-before-provision")
        assert bootstrap.wait(timeout=8) != 0
        ledger, = one(ledger_db, "SELECT lower(hex(identity)) FROM hydra_scoped_reserved_evaluation_lineage")
        binding, = one(ledger_db, "SELECT binding FROM hydra_web_evaluator_pool")
        settings = {
            "backend": "sqlite", "authority": authority, "database": str(registry_db), "executable": sqlite,
            "invocationRanges": ranges, "admissionPolicy": {"ledger": ledger, "quota": json.loads(binding)["quota"]},
        }
        assert settings["admissionPolicy"]["quota"]["scopeOwners"] == owners[::-1]
        owners.reverse()
        setup = directory / "independent-setup.json"
        setup.write_text(json.dumps(settings))
        subprocess.run([registry, "--initialize", setup], check=True, timeout=8)

        settings["admissionPolicy"]["quota"]["scopeOwners"].reverse()
        other = deepcopy(settings)
        other_db = directory / "alternate.sqlite"
        other.update(authority=alternate, database=str(other_db))
        setup.write_text(json.dumps(other))
        subprocess.run([registry, "--initialize", setup], check=True, timeout=8)
        peer = launch(registry, other, f"127.0.0.1:{unrelated}", "independent-peer")
        ready(peer, unrelated)

        def restart(port, stage):
            remote["independentRegistry"]["port"] = port
            writer = launch(registry, settings, f"127.0.0.1:{port}", f"independent-listener-{stage}")
            ready(writer, port)
            caller = launch(gateway, independent, web, f"independent-caller-{stage}")
            ready(caller, web)
            return writer, caller

        def submit(replayed):
            answer = request(trigger)
            assert answer["accepted"] and answer["replayed"] == replayed and answer["runId"] == 51, answer

        writer, caller = restart(primary, "offline")
        submit(False)
        stop(caller)
        stop(writer)
        retained = registration(registry_db)
        assert retained[:4] == (51, b'["demo","jobs"]', trigger.encode(), b"false")
        producer_info = json.loads(retained[4])["producer"]
        assert producer_info["authority"] == "independent-evaluator" and producer_info["profile"] == "jobs"
        operation = bytes(producer_info["operation"])
        profile = bytes(producer_info["journalSource"])
        assert len(operation) == 32 and json.loads(profile)["source"] == source
        attempt = ("51", "0", b"\x00hydra.jobset-operation.v1" + operation + profile)
        owner_query = "SELECT first_id, last_id, binding FROM hydra_jobset_allocation"
        assignment = one(registry_db, owner_query)
        assert assignment[:2] == (51, 60)
        for name in ["omitted", "changed"]:
            route = deepcopy(independent)
            listener_config = deepcopy(settings)
            for fields in [route["remote"]["independentRegistry"], listener_config["admissionPolicy"]["quota"]]:
                if name == "omitted":
                    del fields["scopeOwners"]
                else:
                    next(x for x in fields["scopeOwners"] if x["authority"] == alternate)["jobset"] = "changed"
            refused(route, f"map-{name}", "cannot change its evaluator admission policy")
            rejected = launch(registry, listener_config, f"127.0.0.1:{primary}", f"listener-{name}")
            assert rejected.wait(timeout=8) != 0
            assert "missing or changed SQLite trigger registration assignment" in (
                directory / f"listener-{name}.log").read_text()
            assert registration(registry_db) == retained and one(registry_db, owner_query) == assignment
        writer, caller = restart(primary, "recovered")
        submit(True)
        assert registration(registry_db) == retained and not rows(ledger_db)

        # Admission has its own history. While a real producer is blocked,
        # replace both the registration listener and the calling gateway.
        journal = directory / "independent-journal.sqlite"
        agent = launch(evaluator, {"iets": gated, "sqlite": sqlite, "journal": str(journal),
                       "profiles": [{"key": "jobs", "source": source, "evaluationArgs": options}]},
                       f"127.0.0.1:{evaluation}", "independent-worker")

        def journal_entry():
            return one(journal, "SELECT invocation, number, source, outcome FROM hydra_eval_attempts")

        def charge():
            return one(ledger_db, """
                SELECT g.request_id, g.generation, g.operation, g.claimant, g.expected, g.assignment,
                       g.descriptor, g.slot_held, r.state, r.winning_operation
                FROM hydra_scoped_reserved_evaluation_grants g
                JOIN hydra_scoped_reserved_evaluation_requests r USING (request_id, generation)
            """)

        def intact():
            assert registration(registry_db) == retained and not rows(ledger_db)
            assert one(registry_db, owner_query) == assignment
            assert journal_entry() == attempt + (None,)
            assert charge() == held
            assert one(ledger_db, "SELECT lower(hex(identity)) FROM hydra_scoped_reserved_evaluation_lineage") == (ledger,)
            assert one(ledger_db, "SELECT binding FROM hydra_web_evaluator_pool") == (binding,)
            assert observed.read_text().splitlines() == ["independent-iets"]

        try:
            ready(agent, evaluation)
            until(lambda: observed.exists() and observed.read_text(), "independent producer did not start")
            stop(caller)
            held = charge()
            assert held[:6] == ("51", "0", "0", "0", None, "0") and held[7:] == (1, "pending", "0"), held
            assert json.loads(held[6]) == {
                "invocation": "51", "attempt": "0", "authority": producer_info["authority"], "profile": "jobs",
                "operation": list(operation), "profileBinding": profile.decode(), "requiresAuthority": False,
            }
            intact()
            changed = deepcopy(independent)
            changed["remote"]["evaluationAdmission"]["slots"] = 2
            refused(changed, "independent-quota", "cannot change its evaluator admission policy")
            intact()
            fresh = deepcopy(independent)
            fresh["remote"]["registry"]["database"] = str(directory / "new-ledger.sqlite")
            refused(fresh, "independent-fresh", "different trigger registry authority")
            intact()
            # The other owner belongs to the very same range plan and pool.
            wrong = deepcopy(independent)
            wrong["remote"]["independentRegistry"]["port"] = unrelated
            refused(wrong, "independent-owner", "different trigger registry authority")
            wrong["remote"]["independentRegistry"]["authority"] = alternate
            refused(wrong, "independent-scope", "outside the configured registry scope")
            assert not rows(other_db)
            stop(peer)
            intact()
            stop(writer)
            intact()
            writer, caller = restart(secondary, "charged")
            intact()
            submit(True)
            pending = request()["jobset"]
            assert pending["epoch"] == producer_info["historyEpoch"] and pending["latest"]["id"] == 51
            assert pending["latest"]["evaluation"] == {
                "status": "pending", "message": "The evaluator journal remains open",
            }, pending
            intact()
        finally:
            resume.touch()
        epoch = until(lambda: accounted_epoch(51), "independent run did not finish")
        assert producer_info["historyEpoch"] == epoch
        until(lambda: charge()[7] == 0, "independent evaluation charge was not released")
        assert charge() == held[:7] + (0, "succeeded", "0")
        assert journal_entry() == attempt + (b'"completed"',)
        assert one(registry_db, owner_query) == assignment
        assert registration(registry_db) == retained and not rows(ledger_db)
        assert observed.read_text().splitlines() == ["independent-iets"]
        stop(caller)
        stop(writer)
        stop(agent)

        def drop_acceptance(payload):
            if len(payload) < 5 or len(payload) != int.from_bytes(payload[1:5], "big") + 5:
                return False
            payload = gzip.decompress(payload[5:]) if payload[0] else payload[5:]
            # This small one-row reply fits one DATA frame. Field 3 carries
            # accepted (2). The entry ends with invocation 1 and attempt 0.
            if b'["demo","jobs"]\x18\x02' not in payload:
                return False
            invocation, scope, token, submission, binding = registration()
            return (invocation == 1 and scope == b'["demo","jobs"]' and token == trigger.encode()
                    and submission == b"false" and token in payload and submission in payload
                    and payload.endswith(binding + b"\x20\x01\x28\x00"))

        writer = listener("before-loss", primary)
        proxy = stack.enter_context(runpy.run_path(helpers)["DropWorkerReply"](
            primary, lambda _: False, port=relay, drop_data=drop_acceptance))
        threading.Thread(target=proxy.serve_forever, daemon=True).start()
        stack.callback(proxy.shutdown)
        isolated = deepcopy(config)
        isolated["remote"]["triggerRegistry"]["listeners"] = [{"port": relay}]
        caller = launch(gateway, isolated, web, "gateway-loss")
        ready(caller, web)
        try:
            reply = request(trigger)
        except HTTPError as cause:
            assert cause.code >= 500
        else:
            assert not reply.get("accepted", False), reply
        assert proxy.cut.is_set(), proxy.progress()
        stop(caller)
        stop(writer)
        committed = registration()

        first = listener("primary", primary)
        second = listener("secondary", secondary)
        original = launch(gateway, config, web, "gateway-first")
        ready(original, web)
        recovered = request(trigger)
        assert recovered["accepted"] and recovered["replayed"] and recovered["runId"] == 1, recovered
        assert registration() == committed
        retained = rows()
        assert len(retained) == 1 and retained[0].startswith("1:"), retained

        stop(first)
        retried = request(trigger)
        assert retried["accepted"] and retried["replayed"] and rows() == retained
        stop(second)
        try:
            reply = request("cannot bypass disconnected registry")
        except HTTPError as cause:
            assert cause.code >= 500
        except URLError as cause:
            raise AssertionError("gateway itself stopped serving") from cause
        else:
            assert not reply.get("accepted", False), reply
        assert rows() == retained, "the gateway fell back to direct SQLite registration"
        stop(original)

        other_database = directory / "copy-of-gateway.sqlite"
        subprocess.run([sqlite, database, f".backup '{other_database}'"], check=True, timeout=3)
        assert registration(other_database) == committed
        attachment = "SELECT authority, identity FROM hydra_jobset_registry_attachment"
        assert one(database, attachment) == one(other_database, attachment)
        listener("unrelated", unrelated, other_database)
        wrong = deepcopy(config)
        wrong["remote"]["triggerRegistry"]["listeners"] = [{"port": unrelated}]
        refused(wrong, "different-database", "different trigger registry authority")
        assert rows(other_database) == retained, "startup against a different history changed registrations"
        unsupported = deepcopy(config)
        unsupported["remote"]["registry"] = {"backend": "postgres"}
        refused(unsupported, "postgres", "requires the gateway's colocated SQLite registry")

        mixed = deepcopy(config)
        del mixed["remote"]["triggerRegistry"]
        mixed["remote"]["registry"]["backend"] = "postgres"
        refused(mixed, "mixed-registry", "remote.registry.database requires a SQLite registry")

        listener("secondary-reopened", secondary)
        wrong_policy = deepcopy(config)
        wrong_policy["remote"]["evaluationAdmission"]["slots"] = 2
        refused_policy(wrong_policy, "changed-evaluator-policy")
        # Rotate the current provider without changing the pool roster.
        changed = deepcopy(config)
        remote = changed["remote"]
        remote["evaluator"], remote["retainedEvaluators"][0] = remote["retainedEvaluators"][0], remote["evaluator"]
        remote["profiles"][0]["nixEvalJobs"] = replacement
        managed = deepcopy(changed)
        managed["remote"]["profiles"][0]["managedExecution"] = True
        refused_policy(managed, "managed-policy-change")
        unreserved = deepcopy(managed)
        del unreserved["remote"]["evaluationAdmission"]
        refused(unreserved, "managed-unreserved", "require an evaluator reservation pool")
        relative = deepcopy(managed)
        relative["remote"]["profiles"][0]["nixEvalJobs"] = "relative"
        refused(relative, "managed-relative", "absolute nix-eval-jobs executable")
        invalid_args = deepcopy(managed)
        invalid_args["jobsets"][0]["evaluationArgs"] = ["--arg\x00value"]
        refused(invalid_args, "managed-argument", "invalid managed executable, source or argument")
        assert rows() == retained
        ambiguous = deepcopy(changed)
        ambiguous["remote"]["retainedEvaluators"].append(remote["evaluator"])
        refused(ambiguous, "ambiguous", "one endpoint per evaluator authority")
        cold = launch(gateway, changed, web, "gateway-cold")
        ready(cold, web)
        next_journal = directory / "next.sqlite"
        current = launch(evaluator, {"iets": producer, "sqlite": sqlite, "journal": str(next_journal),
                         "profiles": [{"key": "jobs", "source": source, "evaluationArgs": options,
                                       "bindingDescriptor": {"nixEvalJobs": replacement}}]},
                         f"127.0.0.1:{new_evaluation}", "next-evaluator")
        ready(current, new_evaluation)
        worker = launch(evaluator, {"iets": producer, "sqlite": sqlite,
                        "journal": str(directory / "evaluator.sqlite"),
                        "profiles": [{"key": "jobs", "source": source, "evaluationArgs": options}]},
                        f"127.0.0.1:{evaluation}", "evaluator")
        ready(worker, evaluation)
        epoch = until(lambda: accounted_epoch(1), "cold gateway did not recover the original accepted trigger")
        assert launches.read_text().splitlines() == ["iets"]
        assert request(trigger)["replayed"] and rows() == retained
        assert registration() == committed
        binding = json.loads(committed[4])
        original_producer = binding["producer"]
        assert binding["source"] == source and original_producer["historyEpoch"] == epoch
        assert original_producer["authority"] == "fixture-evaluator" and original_producer["profile"] == "jobs"
        operation = bytes(original_producer["operation"])
        profile = bytes(original_producer["journalSource"])
        assert len(operation) == 32 and json.loads(profile)["source"] == source
        grant = one(database, "SELECT request_id, generation, operation, claimant, assignment, descriptor "
                    "FROM hydra_scoped_reserved_evaluation_grants")
        assert grant[:5] == ("1", "0", "0", "0", "0")
        assert json.loads(grant[5]) == {
            "invocation": "1", "attempt": "0", "authority": "fixture-evaluator", "profile": "jobs",
            "operation": list(operation), "profileBinding": profile.decode(), "requiresAuthority": False,
        }
        assert one(directory / "evaluator.sqlite", "SELECT invocation, number, source, outcome "
                   "FROM hydra_eval_attempts") == (
            "1", "0", b"\x00hydra.jobset-operation.v1" + operation + profile, b'"completed"')
        fresh = request("fresh trigger")
        assert fresh["accepted"] and not fresh["replayed"] and fresh["runId"] == 2
        second_epoch = until(lambda: accounted_epoch(2), "fresh run did not use the same allocator")
        # Reopen the original run through its retained evaluator after the
        # replacement has a verdict. Neither read should launch a producer.
        until(lambda: accounted(historical(epoch, 1), 1),
              "older run stayed pending after the newer run was accounted for")
        assert accounted_epoch(2), "historical replay displaced the latest verdict"
        assert launches.read_text().splitlines() == ["iets", "nix-eval-jobs"]
        assert rows()[0] == retained[0] and len(rows()) == 2

        def report(path, invocation):
            result = subprocess.check_output(
                [sqlite, "-readonly", "-cmd", ".timeout 1000", path,
                 "SELECT invocation, report FROM hydra_eval_reports"], text=True, timeout=3,
            ).strip().split("|", 1)
            assert result[0] == str(invocation), result
            job = json.loads(result[1])
            assert job["attrPath"] == ["one.job"] and "out" in job["outputs"], job
            return job["drvPath"]

        assert report(directory / "evaluator.sqlite", 1) == report(next_journal, 2)
        assert request(trigger)["replayed"] and rows()[0] == retained[0]

        # A comparison can request two older runs in succession. Poll both
        # even while one check is pending, then verify the latest separately.
        assert request("third trigger")["accepted"]
        until(lambda: accounted_epoch(3), "third run did not finish")

        def comparison():
            a = historical(epoch, 1)
            b = historical(second_epoch, 2)
            return accounted(a, 1) and accounted(b, 2)

        until(comparison, "comparison could not recover both historical verdicts")
        assert accounted_epoch(3)
        assert launches.read_text().splitlines() == ["iets", "nix-eval-jobs", "nix-eval-jobs"]
        # Cached accounting cannot replace a missing terminal observation.
        stop(worker)
        assert historical(epoch, 1)["status"] == "pending"
        assert accounted(historical(second_epoch, 2), 2)

        # A fresh managed pool can change providers between runs. Check the
        # immutable registrations while both execution endpoints are offline.
        stop(cold)
        stop(current)
        managed_db = directory / "managed.sqlite"
        managed["remote"]["registry"]["database"] = str(managed_db)
        del managed["remote"]["triggerRegistry"]
        managed["remote"]["evaluator"]["authority"] = "managed-evaluator"
        del managed["remote"]["retainedEvaluators"]
        first_managed = launch(gateway, managed, web, "managed-nix-eval-jobs")
        ready(first_managed, web)
        assert not request(trigger)["replayed"]
        original_rows = rows(managed_db)
        stop(first_managed)
        del managed["remote"]["profiles"][0]["nixEvalJobs"]
        resumed = launch(gateway, managed, web, "managed-iets")
        ready(resumed, web)
        assert request(trigger)["replayed"] and rows(managed_db) == original_rows
        assert not request("second managed trigger")["replayed"]
        first_row, second_row = rows(managed_db)
        assert [first_row] == original_rows
        for row, executable in [(first_row, replacement), (second_row, producer)]:
            retained_producer = json.loads(bytes.fromhex(row.split(":")[1]))["producer"]
            assert retained_producer["authority"] == "managed-evaluator"
            assert len(retained_producer["operation"]) == 32
            descriptor = {"managedExecution": "systemd-cgroup-v2"}
            if executable == replacement:
                descriptor["nixEvalJobs"] = replacement
            assert json.loads(bytes(retained_producer["journalSource"])) == {
                "profile": "jobs", "executable": executable, "bindingDescriptor": descriptor,
                "source": source, "evaluationArgs": options,
            }

        # Change only the declared size across a restart. Both evaluators
        # remain offline, so these are registration facts, not verified NARs.
        stop(resumed)
        declared = {"narHash": "sha256-" + "A" * 43 + "=", "narSize": 128}
        managed["remote"]["profiles"][0]["inputArtifact"] = declared
        refused(managed, "artifact-outside-store", "exact /nix/store root")
        root = "/nix/store/" + "0" * 32 + "-input.nix"
        managed["jobsets"][0]["source"] = root
        bound = launch(gateway, managed, web, "artifact")
        ready(bound, web)
        assert not request("artifact")["replayed"]
        before = rows(managed_db)
        stop(bound)
        declared["narSize"] = 256
        rotated = launch(gateway, managed, web, "artifact-rotated")
        ready(rotated, web)
        assert request("artifact")["replayed"] and rows(managed_db) == before
        assert not request("new artifact")["replayed"]
        after = rows(managed_db)
        assert after[:-1] == before
        for row, size in zip(after[-2:], (128, 256), strict=True):
            producer_binding = json.loads(bytes.fromhex(row.split(":")[1]))["producer"]
            profile = json.loads(bytes(producer_binding["journalSource"]))
            assert profile["source"] == root
            assert profile["bindingDescriptor"] == {
                "managedExecution": "systemd-cgroup-v2", "inputArtifact": declared | {"narSize": size},
            }
    print("Browser trigger replay preserved the independent charge and the attached registration")


if __name__ == "__main__":
    run(*sys.argv[1:])
