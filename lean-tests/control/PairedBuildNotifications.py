"""Compare ordinary terminal notifications with only the inbox provider changed."""

from contextlib import ExitStack, closing, contextmanager, nullcontext, suppress
import json
import os
from pathlib import Path
import runpy
import select
import socket
import sqlite3
import subprocess
import sys
from urllib.error import HTTPError


def rows(database, query):
    with closing(sqlite3.connect(database.as_uri() + "?mode=ro", uri=True)) as db:
        return db.execute(query).fetchall()


def fixture(helpers, gateway, evaluator, sqlite, psql, iets, nix, bash, system, directory, *, handoff=None):
    common = runpy.run_path(helpers)
    stop, request = common["stop"], common["request"]

    def wait(check, label):
        return common["wait_for"](check, label, seconds=90)

    base = Path(directory).resolve(strict=True)
    work = base / "current"
    root = work / "store"
    store = f"local?store={root}&state={work / 'state'}&log={work / 'log'}"
    pg = base / "service.conf"
    env = os.environ | {
        "HYDRA_WEB_SQLITE": sqlite, "HYDRA_WEB_PSQL": psql, "PGSERVICEFILE": str(pg),
        "NIX_CONF_DIR": str(work / "conf"), "NIX_USER_CONF_FILES": "", "NIX_PATH": "",
        "NIX_STORE_DIR": str(root), "NIX_REMOTE": store, "XDG_CACHE_HOME": str(work / "cache"),
        "IETS_OFFLINE": "1", "IETS_CACHE": "false", "IETS_PROGRESS": "false",
        "NIX_CONFIG": ("experimental-features = nix-command ca-derivations\nplugin-files =\nbuilders =\n"
                       "max-jobs = 1\nbuild-users-group =\nsandbox = false\nsubstitute = false\n"),
    }

    def tool(*args):
        return subprocess.check_output(args, env=env, timeout=45, text=True).strip()

    with socket.socket() as web, socket.socket() as producer:
        for sock in (web, producer):
            sock.bind(("127.0.0.1", 0))
        port, evaluation = web.getsockname()[1], producer.getsockname()[1]

    names = [["early", "job"], ["early.job"]]
    selections = [{"name": name, "output": "dev"} for name in names]
    subscriber = {"name": "audit", "generation": 3}
    registry, sender, inbox = (work / key for key in ("registry", "sender", "inbox"))
    revisions = ["one", "two"]

    def snapshot(revision):
        source, gate = work / f"{revision}.nix", work / f"{revision}-tail.nix"
        gate.write_text("true\n")
        floating = "early" if revision == "one" else "sibling"
        source.write_text(f"""
          let
            shared = derivation {{
              name = "scheduled-common-{revision}"; system = "{system}"; builder = "{bash}";
              args = [ "-c" "echo $name > $out" ];
            }};
            make = job: derivation {{
              inherit shared;
              name = "scheduled-${{job}}-{revision}"; system = "{system}"; builder = "{bash}";
              outputs = [ "out" "dev" ];
              __contentAddressed = job == "{floating}";
              input = builtins.toFile "hydra-scheduled-input" (job + "-{revision}");
              args = [ "-e" "-c" ''
                echo out > "$out"
                echo "$name" > "$dev"
                echo "$shared" >> "$dev"
                echo "$input" >> "$dev"
              '' ];
            }};
          in {{
            early = {{ recurseForDerivations = true; job = make "early"; }};
            "early.job" = assert import {json.dumps(str(gate))}; make "sibling";
          }}
        """)
        # Supply only the derivations. The live Iets stream has to identify
        # them and must report null paths for the floating job.
        drvs = [tool(Path(nix).with_name("nix-instantiate"), "--store", store, "--eval-store", store,
                     "-A", attr, source) for attr in ("early.job", '"early.job"')]
        gate.unlink()
        os.mkfifo(gate)
        return {"source": str(source), "evaluationArgs": ["--impure", "--workers", "1", "--no-instantiate"]}, drvs

    def release(revision):
        gate = work / f"{revision}-tail.nix"
        with open(os.open(gate, os.O_WRONLY | os.O_NONBLOCK), "w") as writer:
            print("true", file=writer)
        return True

    def unblock(revision):
        with suppress(OSError):
            release(revision)

    def closure(drv, output, expected, revision, floating):
        # No new builds or substitutes. Ask Nix for the selected outcome
        # of the original derivation, including resolved CA derivations.
        built, = json.loads(tool(nix, "--store", store, "--offline", "--max-jobs", "0",
                                 "build", "--no-link", "--json", "--", drv + "^dev"))
        assert built["drvPath"] == drv and built["outputs"] == {"dev": output}, built
        path = Path(output)
        name, shared, dependency = path.read_text().splitlines()
        assert name == f"scheduled-{expected}-{revision}"
        assert Path(shared).read_text() == f"scheduled-common-{revision}\n"
        assert Path(dependency).read_text() == f"{expected}-{revision}"
        info = json.loads(tool(nix, "--store", store, "path-info", "--recursive", "--json",
                               "--json-format", "1", "--", output))
        if floating:
            assert info[output]["ca"].startswith("fixed:r:sha256:")
        assert set(info) == {output, shared, dependency}, info
        assert set(info[output]["references"]) == {shared, dependency}
        tool(nix, "--store", store, "store", "verify", "--recursive", "--no-trust", "--", output)
        return shared, {p: (v["narHash"], v["narSize"], sorted(v["references"])) for p, v in info.items()}

    def run(remote, pg_source=False):
        work.mkdir()
        assert not root.exists()
        inputs = {rev: snapshot(rev) for rev in revisions}
        if handoff:
            handoff.prepare(work, remote, pg_source, pg, tool)

        def local(path):
            return {"database": str(path), "identity": tool(gateway, "--provision-notifications", path)}

        publisher = local(sender)
        recipient = ({"backend": "postgres", "service": "inbox", "serviceFile": str(pg),
                      "identity": tool(gateway, "--provision-postgres-notifications", pg, "inbox")}
                     if remote else local(inbox))
        # An identical final inbox row could also come from a fresh insert
        # after losing an admission. Observe successful inserts independently.
        if remote:
            tool(psql, "-X", "-v", "ON_ERROR_STOP=1", "service=inbox", "-c", """
                CREATE TABLE public.admissions(id bytea NOT NULL);
                CREATE FUNCTION public.admitted() RETURNS trigger LANGUAGE plpgsql AS $$
                BEGIN INSERT INTO public.admissions VALUES(NEW.id); RETURN NEW; END $$;
                CREATE TRIGGER audit AFTER INSERT ON hydra_notifications.entries
                  FOR EACH ROW EXECUTE FUNCTION public.admitted();
            """)
        else:
            with closing(sqlite3.connect(inbox)) as db:
                db.executescript("""
                    CREATE TABLE admissions(id BLOB NOT NULL);
                    CREATE TRIGGER audit AFTER INSERT ON hydra_notifications
                      BEGIN INSERT INTO admissions VALUES(NEW.id); END;
                """)
        with closing(sqlite3.connect(sender)) as db:
            db.executescript("""
                CREATE TABLE writes(id BLOB, receipt BLOB);
                CREATE TRIGGER audit AFTER UPDATE OF receipt ON hydra_notifications
                  BEGIN INSERT INTO writes VALUES(NEW.id, NEW.receipt); END;
                CREATE TRIGGER cut BEFORE UPDATE OF receipt ON hydra_notifications
                  WHEN json_extract(CAST(NEW.id AS TEXT), '$[0].request') = 1
                  BEGIN SELECT RAISE(ABORT, 'sender interrupted'); END;
            """)

        def journal(path):
            if remote and path == inbox:
                result = tool(psql, "-XAt", "service=inbox", "-c", """
                    SELECT json_build_array(convert_from(id,'UTF8')::json,convert_from(destination,'UTF8')::json,
                      convert_from(payload,'UTF8')::json,convert_from(receipt,'UTF8')::json)
                    FROM hydra_notifications.entries ORDER BY id""")
                return [json.loads(line) for line in result.splitlines()]
            return [[json.loads(v) if v is not None else None for v in row] for row in rows(path,
                    "SELECT id,destination,payload,receipt FROM hydra_notifications ORDER BY id")]

        @contextmanager
        def exclude_inbox_writes():
            # Retain read access to the pinned history. Block only the
            # subscriber deposit, leaving projection and the sender live.
            if not remote:
                with closing(sqlite3.connect(inbox)) as db:
                    db.execute("BEGIN IMMEDIATE")
                    yield "database is locked"
                return
            with subprocess.Popen([psql, "-XqAt", "-v", "ON_ERROR_STOP=1", "service=inbox"], env=env,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as holder:
                try:
                    print("BEGIN; LOCK TABLE hydra_notifications.entries IN SHARE MODE; SELECT 'locked';",
                          file=holder.stdin, flush=True)
                    assert select.select([holder.stdout], [], [], 15)[0] and holder.stdout.readline() == "locked\n"
                    yield "lock timeout"
                    assert holder.poll() is None
                finally:
                    # Closing psql rolls the transaction back, also on an assertion failure.
                    holder.stdin.close()
                    try:
                        holder.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        stop(holder)
                        raise

        selected_registry = {"backend": "sqlite", "database": str(registry), "executable": sqlite}
        if pg_source:
            selected_registry = {"backend": "postgres", "executable": psql,
                                 "postgres": {"service": "source", "serviceFile": str(pg)}}
        notifications = {"sender": publisher, "wakeOnChange": False,
                         "subscribers": [subscriber | {"inbox": recipient}]}

        def gateway_config(revision):
            return {
                "tools": {"iets": iets, "nix": nix, "nixStore": str(Path(nix).with_name("nix-store")),
                          "store": store, "storeDir": str(root)},
                "jobsets": [inputs[revision][0] | {"project": "demo", "name": "native", "selections": selections}],
                "remote": {
                    "registry": selected_registry,
                    "evaluator": {"authority": "fixture", "host": "127.0.0.1", "port": evaluation, "iets": iets},
                    "profiles": [{"project": "demo", "jobset": "native", "profile": revision}],
                    "notifications": notifications,
                },
            }

        if pg_source:
            config = work / "provision.json"
            config.write_text(json.dumps(gateway_config("one")))
            notifications["sourceIdentity"] = tool(gateway, "--provision-postgres-notification-source", config)

        with ExitStack() as stack:
            def start(label, program, config, address, listener):
                settings, log = work / f"{label}.json", work / f"{label}.log"
                settings.write_text(json.dumps(config))
                with log.open("w") as writer:
                    process = subprocess.Popen([program, settings, address], env=env, stdout=writer,
                                               stderr=subprocess.STDOUT)
                stack.callback(stop, process)

                def ready():
                    if process.poll() is not None:
                        raise RuntimeError(log.read_text())
                    with socket.create_connection(("127.0.0.1", listener), timeout=1):
                        return True

                wait(ready, label)
                return process

            start("evaluator", evaluator, {"sqlite": sqlite, "iets": iets, "journal": str(work / "evaluation"),
                  "profiles": [inputs[rev][0] | {"key": rev} for rev in revisions]},
                  f"127.0.0.1:{evaluation}", evaluation)

            def namespace_rows():
                if pg_source:
                    return handoff.namespace()
                return rows(registry, "SELECT lower(hex(history)),binding FROM hydra_web_notifications")

            def intent_rows():
                if pg_source:
                    return handoff.intents()
                return rows(registry, "SELECT request_id,invocation,attempt_number,job_name,selection,ordinal,evidence "
                                      "FROM hydra_realization_intents ORDER BY request_id")

            def registrations():
                if pg_source:
                    return handoff.registrations()
                return rows(registry, "SELECT invocation, scope, trigger, submission, binding "
                                      "FROM hydra_jobset_runs ORDER BY invocation")

            def latest():
                return request(port, timeout=30)["jobset"]["latest"]

            def event(number, confirmed=False):
                key = [{"history": history, "kind": "build-decision", "project": "demo", "jobset": "native",
                        "invocation": invocations[number // 2], "attempt": 0, "request": number, "generation": 0}, subscriber]
                payload = {"job": names[number % 2], "output": "dev", "decision": "success"}
                return [key, subscriber, payload, [key, [subscriber, payload]] if confirmed else None]

            def delivered(total, receipts):
                return (journal(sender) == [event(i, i < receipts) for i in range(total)] and
                        journal(inbox) == [event(i) for i in range(total)])

            def check_writes(count, admitted):
                written = rows(sender, "SELECT id,receipt FROM writes ORDER BY rowid")
                assert [(json.loads(k), json.loads(r)) for k, r in written] == [
                    (event(i)[0], event(i, True)[3]) for i in range(count)]
                if remote:
                    ids = tool(psql, "-XAt", "service=inbox", "-c",
                               "SELECT convert_from(id, 'UTF8') FROM public.admissions ORDER BY id").splitlines()
                else:
                    ids = [k for k, in rows(inbox, "SELECT id FROM admissions ORDER BY id")]
                assert [json.loads(k) for k in ids] == [event(i)[0] for i in range(admitted)]

            def builds(run_id, count):
                run = latest()
                if run and run["id"] == run_id and len(run["builds"]) == count and all(
                        build["status"] == "succeeded" and build["outputPath"] for build in run["builds"]):
                    if count == 1 or run["status"] == "succeeded":
                        return run["builds"]

            def historical(registration):
                epoch = json.loads(registration[-1])["producer"]["historyEpoch"]
                invocation = registration[0]

                def read():
                    detail = request(port, path=f"/runs/{epoch}/{invocation}", timeout=30)
                    assert detail["epoch"] == epoch and detail["run"]["id"] == invocation
                    if detail["run"]["status"] == "succeeded":
                        return detail
                    assert detail["run"]["status"] == "pending", detail

                detail = wait(read, "historical evaluator accounting")
                builds = detail["run"]["builds"]
                assert [build["selection"] for build in builds] == selections
                assert all(build["status"] == "succeeded" for build in builds)
                return detail

            first = durable = original_reply = None
            invocations = []
            observations = []
            for revision_number, revision in enumerate(revisions, 1):
                if revision_number == 2:
                    assert delivered(2, 1)
                    check_writes(1, 2)
                listener = start(revision, gateway, gateway_config(revision), str(port), port)
                namespace, = namespace_rows()
                if revision_number == 1:
                    history, roster = namespace
                    if pg_source:
                        assert history == notifications["sourceIdentity"]
                    pin = ("postgres:" if remote else "") + recipient["identity"]
                    assert json.loads(roster) == [publisher["identity"], [[subscriber, pin]]]
                else:
                    assert namespace == (history, roster)
                    wait(lambda: delivered(2, 2), "recover the outstanding admission without a new trigger")
                    check_writes(2, 2)
                    assert registrations() == [first]
                    if handoff:
                        assert (prior := historical(first)) == durable, (prior, durable)
                        retry = request(port, "one", timeout=30)
                        assert retry == original_reply | {"replayed": True}
                        assert latest()["id"] == 1 and registrations() == [first]
                        handoff.verify(namespace_rows, registrations, intent_rows, recovered=True)
                        handoff.consume()
                stack.callback(unblock, revision)
                reply = request(port, revision, timeout=30)
                assert reply["accepted"] and not reply["replayed"], reply
                # PostgreSQL may skip unused sequence values after promotion.
                run_id = reply["runId"]
                if pg_source and revision_number == 2:
                    assert run_id > invocations[0]
                else:
                    assert run_id == revision_number
                if handoff:
                    assert isinstance(reply.get("epoch"), str) and reply["epoch"], reply
                    assert {k: v for k, v in reply.items() if k != "epoch"} == {
                        "accepted": True, "durable": True, "replayed": False, "runId": run_id,
                    }
                    if revision_number == 1:
                        original_reply = reply
                invocations.append(run_id)
                total = 2 * revision_number
                early, = wait(lambda: builds(run_id, 1), "first selected output")
                assert early["selection"] == selections[0]
                wait(lambda: delivered(total - 1, total - 1), "first selected receipt")
                assert latest()["evaluation"]["status"] == "pending"
                assert len(intent_rows()) == total - 1
                with (exclude_inbox_writes() if revision_number == 1 else nullcontext()) as failure:
                    log = work / f"{revision}.log"
                    offset = len(log.read_text())
                    wait(lambda: release(revision), "release delayed sibling")
                    complete = wait(lambda: builds(run_id, 2), "both selected outputs")
                    if failure:
                        def refused():
                            attempts = log.read_text()[offset:].split("hydra-web-gateway: notifications: ")
                            return any(m.startswith("request 1 for audit:") and failure in m for m in attempts[1:])

                        wait(refused, "blocked subscriber deposit")
                        assert journal(sender) == [event(0, True), event(1)]
                        assert journal(inbox) == [event(0)]
                        check_writes(1, 1)
                assert complete[0]["outputPath"] == early["outputPath"]
                if revision_number == 1:
                    wait(lambda: "sender interrupted" in (work / "one.log").read_text(), "sender write cut")
                    wait(lambda: delivered(2, 1), "two admissions but one receipt")
                    first, = registrations()
                    if handoff:
                        durable = historical(first)
                        # Ordinary realization paths are process-local observations.
                        # The historical decisions and identities must survive.
                        for build in durable["run"]["builds"]:
                            build["outputPath"] = None
                else:
                    wait(lambda: delivered(4, 4), "fresh receipts")
                    before = registrations()
                    replay = request(port, "one", timeout=30)
                    assert replay["accepted"] and replay["replayed"] and replay["runId"] == 1, replay
                    assert latest()["id"] == run_id and registrations() == before and before[0] == first
                    if handoff:
                        assert replay == original_reply | {"replayed": True}
                        assert historical(first) == durable
                        fresh = historical(before[1])
                        assert fresh["run"]["builds"] == complete
                        epoch = fresh["epoch"]
                        assert epoch != durable["epoch"]
                        try:
                            request(port, path=f"/runs/{epoch}/1", timeout=30)
                        except HTTPError as error:
                            assert error.code == 404 and json.load(error)["code"] == "unknown_run"
                        else:
                            raise AssertionError("crossed history epoch returned a run")
                        handoff.verify(namespace_rows, registrations, intent_rows, recovered=True)
                        handoff.check_effect()
                stop(listener)
                settled = 1 if revision_number == 1 else 4
                assert delivered(total, settled)
                check_writes(settled, total)
                if revision_number == 2 and handoff:
                    handoff.verify(namespace_rows, registrations, intent_rows, recovered=True)
                    handoff.check_effect()
                    print(f"Verified first and fresh invocation {run_id} on HTTP port {port}", flush=True)
                if revision_number == 1:
                    if handoff:
                        handoff.capture(namespace_rows, registrations, intent_rows)
                        handoff.replace(port)
                        handoff.verify(namespace_rows, registrations, intent_rows, recovered=False)
                        assert delivered(2, 1)
                        check_writes(1, 2)
                    with closing(sqlite3.connect(sender)) as db:
                        db.execute("DROP TRIGGER cut")

                invocation, scope, token, submission, raw = registrations()[-1]
                assert (invocation, scope, token, submission) == (
                    run_id, b'["demo","native"]', revision.encode(), b'false')
                binding = json.loads(raw)
                profile = binding["producer"]
                source, drvs = inputs[revision]
                assert binding["source"] == source["source"] and binding["selections"] == selections
                assert profile["profile"] == revision and profile["authority"] == "fixture"
                assert json.loads(bytes(profile["journalSource"])) == source | {"executable": iets, "profile": revision}
                intents = intent_rows()
                assert len(intents) == total
                decisions = ([row[:3] for row in handoff.decisions()] if handoff else
                             rows(registry, "SELECT request_id,generation,state FROM hydra_authorized_requests "
                                            "ORDER BY request_id"))
                assert decisions == [(str(i), "0", "succeeded") for i in range(total)]
                closures = []
                for i, (intent, build) in enumerate(zip(intents[-2:], complete)):
                    number, run, attempt, job, selection, ordinal, raw = intent
                    # The SQLite allocator biases UInt64 into signed integers.
                    assert (number + 2**63, run, attempt, ordinal) == (total - 2 + i, str(run_id), "0", str(i))
                    assert json.loads(job) == names[i] and selection == b"dev" and build["selection"] == selections[i]
                    evidence = json.loads(raw)
                    assert evidence["derivationPath"] == build["derivationPath"] == drvs[i]
                    output = build["outputPath"]
                    floating = i == revision_number - 1
                    if floating:
                        assert dict(evidence["outputs"]) == {"out": None, "dev": None}
                    else:
                        assert dict(evidence["outputs"])["dev"] == output
                    shared, info = closure(drvs[i], output, ("early", "sibling")[i], revision, floating)
                    closures.append((shared, info))
                assert closures[0][0] == closures[1][0]
                # Compare the two independently allocated invocations by revision
                # only after checking their actual IDs throughout each history.
                comparable = [(row[0], invocations.index(int(row[1])), *row[2:]) for row in intents]
                observations.append((Path(source["source"]).read_bytes(), binding["arguments"], comparable, closures))
                print(f"{'postgres' if remote else 'sqlite'} inbox revision {revision} verified", flush=True)
            return observations, history

    if handoff:
        observations = []
        histories = set()
        for remote, pg_source, label in ((False, False, "sqlite"), (True, False, "mixed-inbox"),
                                         (True, True, "postgres")):
            try:
                result, history = run(remote, pg_source)
            finally:
                handoff.stop()
            work.rename(base / label)
            observations.append(result)
            histories.add(history)
            print(f"{label} controlled handoff recovered old and fresh work", flush=True)
        assert len(histories) == 3 and observations[0] == observations[1] == observations[2]
        return

    left, original = run(False)
    # Start with a cold store at exactly the same logical paths. Neither
    # evaluator reports nor realized outputs can leak between deployments.
    work.rename(base / "sqlite")
    right, alternate = run(True)
    assert original != alternate and left == right


if __name__ == "__main__":
    fixture(*sys.argv[1:])
