"""Exercise the installed coordinator against disposable, socket-only PostgreSQL."""

import copy
import json
import os
import secrets
import subprocess
import sys
import tempfile
from pathlib import Path


def exercise(root, plan, bootstrap, services, stop):
    profile = root / "pg_service.conf"
    plan["settings"]["serviceFile"] = str(profile)
    request = root / "request.json"
    request.write_text(json.dumps(plan))
    state = root / "state"
    state.mkdir(mode=0o700)
    env = {"PATH": os.environ["PATH"], "HOME": str(root), "TMPDIR": str(root), "LC_ALL": "C",
           "LEAN_NUM_THREADS": "1", "PGSERVICEFILE": str(profile)}

    def evidence():
        return {p.name: p.read_bytes() for p in state.iterdir()}

    def run(*cmd, refuse=False, extra=None):
        before = evidence() if refuse else None
        if str(cmd[0]).startswith("hydra-"):
            extra = (extra or {}) | {"PGHOSTADDR": "192.0.2.1"}
        p = subprocess.run(cmd, cwd=root, env=env | (extra or {}), timeout=90,
                           capture_output=True, text=True, check=False)
        if refuse:
            assert p.returncode > 0 and not p.stdout and p.stderr, (cmd, p)
            assert evidence() == before, cmd
            return p.stderr
        elif p.returncode:
            raise RuntimeError((cmd, p.returncode, p.stderr))
        return p.stdout

    def install(action, *args, refuse=False):
        reply = run("hydra-fleet-initialize", action, request, state, *args, refuse=refuse)
        if refuse or action == "prepare":
            return reply
        return json.loads(reply)

    passwords = {}
    for role in ("control", "worker", "eval-a", "eval-b"):
        key = role.upper().replace("-", "_")
        password = secrets.token_hex(16)
        passwords[f"HYDRA_{key}_PASSWORD"] = password
        services = services.replace(f"@{role}@", password)
    profile.write_text(services.replace("@socket@", str(root)))
    profile.chmod(0o600)
    sql = ["psql", "-XqAtw", "-h", root, "-v", "ON_ERROR_STOP=1"]
    run(*sql, "-U", "postgres", "-d", "postgres", "-c", "CREATE ROLE hydra_admin LOGIN CREATEDB CREATEROLE")
    answer = run(*sql, "-U", "hydra_admin", "-d", "postgres", "-f", bootstrap, extra=passwords)
    assert answer.strip() == "initialized"
    for action in ("restart", "resume", "recover"):
        install(action, refuse=True)

    shared = plan["settings"]["sharedEvaluation"]
    # Both lanes are decoded before the first installation effect. Substituting
    # a host address through a libpq environment variable must not redirect it.
    for path, wrong in (("spec.project", ""), ("spec.selection.name", []), ("elastic", "no"),
                        ("endpoints.evaluators.b.host", "bad host"), ("endpoints.evaluators.b.host", "bad/host"),
                        ("endpoints.evaluators.b.host", "999.1.2.3"), ("endpoints.evaluators.b.host", "test.123"),
                        ("sources.b.source", ""), ("sources.a.evaluationArgs", ["--emit-branch-inventory"]),
                        ("spec.selection.output", "*")):
        invalid = copy.deepcopy(plan)
        target = invalid if path.startswith("sources.") else invalid["settings"]
        *parents, field = path.split(".")
        for parent in parents:
            target = target[parent]
        target[field] = wrong
        request.write_text(json.dumps(invalid))
        # The first call creates only the lock, not an intent or any schema.
        (state / ".lock").touch()
        install("initialize", refuse=True)
        assert not run("hydra-fleet-observe", "fresh")
    request.write_text(json.dumps(plan))
    if stop == "precommit":
        # Unlike initialize, the split-login stage accepts the rendered templates directly.
        # A locally invalid setup must not leave even the first journal provisioned.
        initial = json.loads(json.dumps(first).replace("/run/hydra/postgres/pg_service.conf", str(profile)))
        for lane in "ab":
            for target in ("source", "ledger", "managed"):
                invalid = copy.deepcopy(initial)
                invalid["setup_" + lane][target]["serviceFile"] = "relative"
                stage = root / "stage.json"
                stage.write_text(json.dumps(invalid))
                run("hydra-fleet-initialize", "bootstrap-fleet-a-v1", stage, refuse=True)
                assert not run("hydra-fleet-observe", "fresh")

    def fail_at(database, action):
        # Stop the *next* transaction, so the preceding reply really exists.
        admin = [*sql, "-U", "postgres", "-d", database, "-c"]
        run(*admin, """
            CREATE FUNCTION block() RETURNS event_trigger LANGUAGE plpgsql AS $$
            BEGIN RAISE EXCEPTION 'injected failure'; END $$;
            CREATE EVENT TRIGGER block ON ddl_command_end WHEN TAG IN ('CREATE TABLE')
              EXECUTE FUNCTION block();""")
        failed = subprocess.run(["hydra-fleet-initialize", action, request, state], cwd=root,
                                env=env, timeout=60, capture_output=True, check=False)
        assert failed.returncode and not failed.stdout
        run(*admin, "DROP EVENT TRIGGER block")

    if stop in ("journal-a", "journal-b"):
        db, next_step = ("journal_b", "journal-b") if stop == "journal-a" else ("managed", "a")
        fail_at(db, "initialize")
        # Simulate a backup ending just before receipt publication, not
        # operator instructions. Never dispatch the interrupted step again.
        (state / (next_step + ".intent")).unlink()
        receipt = state / (stop + ".receipt")
        saved = json.loads(receipt.read_bytes())
        receipt.unlink()
        intent = state / (stop + ".intent")
        original = intent.read_bytes()
        intent.write_text(json.dumps(json.loads(original) | {"tag": "0" * 64}))
        install("recover", refuse=True)
        intent.write_bytes(original)
        before = evidence()
        expected = {"step": stop, "receipt": saved}
        assert install("recover") == expected and evidence() == before
        assert install("resume") == expected and json.loads(receipt.read_bytes()) == saved
        assert set(evidence()) - set(before) == {receipt.name}
        print("Recovered original provision reply:", stop, flush=True)
        return
    if not shared:
        result = install("initialize")
    else:
        boot = json.loads(install("prepare"))
        prefix = evidence()
        assert set(prefix) == {".lock", "plan.json"} | {
            step + "." + kind for step in ("journal-a", "journal-b", "a") for kind in ("intent", "receipt")}
        if stop == "precommit":
            fail_at("source_b", "resume")
            assert set(evidence()) - set(prefix) == {"b.intent"}
            assert run(*sql, "-d", "service=managed", "-c", "SELECT count(*) FROM "
                       "hydra_installation_intent.precommitted WHERE kind='attach-group'").strip() == "1"
            run("hydra-fleet-observe", "setup-a")  # B's databases are empty!
            for action in ("resume", "recover"):
                install(action, refuse=True)
            intent = (state / "b.intent").read_bytes()
            assert "conflicting precommitted attachment" in run("hydra-managed-warm-setup-postgres",
                                                               "--attach-group", state / "b.intent", refuse=True)
            other = root / "conflict.json"
            other.write_text(json.dumps(json.loads(intent) | {"workerActivationBarrier": False}))
            for flag in ("--inspect-attach-installation", "--attach-group"):
                assert "conflicting precommitted attachment" in run("hydra-managed-warm-setup-postgres",
                                                                   flag, other, refuse=True)
            (state / "b.intent").unlink()  # stale operator backup
            assert "Not an uninitialized lane" in install("resume", refuse=True)
            assert evidence() == prefix
            run("hydra-fleet-observe", "setup-a")
            # Separately authorize native continuation of the exact precommit,
            # without delivering its response to the coordinator.
            (state / "b.intent").write_bytes(intent)
            reply = json.loads(run("hydra-managed-warm-setup-postgres", "--continue-attach-group", state / "b.intent"))
            expected = {"step": "b", "receipt": reply}
            before = evidence()
            assert install("recover") == expected and evidence() == before
            assert install("resume") == expected and json.loads((state / "b.receipt").read_bytes()) == reply
            assert set(evidence()) - set(before) == {"b.receipt"}
            run("hydra-fleet-observe", "setup-b")
            # Validate the *whole* roster before A can create its first table.
            configs = {}
            for lane, setup, peer in (("a", boot["receipt_a"], "b"), ("b", reply, "b")):
                endpoint = plan["settings"]["endpoints"]["evaluators"][peer]
                configs[lane] = setup | {"managedSuccessorPolicy": {"repair": True, "autoSelect": True,
                                                                   "autoSettle": False},
                                         "managedSuccessor": endpoint | {"authority": boot["authorities"][1],
                                                                         "maxConcurrent": 2}}
            for bad in ("allocation", "policy", "evaluator", "destination", "budget", "origin", "limits"):
                invalid = copy.deepcopy(configs)
                queue = invalid["b"]["managedWarmQueue"]
                if bad == "budget":
                    queue["evaluationGroupBudget"] = {"pool": "group", "maxPerLane": 0,
                                                       "resourceLimits": [{"name": "cpu", "maximum": 2}]}
                elif bad == "origin":
                    queue["evaluator"]["evaluationOrigin"] = queue["evaluator"]["realizationOrigin"]
                elif bad == "limits":
                    queue["evaluator"]["resourceLimits"] *= 2
                elif bad == "allocation":
                    queue["evaluator"]["invocationRange"]["ranges"] = []
                elif bad in ("evaluator", "destination"):
                    queue[bad]["ledgerHistory"] = "invalid"
                else:
                    invalid["b"]["managedSuccessorPolicy"] = {"repair": "no"}
                other.write_text(json.dumps(invalid))
                run("hydra-fleet-initialize", "install-rosters", other, refuse=True)
                run("hydra-fleet-observe", "setup-b")
            print("Refused stale precommit and recovered B after independent continuation", flush=True)
            return
        path = state / "a.receipt"
        path.unlink()
        expected = {"step": "a", "receipt": boot}
        before = evidence()
        assert install("recover") == expected and evidence() == before
        assert install("resume") == expected and evidence() == prefix
        path.write_text("{")
        install("resume", refuse=True)
        altered = json.loads(prefix[path.name])
        altered["receipt_a"]["host"] = "other"
        path.write_text(json.dumps(altered))
        install("resume", refuse=True)
        path.write_bytes(prefix[path.name])
        install("restart", refuse=True)
        assert evidence() == prefix
        result = install("resume")
        assert prefix.items() <= evidence().items()

    sealed = evidence()
    record = result["record"]
    assert record == json.loads(sealed["roster.intent"])["record"]
    assert result["roster"] == json.loads(sealed["roster.receipt"])
    assert [entry["lane"] for entry in result["roster"]] == ["a", "b"]
    assert record["bindings"] == plan["bindings"] and record["sources"] == plan["sources"]
    assert record.get("evaluationRouting") == ("shared-v1" if shared else None)
    boot = json.loads(sealed["a.receipt"])
    assert record["receipt_a"] == boot["receipt_a"]
    assert record["receipt_b"] == json.loads(sealed["b.receipt"])
    a, b = record["authorities"]
    assert a != b and [a, b] == boot["authorities"]
    assert record["receipt_a"]["managedWarmQueue"]["rule"]["authority"] == a
    assert record["receipt_b"]["managedWarmQueue"]["rule"]["authority"] == (a if shared else b)
    install("initialize", refuse=True)
    # Losing all local evidence must not turn an occupied fleet into a fresh one.
    empty = root / "empty"
    empty.mkdir(mode=0o700)
    run("hydra-fleet-initialize", "initialize", request, empty, refuse=True)
    assert {p.name for p in empty.iterdir()} <= {".lock"}
    assert install("resume") == result
    if shared:
        # Check the second lane with all later evidence absent. A missing
        # roster receipt is never repaired by inferring it from live scopes.
        for name in ("roster.receipt", "roster.intent", "b.receipt"):
            (state / name).unlink()
        before = evidence()
        install("recover", refuse=True)  # already-rostered DB is not unused
        install("resume", refuse=True)
        assert evidence() == before
        for name in ("roster.receipt", "roster.intent", "b.receipt"):
            (state / name).write_bytes(sealed[name])

    # Simulate post-install activity in the disposable ledger. A synthetic
    # held grant should survive recovery without invalidating the seal.
    assert run(*sql, "-d", "service=ledger_a", "-c", """
        SET search_path = hydra_resource_reserved;
        INSERT INTO recoverable_requests(request_id, generation, state) VALUES (1, 0, 'pending');
        DO $$ BEGIN PERFORM record_grant_request(1, 0, 3, 4, NULL, '{}'); END; $$;
        INSERT INTO slot_grants VALUES (1, 0, 3, true, ARRAY[1]);
        SELECT assignment FROM recoverable_grants;
    """).strip() == "0"
    run("pg_ctl", "-D", "pg", "-w", "-l", "pg.log", "restart")
    assert install("restart") == install("recover") == result
    assert run(*sql, "-d", "service=ledger_a", "-c",
               "SELECT operation FROM hydra_resource_reserved.slot_grants WHERE held").strip() == "3"
    live = json.loads(run("hydra-fleet-observe", "live"))
    assert [live["lanes"][lane]["journal"]["authority"] for lane in "ab"] == [a, b]
    assert json.loads(run("hydra-fleet-observe", "roster")) == result["roster"]

    request.write_text(json.dumps(plan | {"bindings": plan["bindings"] | {"release": "other"}}))
    install("resume", refuse=True)
    request.write_text(json.dumps(plan | {"actor": "replacement"}))
    install("restart", refuse=True)
    install("resume", refuse=True)
    assert install("recover") == result
    fence = root / "fence.json"
    proof = {"installation": plan["installation"], "original": plan["actor"], "replacement": "replacement",
             "fingerprint": record["safety_fingerprint"], "quiescent": True}
    fence.write_text(json.dumps(proof | {"quiescent": False}))
    install("replace", fence, refuse=True)
    fence.write_text(json.dumps(proof))
    assert install("replace", fence) == result
    request.write_text(json.dumps(plan))
    fence.write_text(json.dumps(proof | {"replacement": plan["actor"]}))
    install("replace", fence, refuse=True)
    assert evidence() == sealed

    # Missing interior intent, then lost final response, then a live change
    # even to the standby journal. None can be repaired from the saved seal.
    for name in ("b.intent", "roster.receipt"):
        (state / name).unlink()
        for action in ("resume", "restart", "recover"):
            install(action, refuse=True)
        (state / name).write_bytes(sealed[name])
    assert evidence() == sealed
    assert install("restart") == result
    assert run(*sql, "-d", "service=journal_b", "-c",
               "UPDATE hydra_evaluation_journal.authority SET epoch = 1 RETURNING epoch").strip() == "1"
    for action in ("resume", "restart", "recover"):
        install(action, refuse=True)
    print("Checked grouped installation and recovery:", "shared" if shared else "paired", flush=True)


if __name__ == "__main__":
    os.umask(0o077)
    bootstrap, plans, profiles = map(Path, sys.argv[1:])
    paired, shared, first = json.loads(plans.read_text())
    for plan, stop in ((paired, "journal-a"), (shared, "journal-b"), (shared, "precommit"),
                       (paired, None), (shared, None)):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            env = {"PATH": os.environ["PATH"], "HOME": directory, "LC_ALL": "C"}
            subprocess.run(["initdb", "-D", "pg", "-U", "postgres", "-N", "--no-locale", "-E", "UTF8",
                            "--auth-host=reject", "--auth-local=trust"], cwd=root, env=env,
                           check=True, timeout=60, stdout=subprocess.DEVNULL)
            (root / "pg/pg_hba.conf").write_text(
                "local all postgres,hydra_admin trust\nlocal all all scram-sha-256\n")
            ctl = ["pg_ctl", "-D", "pg", "-w"]
            subprocess.run([*ctl, "-l", "pg.log", "-o", "-k .. -c listen_addresses= -c shared_buffers=16MB", "start"],
                           cwd=root, env=env, check=True, timeout=30)
            try:
                exercise(root, plan, bootstrap, profiles.read_text(), stop)
            finally:
                subprocess.run([*ctl, "-m", "immediate", "stop"], cwd=root, env=env, check=True, timeout=30)
