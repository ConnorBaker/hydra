"""Drive the packaged scheduler against a private PostgreSQL directory."""

import json
from pathlib import Path
import subprocess
import sys
import tempfile


def exercise(directory, scheduler, sqlite, psql):
    queue = directory / "queue.json"
    config = {
        "sqlite": sqlite,
        "pool": "cli",
        "resourceLimits": [{"name": "cpu", "maximum": 1}],
        "evaluationScopes": ["ci"],
        "evaluators": [{"claimant": "7", "authority": "journal", "host": "127.0.0.1", "port": 50061}],
        "realizationWorkers": [{"claimant": "7", "host": "127.0.0.1", "port": 50071}],
    }

    def run(*args, refuse=False):
        proc = subprocess.run([scheduler, *args], capture_output=True, text=True, timeout=15)
        if refuse:
            assert proc.returncode > 0, (args, proc)
        else:
            assert proc.returncode == 0, (args, proc)
        return proc.stdout

    def call(*args, **kwargs):
        return run("directory", queue, *args, **kwargs)

    def initialize(label):
        data = config | {
            "ledger": str(directory / f"{label}.ledger"),
            "registrations": str(directory / f"{label}.registrations"),
        }
        queue.write_text(json.dumps(data))
        run("reconcile", queue, "--once")
        call("provision", refuse=True)
        return data | {"executorDirectory": {"psql": psql}}

    other = initialize("other")
    current = initialize("current")
    queue.write_text(json.dumps(current))
    pins = json.loads(run("named-pins", queue))
    build = ["realization", "7"]
    evaluate = ["evaluation", "7", "journal"]

    def observe(role, revision, entry):
        row = json.loads(call("show", *role))
        assert row == pins | {"role": role, "revision": str(revision), "entry": entry}, row
        if entry is not None:
            assert row["entry"]["draining"] is entry["draining"]
        path = directory / f"{role[0]}-{revision}.json"
        path.write_text(json.dumps(row, sort_keys=True))
        return path

    call("show", *build, refuse=True)
    call("provision")
    run("reconcile", queue, "--once")
    for owner in ("07", "-1", "18446744073709551616"):
        call("show", "realization", owner, refuse=True)

    first = observe(build, 0, None)
    evaluator = observe(evaluate, 0, None)
    call("drain", first, refuse=True)
    call("register", first, "node-A", "127.0.0.1", "50061", refuse=True)
    call("register", first, "bad instance", "127.0.0.1", "50071", refuse=True)
    call("register", evaluator, "node-A", "127.0.0.1", "50061")
    route = {"instance": "node-A", "host": "127.0.0.1", "port": 50071, "draining": False}
    assert json.loads(call("register", first, "node-A", "127.0.0.1", "50071")) == {"revision": "1"}
    active = observe(build, 1, route)
    call("register", first, "node-B", "127.0.0.1", "50071", refuse=True)

    queue.write_text(json.dumps(other))
    call("provision", refuse=True)
    call("withdraw", active, refuse=True)
    wrong = directory / "wrong.json"
    other_pins = json.loads(run("named-pins", queue))
    queue.write_text(json.dumps(current))
    for field in ("history", "scope"):
        wrong.write_text(json.dumps(json.loads(active.read_text()) | {field: other_pins[field]}))
        call("drain", wrong, refuse=True)

    queue.write_text(json.dumps(current | {"realizationWorkers": []}))
    call("register", active, "node-B", "127.0.0.1", "50071", refuse=True)
    call("drain", active)
    drained = observe(build, 2, route | {"draining": True})
    call("withdraw", active, refuse=True)
    call("withdraw", drained)
    missing = observe(build, 3, None)
    queue.write_text(json.dumps(current))
    call("register", first, "node-A", "127.0.0.1", "50071", refuse=True)
    call("register", missing, "node-B", "127.0.0.1", "50071")
    observe(build, 4, route | {"instance": "node-B"})
    observe(evaluate, 1, route | {"port": 50061})
    print("Checked queue pins, independent roles, roster, drain, withdrawal and replacement")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Path(tmp).resolve(), *sys.argv[1:])
