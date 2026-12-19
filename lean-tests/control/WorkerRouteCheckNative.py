"""Check a packaged worker route through its native CLI and listener."""

from contextlib import closing, contextmanager
import json
import os
from pathlib import Path
import socket
import sqlite3
import subprocess
import sys
import time


def fixture(worker, sqlite, directory):
    work = Path(directory).resolve()
    work.mkdir(parents=True, exist_ok=True)
    database = work / "ledger.sqlite"
    worker_config = work / "worker.json"
    probe_config = work / "check.json"
    forbidden = work / "unexpected-nix"
    nix = work / "nix"
    nix.write_text(
        f"#!{sys.executable}\n"
        "from pathlib import Path\n"
        f"Path({str(forbidden)!r}).touch()\n"
        "raise SystemExit(2)\n"
    )
    nix.chmod(0o700)
    selected = {
        "derivationPath": "/nix/store/" + "0" * 32 + "-fixture.drv",
        "outputName": "out", "outputPath": "/nix/store/" + "1" * 32 + "-fixture",
        "originStore": "local", "targetStore": "local", "storeDir": "/nix/store",
    }
    launch = "hydra-realization:1:" + json.dumps(
        selected | {"profile": "fixture"}, separators=(",", ":"), sort_keys=True
    )
    descriptor = json.dumps(
        {"work": launch, "demand": [{"name": "cpu", "units": 1}]},
        separators=(",", ":"), sort_keys=True,
    ).encode()
    environment = os.environ.copy()
    environment.pop("HYDRA_WORKER_INSTANCE", None)

    @contextmanager
    def serve(label, ledger, enabled):
        settings = {
            "nix": str(nix),
            "nixStore": str(nix),
            "profiles": [selected | {"key": "fixture"}],
            "ledger": {
                "backend": "named-sqlite", "database": str(ledger), "executable": sqlite,
                "pool": "route-check", "resourceLimits": [{"name": "cpu", "maximum": 2}],
                "durableLaunches": True, "claimant": "19",
            },
        }
        if enabled is not None:
            settings["enableRouteCheck"] = enabled
        worker_config.write_text(json.dumps(settings))
        with socket.socket() as lease:
            lease.bind(("127.0.0.1", 0))
            host, port = lease.getsockname()
        log = work / f"{label}.log"
        with log.open("w") as output, subprocess.Popen(
                [worker, worker_config, f"{host}:{port}"], env=environment,
                stdout=output, stderr=subprocess.STDOUT) as process:
            try:
                deadline = time.monotonic() + 10
                while process.poll() is None and time.monotonic() < deadline:
                    try:
                        with socket.create_connection((host, port), timeout=0.2):
                            break
                    except OSError:
                        time.sleep(0.02)
                else:
                    raise AssertionError(f"{label} did not start: {log.read_text()}")
                assert process.poll() is None, log.read_text()
                yield {"host": host, "port": port, "timeoutMs": 2000, "claimant": "19"}
            finally:
                process.terminate()
                try:
                    process.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait(timeout=3)

    def pins(ledger):
        with closing(sqlite3.connect(ledger.as_uri() + "?mode=ro", uri=True, timeout=1)) as db:
            (history, scope), = db.execute("""
                SELECT lower(hex(l.identity)), lower(hex(r.identity))
                FROM hydra_resource_reserved_lineage l
                JOIN hydra_resource_worker_scope r USING (singleton)
                WHERE singleton = 1
            """)
        return {"history": history, "scope": scope}

    def snapshot(ledger):
        with closing(sqlite3.connect(ledger.as_uri() + "?mode=ro", uri=True, timeout=1)) as db:
            return ledger.read_bytes(), tuple(db.iterdump())

    def check(label, route, responded):
        probe_config.write_text(json.dumps(route))
        result = subprocess.run([worker, "--check-route", probe_config], env=environment,
                                capture_output=True, text=True, timeout=10)
        assert result.returncode == (0 if responded else 1), (label, result)
        reply = json.loads(result.stdout)
        assert set(reply) == {"claimant", "responded"}, (label, reply)
        assert reply["claimant"] == route["claimant"] and reply["responded"] is responded, (label, reply)

    with serve("original", database, True) as address:
        route = address | pins(database)
        before = snapshot(database)
        check("exact route on a fresh ledger", route, True)
        assert snapshot(database) == before, "fresh route check wrote to the ledger"

        # Keep a pending charged grant that an impure probe could consume or release.
        with closing(sqlite3.connect(database, timeout=1)) as db, db:
            db.execute("PRAGMA foreign_keys = ON")
            db.execute("INSERT INTO hydra_resource_reserved_requests "
                       "(request_id, generation, state) VALUES ('17', '2', 'pending')")
            db.execute("""
                INSERT INTO hydra_resource_reserved_grants
                  (request_id, generation, operation, claimant, descriptor, assignment, slot_held)
                VALUES ('17', '2', '29', '19', ?, '0', 1)
            """, (descriptor,))
            db.execute("""
                INSERT INTO hydra_resource_reserved_charges
                  (request_id, generation, operation, resource, units)
                VALUES ('17', '2', '29', X'637075', 1)
            """)
        before = snapshot(database)
        check("exact route with a held grant", route, True)
        for field in ("history", "scope"):
            other = ("1" if route[field][0] == "0" else "0") + route[field][1:]
            check(f"wrong {field}", route | {field: other}, False)
        check("wrong claimant", route | {"claimant": "23"}, False)
        assert snapshot(database) == before, "route checks changed the held grant or ledger"

    # Reserve a port without listening so no other process can claim the address.
    with socket.socket() as stopped:
        stopped.bind(("127.0.0.1", 0))
        check("no listener", route | {"port": stopped.getsockname()[1]}, False)
    assert snapshot(database) == before, "offline check changed the ledger"
    for label, enabled in (("default-disabled", None), ("explicitly-disabled", False), ("replacement", True)):
        with serve(label, database, enabled) as address:
            assert pins(database) == {key: route[key] for key in ("history", "scope")}
            ready = snapshot(database)
            check(label, route | address, enabled is True)
            assert snapshot(database) == ready, f"{label} route check wrote to the ledger"
    independent = work / "independent.sqlite"
    with serve("independent", independent, True) as address:
        activated = pins(independent)
        assert all(activated[key] != route[key] for key in activated), activated
        original, other = snapshot(database), snapshot(independent)
        check("independent worker with its own pins", address | activated, True)
        check("independent worker with the original pins", route | address, False)
        assert (snapshot(database), snapshot(independent)) == (original, other), (
            "probing a different live authority changed a ledger"
        )
    assert not forbidden.exists(), "a route probe invoked the configured Nix tool"
    print("Worker route check matched exact fresh and retained pins without changing the ledger.")


if __name__ == "__main__":
    fixture(*sys.argv[1:])
