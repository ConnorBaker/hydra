"""Drive named admission and cold scheduler replay against an actual local Nix worker."""

from contextlib import ExitStack, closing
import json
import os
from pathlib import Path
import shlex
import socket
import sqlite3
import subprocess
import sys
import time


def wait_for(check):
    deadline = time.monotonic() + 30
    while time.monotonic() < deadline:
        if check():
            return
        time.sleep(0.1)
    raise RuntimeError("named realization fixture timed out")


def stop(process):
    process.terminate()
    process.wait(timeout=5)


def fixture(scheduler, worker, sqlite, nix, nix_store, bash, system, directory):
    work = Path(directory).resolve(strict=True)
    root = work / "store"
    store = f"local?store={root}&state={work / 'state'}&log={work / 'log'}"
    environment = os.environ | {
        "NIX_CONF_DIR": str(work / "nix-conf"),
        "NIX_USER_CONF_FILES": "",
        "NIX_CONFIG": (
            "experimental-features = nix-command\nplugin-files =\n"
            "builders =\nmax-jobs = 1\nbuild-users-group =\n"
            "sandbox = false\nsubstitute = false\n"
        ),
    }
    gate = work / "gate"
    os.mkfifo(gate)
    job = work / "job.nix"
    job.write_text(f"""
      derivation {{
        name = "hydra-named-realization";
        system = {json.dumps(system)};
        builder = {json.dumps(bash)};
        gate = {json.dumps(str(gate))};
        args = [ "-c" ''
          set -eu
          exec 3<> "$gate"
          printf ready > "$gate.ready"
          IFS= read -r -t 60 release <&3
          test "$release" = release
          printf realized > "$out"
        '' ];
      }}
    """)

    def tool(*args):
        return subprocess.check_output(args, env=environment, timeout=15, text=True).strip()

    drv = tool(Path(nix).with_name("nix-instantiate"), "--store", store, "--eval-store", store, job)
    output = tool(nix_store, "--store", store, "--query", "--outputs", drv)
    builds = work / "launches"
    wrapper = work / "worker-nix"
    wrapper.write_text(
        f"#!{bash}\n"
        'for argument in "$@"; do\n'
        f'  if test "$argument" = build; then echo build >> {shlex.quote(str(builds))}; fi\n'
        'done\n'
        f'exec {shlex.quote(nix)} "$@" 2>> {shlex.quote(str(work / "nix.log"))}\n'
    )
    wrapper.chmod(0o700)
    registrations = work / "registrations.sqlite"
    limits = [{"name": "cpu", "maximum": 2}, {"name": "jobs", "maximum": 1}]
    demand = [{"name": "cpu", "units": 2}, {"name": "jobs", "units": 1}]
    expected = {"profile": "builder", "derivationPath": drv, "outputName": "out",
                "outputPath": output, "originStore": store, "targetStore": store, "storeDir": str(root)}
    launch = "hydra-realization:1:" + json.dumps(expected, separators=(",", ":"), sort_keys=True)
    offer = {"id": "choice", "worker": "native", "operation": "73", "claimant": "19",
             "descriptor": launch, "demand": demand}
    one, two = work / "one.sqlite", work / "two.sqlite"

    def run(ledger, port=None, *, reject=False):
        config = work / "scheduler.json"
        config.write_text(json.dumps({
            "sqlite": sqlite, "ledger": str(ledger), "registrations": str(registrations),
            "pool": "build", "resourceLimits": limits, "evaluationScopes": [],
            "realizationWorkers": [{"host": "127.0.0.1", "port": port or 1, "claimant": "19"}],
        }))
        command = "reconcile" if port is None else "execute-realizations"
        result = subprocess.run([scheduler, command, config, "--once"], timeout=15, capture_output=True)
        assert (result.returncode == 0) != reject, result

    run(one)
    run(two)
    # Seed only an enrollment. Both independent ledgers must plan and grant it.
    with closing(sqlite3.connect(registrations)) as db, db:
        db.execute("INSERT INTO hydra_realization_intents VALUES (0,'1','0',?,?, '0',?)",
                   (b'["job"]', b"out", json.dumps({"placements": [offer]}).encode()))
        db.execute("UPDATE hydra_realization_range SET next_request=1")

    def state(ledger):
        with closing(sqlite3.connect(ledger)) as db:
            rows = db.execute("""
                SELECT r.state, g.slot_held, l.state, g.request_id, g.generation, g.operation,
                       g.claimant, g.assignment, g.descriptor
                FROM hydra_resource_reserved_grants g
                JOIN hydra_resource_reserved_requests r USING(request_id, generation)
                LEFT JOIN hydra_resource_worker_launches l USING(request_id, generation, assignment)
            """).fetchall()
            assert len(rows) == 1, rows
            row = rows[0]
            assert row[3:8] == (str(2**63), "0", "73", "19", "0"), row
            assert json.loads(row[8]) == {"work": launch, "demand": demand}
            assert db.execute("""
                SELECT CAST(resource AS TEXT), units FROM hydra_resource_reserved_charges
                ORDER BY resource
            """).fetchall() == [("cpu", 2), ("jobs", 1)]
            return row[:3]

    for ledger in (one, two):
        run(ledger)
        assert state(ledger) == ("pending", 1, None)

    with ExitStack() as stack:
        def start(ledger, trust=False):
            config = ledger.with_suffix(".json")
            options = {"backend": "named-sqlite", "database": str(ledger), "executable": sqlite,
                       "resourceLimits": limits, "pool": "build", "durableLaunches": True, "claimant": "19"}
            if trust:
                # Only this controlled direct client and foreground shell run in this store.
                options["trustDirectSuccess"] = True
            config.write_text(json.dumps({
                "nix": str(wrapper), "nixStore": nix_store, "ledger": options,
                "launchScopes": [{"key": "builder", "originStore": store, "targetStore": store,
                                  "storeDir": str(root), "systems": [system]}],
            }))
            with socket.socket() as address:
                address.bind(("127.0.0.1", 0))
                port = address.getsockname()[1]
            process = subprocess.Popen([worker, config, f"127.0.0.1:{port}"], env=environment)
            stack.callback(stop, process)

            def ready():
                assert process.poll() is None
                try:
                    with socket.create_connection(("127.0.0.1", port), timeout=0.3):
                        return True
                except OSError:
                    return False

            wait_for(ready)
            return port

        primary = start(one, trust=True)
        other = start(two)
        run(one, other, reject=True)
        assert state(two) == ("pending", 1, None)
        # A damaged charge vector must fail closed even when the descriptor
        # and assignment are still intact. Restore the row before retrying.
        with closing(sqlite3.connect(one)) as db, db:
            charge = db.execute("SELECT * FROM hydra_resource_reserved_charges WHERE resource=?",
                                (b"cpu",)).fetchone()
            db.execute("DELETE FROM hydra_resource_reserved_charges WHERE resource=?", (b"cpu",))
        run(one, primary, reject=True)
        with closing(sqlite3.connect(one)) as db, db:
            assert not db.execute("SELECT * FROM hydra_resource_worker_launches").fetchall()
            db.execute("INSERT INTO hydra_resource_reserved_charges VALUES (?,?,?,?,?)", charge)
        run(one, primary)
        wait_for((work / "gate.ready").exists)
        run(one, primary)
        assert state(one) == ("pending", 1, "claimed")
        assert not Path(output).exists()
        assert builds.read_text().splitlines() == ["build"]
        fd = os.open(gate, os.O_WRONLY | os.O_NONBLOCK)
        try:
            os.write(fd, b"release\n")
        finally:
            os.close(fd)

        def completed(ledger, port, held):
            run(ledger, port)
            return state(ledger) == ("succeeded", held, "retired-claimed")

        wait_for(lambda: completed(one, primary, 0))
        assert Path(output).read_text() == "realized"
        run(one)
        assert completed(one, primary, 0)
        assert builds.read_text().splitlines() == ["build"]
        # The same local success at a worker without a quiescence policy
        # leaves its own independent charge in force even on exact replay.
        wait_for(lambda: completed(two, other, 1))
        assert completed(two, other, 1)
        assert builds.read_text().splitlines() == ["build", "build"]

        # Only the settled ledger has space for a second full demand.
        with closing(sqlite3.connect(registrations)) as db, db:
            db.execute("INSERT INTO hydra_realization_intents VALUES (1,'2','0',?,?, '0',?)",
                       (b'["job"]', b"out", json.dumps({"placements": [offer]}).encode()))
            db.execute("UPDATE hydra_realization_range SET next_request=2")
        run(one)
        run(two)
        assert state(two) == ("succeeded", 1, "retired-claimed")

        def next_state():
            with closing(sqlite3.connect(one)) as db:
                return db.execute("""
                    SELECT state, slot_held FROM hydra_resource_reserved_requests
                    JOIN hydra_resource_reserved_grants USING(request_id, generation)
                    WHERE request_id=?
                """, (str(2**63 + 1),)).fetchone()

        assert next_state() == ("pending", 1)
        wait_for(lambda: run(one, primary) is None and next_state() == ("succeeded", 0))
        assert builds.read_text().splitlines() == ["build"] * 3


if __name__ == "__main__":
    fixture(*sys.argv[1:])
