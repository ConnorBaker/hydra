"""Drive the scheduler with SQLite enrollments and a scripted derivation reader."""

from contextlib import closing
import json
from pathlib import Path
from select import select
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic


def descriptor(work):
    return "hydra-realization:1:" + json.dumps(work, sort_keys=True, separators=(",", ":"))


def metadata(args):
    root = Path(__file__).parent
    case = root.name
    store = args[args.index("--store") + 1]
    drv = Path(args[-1])
    trace = root / "reads"
    with trace.open("a") as log:
        print(store, drv, file=log)
    count = len(trace.read_text().splitlines())
    if (count == 1 and case == "offline") or (count > 1 and case == "lost"):
        sys.exit(1)
    if count == 1 and case == "malformed":
        print("{")
        return
    system = "x"
    if store == "other" or drv.parent == Path("/other/store") or drv.name == "second.drv":
        system = "y"
    if (case == "replan" and count >= 2) or (case == "sweeps" and count >= 3):
        system = "y"
    outputs = {"out": {"path": "out"}, "dev": {"path": "dev"}}
    job = dict(version=4, system=system, outputs=outputs, inputs=dict(drvs={}, srcs=[]))
    key = "other.drv" if count == 1 and case == "missing" else drv.name
    print(json.dumps(dict(version=4, derivations={key: job})))


def trial(directory, scheduler, sqlite, case):
    root = directory / case
    root.mkdir()
    nix = root / "nix"
    nix.write_text(f"#!{sys.executable}\n" + Path(__file__).read_text())
    nix.chmod(0o700)
    runs, ledger = root / "registry", root / "ledger"
    routes, workers, offers = [], [], []
    cited = case in {"citation", "citation-pending"}
    for i, worker in enumerate(("A", "B")):
        route = dict(claimant=str(i + 1), host="127.0.0.1", port=4401 + i)
        routes.append(route)
        stores = dict(storeDir="/other/store" if i and case == "namespace" else "/nix/store",
                      originStore="origin", targetStore=worker)
        scope = dict(key="native", **stores, metadataStore="other" if i and case == "store" else "primary",
                     systems=["y" if i and case in {"store", "namespace", "derivation", "replan"} else "x"])
        if not i and case in {"system", "store", "namespace", "derivation"}:
            scope["systems"] = ["unsupported"]
        workers.append(dict(**route, launchScopes=[scope]))
        drv = "second.drv" if i and case == "derivation" else "test.drv"
        # Both workers support both outputs. Only B's offer names the cited one.
        output = "dev" if i and cited else "out"
        work = dict(profile="native", **stores, derivationPath=f"{stores['storeDir']}/{drv}",
                    outputName=output, outputPath=f"{stores['storeDir']}/{output}")
        offers.append(dict(id=worker, worker=worker, operation=str(i + 11), claimant=route["claimant"],
                           descriptor=descriptor(work),
                           demand=[dict(name="slot", units=1)]))
    config = root / "queue.json"
    settings = dict(
        sqlite=sqlite, registrations=str(runs), ledger=str(ledger), pool="test", evaluationScopes=[],
        resourceLimits=[dict(name="slot", maximum=2 if case == "outputs" else 1)], reportAuthority=case, realizationWorkers=routes,
        realizationEligibility=dict(nix=str(nix), nixStore=str(nix), workers=workers),
    )
    if case == "citation-pending":
        settings["registrationPageSize"] = 1
    config.write_text(json.dumps(settings))
    command = [scheduler, "reconcile", config]
    subprocess.run([*command, "--once"], check=True, stdout=subprocess.PIPE, timeout=30)

    batches = [offers] * {"scale": 16, "sweeps": 2}.get(case, 1)
    if case == "outputs":
        batches = []
        for name, path in [("out", "out"), ("dev", "out"), ("missing", "out"), ("dev", "dev")]:
            work = json.loads(offers[0]["descriptor"].split(":", 2)[2])
            work.update(outputName=name, outputPath="/nix/store/" + path)
            batches.append([offers[0] | {"descriptor": descriptor(work)}])
    with closing(sqlite3.connect(runs)) as db, db:
        for i, batch in enumerate(batches):
            output = json.loads(batch[0]["descriptor"].split(":", 2)[2])["outputName"]
            evidence = {"placements": batch}
            if cited:
                output = "dev"
                evidence["headlessReport"] = dict(
                    name=["job"], ordinal="0", derivation="/nix/store/test.drv", output=output,
                    outputs=[["dev", "/nix/store/dev"], ["out", "/nix/store/out"]], originStore="origin")
            db.execute("INSERT INTO hydra_realization_intents VALUES (?,?,'0',?,?,'0',?)",
                       (i, str(i + 1), b'["job"]', output.encode(), json.dumps(evidence).encode()))
        db.execute("UPDATE hydra_realization_range SET next_request=?", (len(batches),))

    if case == "citation-pending":
        # Recover a prepared proposal left by an older scheduler. Its receipt
        # is absent, so retry needs the same check as a fresh proposal.
        outer = json.dumps(dict(work=offers[0]["descriptor"], demand=offers[0]["demand"]),
                           sort_keys=True, separators=(",", ":")).encode()
        with closing(sqlite3.connect(ledger)) as db, db:
            db.execute("INSERT INTO hydra_grant_proposals VALUES (?,?,'0','11','1',NULL,?,NULL)",
                       (b"test", str(2**63), outer))
        subprocess.run([*command, "--once"], check=True, stdout=subprocess.PIPE, timeout=30)
        with closing(sqlite3.connect(ledger)) as db:
            assert not db.execute("SELECT 1 FROM hydra_resource_reserved_grants").fetchall()
            assert db.execute("SELECT operation,receipt FROM hydra_grant_proposals").fetchall() == [("11", None)]
        assert not (root / "reads").exists()
        print(case, "no grant or metadata read", flush=True)
        return
    if case == "sweeps":
        # Metadata changes for the remaining request in this same process.
        with subprocess.Popen(command, stdout=subprocess.PIPE) as process:
            try:
                plans, buffer = [], b""
                deadline = monotonic() + 30
                while len(plans) < 2:
                    if not select([process.stdout], [], [], max(0, deadline - monotonic()))[0]:
                        raise TimeoutError(plans)
                    chunk = process.stdout.read1()
                    assert chunk, plans
                    *lines, buffer = (buffer + chunk).split(b"\n")
                    plans.extend(e for e in map(json.loads, lines) if e["event"] == "planning")
            finally:
                process.terminate()
        assert [(p["sweep"], p["readyRequests"]) for p in plans[:2]] == [("0", 2), ("1", 0)], plans
    else:
        events = [json.loads(line) for line in subprocess.check_output([*command, "--once"], timeout=30).splitlines()]
        plans = [event for event in events if event["event"] == "planning"]
    reads = (root / "reads").read_text().splitlines()
    print(case, len(reads), [p["readyRequests"] for p in plans], flush=True)
    if case in {"replan", "lost"}:
        # Invalidate A between proposal and submission. A changed system
        # admits B on a new plan, while a lost observation admits neither.
        selections = [row["alternative"] for p in plans for row in p["selections"]]
        assert selections == (["A", "B"] if case == "replan" else ["A"]), plans
        assert any(e.get("reason") == "policy" and e["operation"] == "11" for e in events), events
    with closing(sqlite3.connect(ledger)) as db:
        proposals = db.execute("SELECT request_id, operation FROM hydra_grant_proposals ORDER BY request_id").fetchall()
        grants = db.execute("""
            SELECT request_id, operation, claimant, assignment, slot_held, descriptor
            FROM hydra_resource_reserved_grants ORDER BY request_id
        """).fetchall()
    assert proposals == [(row[0], row[1]) for row in grants], (case, proposals)
    expected = [(0, 0)] if case in {"scale", "sweeps"} else [(0, 1)]
    if case == "outputs":
        expected = [(0, 0), (3, 0)]
    if case == "lost":
        expected = []
    assert len(grants) == len(expected), (case, grants)
    for row, (request, i) in zip(grants, expected):
        offer = batches[request][i]
        assert row[:5] == (str(2**63 + request), offer["operation"], offer["claimant"], "0", 1), (case, row)
        assert json.loads(row[5]) == dict(work=offer["descriptor"], demand=offer["demand"])
    # One planning read per distinct small document, plus a fresh read
    # per submission. Failed reads must leave the next attempt free to retry.
    if case == "sweeps":
        assert len(reads) >= 3, reads
    elif case == "lost":
        assert len(reads) >= 2, reads
    else:
        count = {"scale": 2, "system": 2, "replan": 4, "citation": 2}.get(case, 3)
        assert len(reads) == count, (case, reads)
    if case == "scale":
        assert plans[0]["readyRequests"] == 16
    if case == "outputs":
        assert plans[0]["readyRequests"] == 2


if __name__ == "__main__":
    if sys.argv[1] == "--store":
        metadata(sys.argv[1:])
    else:
        with TemporaryDirectory() as tmp:
            for case in ["scale", "store", "namespace", "derivation", "system", "outputs",
                         "offline", "malformed", "missing", "replan", "lost", "sweeps", "citation", "citation-pending"]:
                trial(Path(tmp).resolve(), *sys.argv[1:], case)
