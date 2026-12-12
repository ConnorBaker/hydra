"""Run the scheduler on SQLite assignments with synthetic kubectl and CPU samples."""

from contextlib import closing
import json
from pathlib import Path
import select
import sqlite3
import subprocess
import sys
import time
from tempfile import TemporaryDirectory


# One source GET per sweep publishes that turn's pair before the standby
# samples it. The same load sequence runs with and without a grant.
CASES = ["missing", "malformed", "prestart", "old", "future", "scope", "clock", "short", "unknown", "reset", "idle",
         "low", "same-clock", "busy", "replay", "missing", "missing"]


def publish(directory, index):
    path = directory / "pair.json"
    case = CASES[index] if index < len(CASES) else "missing"
    if case == "missing":
        path.unlink(missing_ok=True)
    elif case == "malformed":
        path.write_text("{")
    elif case != "replay":
        meter = json.loads((directory / "config.json").read_text())["pressure"][0]["meter"]["expected"]
        if case == "scope":
            meter["scope"]["identity"] = "other"
        if case == "clock":
            meter["clockId"] = "previous-boot"
        stamp = time.time_ns() // 1_000_000
        if case == "prestart":
            stamp = int((directory / "prestart").read_text())
        if case == "future":
            stamp += 60_000
        last = (index + 1 - (case == "same-clock")) * 100_000_000
        interval = {"old": 61_000_000, "short": 999_999}.get(case, 1_000_000)
        cpu = {"old": 30_500_001, "reset": -1, "idle": 0, "low": 500_000}.get(case, 500_001)
        path.write_text(json.dumps(dict(
            meter=meter, lastAtMs=stamp,
            first=dict(incarnation="instance", clockUsec=last - interval, cpuUsec=1),
            last=dict(incarnation="instance", clockUsec=last, cpuUsec=None if case == "unknown" else 1 + cpu),
        )))


def pressure(directory, scheduler, charged):
    config = directory / "config.json"
    data = json.loads(config.read_text())
    meter = dict(worker="builder-a", incarnation="instance", clockId="boot",
                 scope=dict(provider="linux-cgroup-v2", identity="pool-a",
                            domain="resourceGroup", memoryBasis="charged"))
    rule = dict(source="19", standby="20", minIntervalUsec=1_000_000, cpuMilli=501,
                meter=dict(sample=str(directory / "pair.json"), expected=meter,
                           maxAgeUsec=60_000_000, persistUsec=30_000_000))
    data["workers"][0]["baseline"] = True
    data["workers"].append(dict(name="builder-b", claimant="20", uid="standby", baseline=False))
    data.update(pressure=[rule], intervalMs=100)
    config.write_text(json.dumps(data))
    (directory / "case").write_text("pressure")
    trace = directory / "trace"
    trace.write_text("")
    # Subsequent turns must see the first replay as idle, followed by a
    # conditional contraction after graceMs. No restart resets the watermark.
    (directory / "prestart").write_text(str(time.time_ns() // 1_000_000))
    with subprocess.Popen([scheduler, "warm-pool", config], stdout=subprocess.PIPE) as process:
        try:
            expires = time.monotonic() + 45
            raw = b""
            while raw.count(b"\n") < 2 * len(CASES):
                assert select.select([process.stdout], [], [], max(0, expires - time.monotonic()))[0], raw
                chunk = process.stdout.read1()
                assert chunk, raw
                raw += chunk
        finally:
            process.terminate()
    rows = raw.splitlines()
    for i, case in enumerate(CASES):
        assert json.loads(rows[2 * i]) == dict(name="builder-a", claimant="19", action="running")
        action = "cold"
        if charged and i >= CASES.index("busy"):
            action = ["activated", "waiting", "scaledDown", "cold"][i - CASES.index("busy")]
        assert json.loads(rows[2 * i + 1]) == dict(
            name="builder-b", claimant="20", action=action,
            pressure=(dict(source="19", cpuMilli=501, clockUsec=(i + 1) * 100_000_000)
                      if action == "activated" else dict(source="19", cpuMilli=None)),
        ), (case, rows)
    sequence = "AG" * CASES.index("busy") + "AGPGAGAGPAG" if charged else "AG" * len(CASES)
    assert trace.read_text().startswith(sequence), trace.read_text()
    with closing(sqlite3.connect(data["ledger"])) as conn:
        assert conn.execute("SELECT claimant, enabled FROM hydra_resource_worker_gate ORDER BY claimant").fetchall() == [
            ("19", 1), ("20", 0),
        ]
        assert conn.execute("SELECT claimant, slot_held FROM hydra_resource_reserved_grants").fetchall() == (
            [("19", 1)] if charged else []
        )


def kubectl(args):
    directory = Path(__file__).parent
    assert args[:5] == ["--kubeconfig", str(directory / "cluster"), "--namespace", "hydra", "--request-timeout=10s"]
    action, target, *flags = args[5:]
    assert target in ("deployment/builder-a", "deployment/builder-b") and flags[-2:] == ["-o", "json"]
    state = directory / (target.split("/")[1] + ".json")
    deployment = json.loads(state.read_text())
    meta, spec, status = (deployment[key] for key in ["metadata", "spec", "status"])
    revision = "hydra.io/scale-revision"
    mode = (directory / "case").read_text()
    trace = directory / "trace"
    previous = trace.read_text()
    primary = mode == "pressure" and target == "deployment/builder-a"
    if action == "patch":
        assert not primary
        replicas = 0 if mode == "pressure" and "P" in previous else 1
        if mode == "pressure":
            with closing(sqlite3.connect(directory / "ledger.sqlite")) as db:
                assert db.execute("SELECT enabled FROM hydra_resource_worker_gate WHERE claimant='20'").fetchone() == (0,)
        assert flags[:2] == ["--type=merge", "-p"]
        body = json.loads(flags[2])
        nonce = body["metadata"]["labels"][revision]
        assert nonce and nonce != meta["labels"].get(revision)
        assert body == {
            "metadata": {"uid": meta["uid"], "resourceVersion": meta["resourceVersion"], "labels": {revision: nonce}},
            "spec": {"replicas": replicas},
        }
        version = meta["resourceVersion"]
        meta["resourceVersion"] = str(int(version) + 1)
        meta["labels"][revision] = nonce
        if spec["replicas"] != replicas:
            spec["replicas"] = replicas
            meta["generation"] += 1
        status["observedGeneration"] = meta["generation"]
        state.write_text(json.dumps(deployment))
        trace.write_text(previous + "P")
        if mode == "lost":
            sys.exit(3)
        if mode == "unchanged":
            meta["resourceVersion"] = version
    else:
        assert action == "get" and len(flags) == 2
        if primary:
            index = previous.count("A")
            with closing(sqlite3.connect(directory / "ledger.sqlite")) as db:
                gates = dict(db.execute("SELECT claimant, enabled FROM hydra_resource_worker_gate"))
                held = db.execute("SELECT claimant, slot_held FROM hydra_resource_reserved_grants").fetchall()
                assert held in ([], [("19", 1)])
                warm = bool(held) and CASES.index("busy") < index <= CASES.index("busy") + 2
                assert gates == {"19": 1, "20": int(warm)}
            publish(directory, index)
        trace.write_text(previous + ("A" if primary else "G"))
        if mode in {"history", "scope"}:
            key = "hydra.io/" + mode
            old = meta["annotations"][key]
            meta["annotations"][key] = ("0" if old[0] != "0" else "1") + old[1:]
        if mode == "replaced":
            meta["uid"] = "replacement"
        if mode == "wrong-worker":
            spec["template"]["metadata"]["labels"]["hydra.io/claimant"] = "20"
        if previous.endswith("P"):
            if mode == "stale":
                status["observedGeneration"] -= 1
            if mode == "rolling":
                status["updatedReplicas"] = 0
            if mode == "wrong-revision":
                del meta["labels"][revision]
    print(json.dumps(deployment))


def fixture(directory, lean, source, sqlite, scheduler, charged):
    db = directory / "ledger.sqlite"
    pin = json.loads(subprocess.check_output(
        [lean, "-DwarningAsError=true", "--run", source, sqlite, db, "seed" if charged else "empty"], timeout=60,
    ))
    program = directory / "kubectl"
    program.write_text(f"#!{sys.executable}\n" + Path(__file__).read_text())
    program.chmod(0o700)
    config = directory / "config.json"
    config.write_text(json.dumps(dict(
        **pin, ledger=str(db), sqlite=sqlite, graceMs=10, intervalMs=1000,
        workers=[dict(name="builder-a", claimant="19", uid="original", baseline=not charged)],
        kubernetes=dict(kubectl=str(program), kubeconfig=str(directory / "cluster"), namespace="hydra"),
    )))
    for name, claimant, uid in [("builder-a", "19", "original"), ("builder-b", "20", "standby")]:
        labels = {"hydra.io/worker": name, "hydra.io/claimant": claimant, "hydra.io/autoscale": "true"}
        (directory / f"{name}.json").write_text(json.dumps(dict(
            apiVersion="apps/v1", kind="Deployment",
            metadata=dict(name=name, namespace="hydra", uid=uid, labels=labels,
                          annotations={"hydra.io/history": pin["history"], "hydra.io/scope": pin["scope"]},
                          resourceVersion="8", generation=1),
            spec=dict(template=dict(metadata=dict(labels=labels)), replicas=0, strategy=dict(type="Recreate")),
            status=dict(replicas=1, updatedReplicas=1, readyReplicas=1, availableReplicas=1, observedGeneration=1),
        )))

    def turn(mode, calls, expected=None):
        (directory / "case").write_text(mode)
        trace = directory / "trace"
        trace.write_text("")
        result = subprocess.run([scheduler, "warm-pool", config, "--once"], capture_output=True, timeout=30)
        assert trace.read_text() == calls, (mode, result, trace.read_text())
        if expected is None:
            assert result.returncode == 1 and not result.stdout, (mode, result)
        else:
            assert result.returncode == 0 and json.loads(result.stdout) == {
                "claimant": "19", "name": "builder-a", "action": expected,
            }, (mode, result)
        with closing(sqlite3.connect(db)) as conn:
            assert conn.execute("SELECT claimant, enabled FROM hydra_resource_worker_gate").fetchall() == [
                ("19", int(expected in {"activated", "running"})),
            ], mode
            assert conn.execute("SELECT claimant, slot_held FROM hydra_resource_reserved_grants").fetchall() == [
                ("19", 1),
            ] * charged, mode

    if charged:
        turn("history", "G")
        turn("scope", "G")
        turn("replaced", "G")
        turn("wrong-worker", "G")
        turn("lost", "GP")
        turn("unchanged", "GP")
        turn("wrong-revision", "GPG")
        turn("stale", "GPG", "warming")
        turn("rolling", "GPG", "warming")
    turn("ready", "GPG", "activated")
    turn("repeat", "G", "running")
    pressure(directory, scheduler, charged)


if __name__ == "__main__":
    if sys.argv[1] == "--kubeconfig":
        kubectl(sys.argv[1:])
    else:
        for charged in (True, False):
            with TemporaryDirectory() as tmp:
                fixture(Path(tmp).resolve(), *sys.argv[1:], charged)
