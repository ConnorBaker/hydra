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
    sequence = "AG" * CASES.index("busy") + "AGLPGLAGAGPAG" if charged else "AG" * len(CASES)
    assert trace.read_text().startswith(sequence), trace.read_text()
    with closing(sqlite3.connect(data["ledger"])) as conn:
        assert conn.execute("SELECT claimant, enabled FROM hydra_resource_worker_gate ORDER BY claimant").fetchall() == [
            ("19", 1), ("20", 0),
        ]
        assert conn.execute("SELECT claimant, slot_held FROM hydra_resource_reserved_grants").fetchall() == (
            [("19", 1)] if charged else []
        )

    if charged:
        # Stop the pressure scaler first. A new baseline owner for B must
        # distinguish a requested zero from a completed drain.
        data.pop("pressure")
        data["workers"] = [data["workers"][1] | {"baseline": True}]
        config.write_text(json.dumps(data))
        state = directory / "builder-b.json"
        deployment = json.loads(state.read_text())
        meta = deployment["metadata"]
        previous = meta["labels"][ACTIVATION]
        assert previous == "active-1" and deployment["spec"]["replicas"] == 0
        assert deployment["spec"]["template"]["metadata"]["labels"][ACTIVATION] == previous
        assert meta["generation"] == 3 and deployment["status"] == ready(2)
        single(directory, scheduler, True, "not-drained", "G")

        deployment["status"] = dict(observedGeneration=meta["generation"])
        meta["resourceVersion"] = str(int(meta["resourceVersion"]) + 1)
        state.write_text(json.dumps(deployment))
        single(directory, scheduler, True, "deleting", "GL")
        single(directory, scheduler, True, "old-pod", "GLPGL")
        single(directory, scheduler, True, "ready", "GPGL", "activated")
        current = json.loads(state.read_text())
        labels = current["spec"]["template"]["metadata"]["labels"]
        assert labels[ACTIVATION] == current["metadata"]["labels"][ACTIVATION] == "active-3"
        assert current["spec"]["replicas"] == 1 and current["status"] == ready(4)
        single(directory, scheduler, True, "repeat", "G", "running")


ACTIVATION = "hydra.io/activation"


def list_pods(directory, flags, mode, trace, previous):
    target = json.loads((directory / "config.json").read_text())["workers"][-1]
    name, claimant = target["name"], target["claimant"]
    selector = f"hydra.io/worker={name},hydra.io/claimant={claimant},hydra.io/autoscale=true"
    assert flags == ["-l", selector, "--chunk-size=0", "-o", "json"], flags
    deployment = json.loads((directory / f"{name}.json").read_text())
    labels = deployment["spec"]["template"]["metadata"]["labels"]
    growing = deployment["spec"]["replicas"] == 0
    assert previous.endswith("G")
    trace.write_text(previous + "L")
    if mode == "list-failed":
        sys.exit(3)
    if mode == "old-pod" and not growing:
        assert labels[ACTIVATION] == "active-3"
        labels[ACTIVATION] = "active-1"
    if mode == "unmarked-pod":
        del labels[ACTIVATION]
    if mode == "wrong-pod":
        labels["hydra.io/claimant"] = "99"
    identity = f"{name}-{labels.get(ACTIVATION, 'initial')}"
    meta = dict(namespace="hydra", name=identity, uid=f"pod-{identity}", labels=labels)
    pod = dict(apiVersion="v1", kind="Pod", metadata=meta,
               status=dict(conditions=[dict(type="Ready", status="True")]))
    if mode == "deleting":
        meta["deletionTimestamp"] = "2025-05-01T00:00:00Z"
    if mode == "unready":
        pod["status"]["conditions"][0]["status"] = "False"
    items = [] if growing and mode != "deleting" else [pod]
    if mode == "missing-pod":
        items = []
    if mode == "extra-pod":
        items.append(pod | {"metadata": meta | {"name": "old", "uid": "pod-2"}})
    page = {"continue": "more"} if mode == "partial-list" else {}
    kind = "ServiceList" if mode == "wrong-list" else "List"
    print(json.dumps(dict(apiVersion="v1", kind=kind, metadata=page, items=items)))


def ready(generation):
    return dict(observedGeneration=generation, replicas=1, updatedReplicas=1, readyReplicas=1, availableReplicas=1)


def kubectl(args):
    directory = Path(__file__).parent
    assert args[:5] == ["--kubeconfig", str(directory / "cluster"), "--namespace", "hydra", "--request-timeout=10s"]
    action, target, *flags = args[5:]
    mode = (directory / "case").read_text()
    trace = directory / "trace"
    previous = trace.read_text()
    if action == "get" and target == "pods":
        return list_pods(directory, flags, mode, trace, previous)
    assert target in ("deployment/builder-a", "deployment/builder-b") and flags[-2:] == ["-o", "json"]
    state = directory / (target.split("/")[1] + ".json")
    deployment = json.loads(state.read_text())
    meta, spec, status = (deployment[key] for key in ["metadata", "spec", "status"])
    revision = "hydra.io/scale-revision"
    primary = mode == "pressure" and target == "deployment/builder-a"
    if action == "patch":
        assert not primary
        replicas = 0 if mode == "pressure" and "P" in previous else 1
        if target == "deployment/builder-b":
            with closing(sqlite3.connect(directory / "ledger.sqlite")) as db:
                assert db.execute("SELECT enabled FROM hydra_resource_worker_gate WHERE claimant='20'").fetchone() == (0,)
        assert flags[:2] == ["--type=merge", "-p"]
        body = json.loads(flags[2])
        nonce = body["metadata"]["labels"][revision]
        assert nonce and nonce != meta["labels"].get(revision)
        expected = {
            "metadata": {"uid": meta["uid"], "resourceVersion": meta["resourceVersion"], "labels": {revision: nonce}},
            "spec": {"replicas": replicas},
        }
        if spec["replicas"] == 0 and replicas == 1:
            # Only a drained transition may roll the template. Repeated writes
            # to an existing replica fence old requests without replacing it.
            assert previous.endswith("GL") and nonce == f"active-{meta['generation']}"
            expected["metadata"]["labels"][ACTIVATION] = nonce
            expected["spec"]["template"] = {"metadata": {"labels": {ACTIVATION: nonce}}}
            meta["labels"][ACTIVATION] = nonce
            spec["template"]["metadata"]["labels"][ACTIVATION] = nonce
        elif ACTIVATION in meta["labels"]:
            assert nonce.startswith("active-") and nonce != meta["labels"][ACTIVATION]
        assert body == expected, body
        version = meta["resourceVersion"]
        meta["resourceVersion"] = str(int(version) + 1)
        meta["labels"][revision] = nonce
        if spec["replicas"] != replicas:
            spec["replicas"] = replicas
            meta["generation"] += 1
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
        if mode == "no-status":
            del deployment["status"]
        if mode == "stale-zero":
            status["observedGeneration"] -= 1
        if mode == "draining":
            status["replicas"] = 1
        if mode == "terminating":
            status["terminatingReplicas"] = 1
        if previous.endswith("P") and spec["replicas"] == 1 and mode != "delayed":
            # PATCH acknowledged the spec. Status catches up in a separate
            # resource version, which must preserve the activation identity.
            status = deployment["status"] = ready(meta["generation"])
            meta["resourceVersion"] = str(int(meta["resourceVersion"]) + 1)
            state.write_text(json.dumps(deployment))
            if mode == "wrong-activation":
                del spec["template"]["metadata"]["labels"][ACTIVATION]
            if mode == "stale":
                status["observedGeneration"] -= 1
            if mode == "rolling":
                status["updatedReplicas"] = 0
            if mode == "wrong-revision":
                del meta["labels"][revision]
    print(json.dumps(deployment))


def single(directory, scheduler, charged, mode, calls, expected=None):
    config = directory / "config.json"
    data = json.loads(config.read_text())
    worker, = data["workers"]
    who = worker["claimant"]
    (directory / "case").write_text(mode)
    trace = directory / "trace"
    trace.write_text("")
    result = subprocess.run([scheduler, "warm-pool", config, "--once"], capture_output=True, timeout=30)
    assert trace.read_text() == calls, (mode, result, trace.read_text())
    if expected is None:
        assert result.returncode == 1 and not result.stdout, (mode, result)
    else:
        assert result.returncode == 0 and json.loads(result.stdout) == {
            "claimant": who, "name": worker["name"], "action": expected,
        }, (mode, result)
    gates = {who: int(expected in {"activated", "running"})}
    if who != "19":
        gates["19"] = 1
    with closing(sqlite3.connect(data["ledger"])) as conn:
        assert dict(conn.execute("SELECT claimant, enabled FROM hydra_resource_worker_gate")) == gates, mode
        assert conn.execute("SELECT claimant, slot_held FROM hydra_resource_reserved_grants").fetchall() == [
            ("19", 1),
        ] * charged, mode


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
        warm = name == "builder-a" and not charged
        (directory / f"{name}.json").write_text(json.dumps(dict(
            apiVersion="apps/v1", kind="Deployment",
            metadata=dict(name=name, namespace="hydra", uid=uid, labels=labels,
                          annotations={"hydra.io/history": pin["history"], "hydra.io/scope": pin["scope"]},
                          resourceVersion="8", generation=1),
            spec=dict(template=dict(metadata=dict(labels=labels)), replicas=int(warm), strategy=dict(type="Recreate")),
            status=ready(1) if warm else dict(observedGeneration=1),
        )))

    def turn(mode, calls, expected=None):
        single(directory, scheduler, charged, mode, calls, expected)

    if charged:
        turn("history", "G")
        turn("scope", "G")
        turn("replaced", "G")
        turn("wrong-worker", "G")
        for mode in ("no-status", "stale-zero", "draining", "terminating"):
            turn(mode, "G")
        for mode in ("deleting", "list-failed", "partial-list", "wrong-list"):
            turn(mode, "GL")
        turn("delayed", "GLPG", "warming")
        turn("lost", "GP")
        turn("unchanged", "GP")
        turn("wrong-revision", "GPG")
        turn("stale", "GPG", "warming")
        turn("rolling", "GPG", "warming")
        turn("wrong-activation", "GPG")
        for mode in ("missing-pod", "unmarked-pod", "wrong-pod", "unready", "extra-pod", "deleting", "partial-list"):
            turn(mode, "GPGL")
    turn("ready", "GPGL" if charged else "GPG", "activated")
    turn("repeat", "G", "running")
    pressure(directory, scheduler, charged)


if __name__ == "__main__":
    if sys.argv[1] == "--kubeconfig":
        try:
            kubectl(sys.argv[1:])
        except Exception:
            # A mock bug must not count as an expected provider refusal.
            with (Path(__file__).parent / "trace").open("a") as trace:
                trace.write("!")
            raise
    else:
        for charged in (True, False):
            with TemporaryDirectory() as tmp:
                fixture(Path(tmp).resolve(), *sys.argv[1:], charged)
