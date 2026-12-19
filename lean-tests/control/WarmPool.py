"""Run the scheduler on SQLite assignments with synthetic kubectl and CPU samples."""

from contextlib import closing
import json
import os
from pathlib import Path
import select
import shutil
import signal
import sqlite3
import subprocess
import sys
import time
from tempfile import TemporaryDirectory


# One source GET per sweep publishes that turn's pair before the standby
# samples it. The same load sequence runs with and without a grant.
CASES = ["missing", "malformed", "prestart", "old", "future", "scope", "clock", "short", "unknown", "reset", "idle",
         "low", "same-clock", "busy", "replay", "missing", "missing"]


def publish(directory, index, config=None):
    path = directory / "pair.json"
    case = CASES[index] if index < len(CASES) else "missing"
    if case == "missing":
        path.unlink(missing_ok=True)
    elif case == "malformed":
        path.write_text("{")
    elif case != "replay":
        meter = json.loads((config or directory / "config.json").read_text())["pressure"][0]["meter"]["expected"]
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


def check_inventory(conn, charged, standby=False, claimed=False):
    grants = [("1", "0", "7", "19", "0", 1)] * charged
    charges = [("1", "0", "7", b"cpu", 1)] * charged
    if standby:
        grants.append(("2", "0", "8", "20", "0", 1))
        charges.append(("2", "0", "8", b"cpu", 1))
    assert conn.execute(
        "SELECT request_id, generation, operation, claimant, assignment, slot_held "
        "FROM hydra_resource_reserved_grants ORDER BY request_id"
    ).fetchall() == grants
    assert conn.execute(
        "SELECT request_id, generation, operation, resource, units FROM hydra_resource_reserved_charges "
        "ORDER BY request_id"
    ).fetchall() == charges
    assert conn.execute(
        "SELECT request_id, generation, assignment, state FROM hydra_resource_worker_launches"
    ).fetchall() == [("2", "0", "0", "claimed")] * claimed


def pressure_rule(directory):
    meter = dict(worker="builder-a", incarnation="instance", clockId="boot",
                 scope=dict(provider="linux-cgroup-v2", identity="pool-a",
                            domain="resourceGroup", memoryBasis="charged"))
    return dict(source="19", standby="20", minIntervalUsec=1_000_000, cpuMilli=501,
                meter=dict(sample=str(directory / "pair.json"), expected=meter,
                           maxAgeUsec=60_000_000, persistUsec=30_000_000))


def pressure(directory, scheduler, charged, lean, source):
    config = directory / "config.json"
    data = json.loads(config.read_text())
    data["workers"][0]["baseline"] = True
    data["workers"].append(dict(name="builder-b", claimant="20", uid="standby", baseline=False))
    data.update(pressure=[pressure_rule(directory)], intervalMs=100)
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
    # Deployment GET (A source, G standby), serving inventory S, drain list L and PATCH P.
    sequence = "ASG" * len(CASES)
    if charged:
        sequence = "ASG" * CASES.index("busy") + "ASGLPGS" + "ASGS" + "ASGSP" + "ASG"
    assert trace.read_text().startswith(sequence), trace.read_text()
    with closing(sqlite3.connect(data["ledger"])) as conn:
        assert conn.execute("SELECT claimant, instance FROM hydra_resource_worker_gate ORDER BY claimant").fetchall() == [
            ("19", b"hot-final"), ("20", None),
        ]
        check_inventory(conn, charged)

    if charged:
        data.pop("pressure")
        reactivate(directory, scheduler, data, 3)
        lost_contraction(directory, scheduler, data)
        pending_zero(directory, scheduler, data, lean, source)
        charged_standby(directory, scheduler, data, lean, source)
        reactivate(directory, scheduler, data, 5)


def pending_zero(directory, scheduler, data, lean, source):
    # Alternate ordering of the exact lost PATCH. The gate was closed
    # before the provider received it. The new grant arrives in that gap.
    branch = directory / "pending"
    ledger = branch / "ledger.sqlite"
    state = branch / "builder-b.json"
    provider = data["kubernetes"] | {"kubectl": str(branch / "kubectl"), "kubeconfig": str(branch / "cluster")}
    config = branch / "config.json"
    config.write_text(json.dumps(data | {"ledger": str(ledger), "kubernetes": provider, "workers": [data["workers"][1]]}))
    assert not data["workers"][1]["baseline"] and "pressure" not in data

    def claim(phase):
        subprocess.run([lean, "-DwarningAsError=true", "--run", source, "standby", config, phase],
                       check=True, timeout=60)

    def epoch():
        with closing(sqlite3.connect(ledger)) as db:
            return db.execute("SELECT epoch FROM hydra_resource_worker_scaler WHERE claimant='20'").fetchone()[0]

    patch = json.loads((branch / "zero").read_text())
    assert patch["spec"] == {"replicas": 0}
    claim("queue")
    before = json.loads(state.read_text())
    assert before["spec"]["replicas"] == 1 and before["metadata"]["labels"][ACTIVATION] == "active-3"
    # The captured command must pin both fields before submission. Isolate
    # each check by keeping the other field equal, even across replacement.
    guard = patch["metadata"]
    assert set(guard["labels"]) == {"hydra.io/scale-revision"}
    assert guard["uid"] == before["metadata"]["uid"]
    assert guard["resourceVersion"] == before["metadata"]["resourceVersion"]
    replaced = json.loads(state.read_text())
    replaced["metadata"]["uid"] += "-replacement"
    assert not commit_patch(replaced, patch)
    # Substituting the current UID would contract an unrelated Deployment.
    retargeted = patch | {"metadata": guard | {"uid": replaced["metadata"]["uid"]}}
    assert commit_patch(replaced, retargeted) and replaced["spec"]["replicas"] == 0
    # On a copy the delayed comparison still succeeds, even with a grant.
    control = json.loads(state.read_text())
    assert commit_patch(control, patch) and control["spec"]["replicas"] == 0
    owner = epoch()
    single(branch, scheduler, True, "fence-lost", "GSP", None, None, standby=True)
    assert epoch() == owner + 1
    lost = json.loads(state.read_text())
    assert lost["spec"] == before["spec"] and lost["metadata"]["uid"] == before["metadata"]["uid"]
    assert not commit_patch(lost, patch)
    # Retrying at the latest version would undo the successor's request for one replica.
    retried = patch | {"metadata": guard | {"resourceVersion": lost["metadata"]["resourceVersion"]}}
    stale = json.loads(state.read_text())
    assert commit_patch(stale, retried) and stale["spec"]["replicas"] == 0
    claim("closed")
    single(branch, scheduler, True, "fence-zero", "GSPGS", "activated", b"rebound", standby=True)
    assert epoch() == owner + 2
    after = json.loads(state.read_text())
    assert before["spec"] == after["spec"]
    assert before["metadata"]["uid"] == after["metadata"]["uid"]
    assert len({d["metadata"]["resourceVersion"] for d in (before, lost, after)}) == 3
    claim("rebound")
    with closing(sqlite3.connect(ledger)) as db:
        check_inventory(db, True, standby=True, claimed=True)
        assert not commit_patch(after, patch)
        assert after == json.loads(state.read_text())
        check_inventory(db, True, standby=True, claimed=True)
    claim("replay")


def charged_standby(directory, scheduler, data, lean, source):
    # Fork only the stopped fixture. Keep the original baseline restart independent.
    branch = directory / "charged"
    branch.mkdir()
    ledger = branch / "ledger.sqlite"
    with closing(sqlite3.connect(data["ledger"])) as original, closing(sqlite3.connect(ledger)) as copy:
        original.backup(copy)
    for name in ("kubectl", "builder-b.json"):
        shutil.copy(directory / name, branch / name)
    provider = data["kubernetes"] | {"kubectl": str(branch / "kubectl"), "kubeconfig": str(branch / "cluster")}
    branch_data = data | {"ledger": str(ledger), "kubernetes": provider}
    config = branch / "config.json"

    def claim(phase):
        subprocess.run([lean, "-DwarningAsError=true", "--run", source, "standby", config, phase],
                       check=True, timeout=60)

    reactivate(branch, scheduler, branch_data, 5, claim)
    with closing(sqlite3.connect(ledger)) as db:
        check_inventory(db, True, standby=True, claimed=True)
        assert dict(db.execute("SELECT claimant, instance FROM hydra_resource_worker_gate")) == {
            "19": b"hot-final", "20": b"replacement",
        }


def reactivate(directory, scheduler, data, generation, claim=None):
    # A requested zero does not certify that the previous Pod has drained.
    workers = [data["workers"][1] | {"baseline": claim is None}]
    (directory / "config.json").write_text(json.dumps(data | {"workers": workers}))

    def owners():
        with closing(sqlite3.connect(data["ledger"])) as conn:
            return dict(conn.execute("SELECT claimant, epoch FROM hydra_resource_worker_scaler"))

    initial = owners()[""]
    assert owners() == {"": initial, "19": initial, "20": initial}
    epoch = initial

    def turn(*args, standby=claim is not None, claimed=False):
        nonlocal epoch
        single(directory, scheduler, True, *args, standby=standby, claimed=claimed)
        epoch += 1
        assert owners() == {"": epoch, "19": initial, "20": epoch}

    if claim:
        turn("ready", "G", "cold", standby=False)
        claim("queue")

    state = directory / "builder-b.json"
    deployment = json.loads(state.read_text())
    meta = deployment["metadata"]
    previous = f"active-{generation - 2}"
    assert meta["labels"][ACTIVATION] == previous and deployment["spec"]["replicas"] == 0
    assert deployment["spec"]["template"]["metadata"]["labels"][ACTIVATION] == previous
    assert meta["generation"] == generation and deployment["status"] == ready(generation - 1)
    turn("not-drained", "G")

    deployment["status"] = dict(observedGeneration=generation)
    meta["resourceVersion"] = str(int(meta["resourceVersion"]) + 1)
    state.write_text(json.dumps(deployment))
    turn("deleting", "GL")
    turn("old-pod", "GLPGS")
    if claim:
        claim("closed")
    instance = f"pod-builder-b-active-{generation}".encode()
    turn("ready", "GSPGS", "activated", instance)
    current = json.loads(state.read_text())
    labels = current["spec"]["template"]["metadata"]["labels"]
    assert labels[ACTIVATION] == current["metadata"]["labels"][ACTIVATION] == f"active-{generation}"
    assert current["spec"]["replicas"] == 1 and current["status"] == ready(generation + 1)
    turn("repeat", "GS", "running", instance)
    if claim:
        claim("active")
    if generation == 5:
        # Same optional worker, no pressure. Each invocation enrolls a new
        # scaler. The first writer can lose its answer after applying PATCH.
        config = directory / "config.json"
        config.write_text(json.dumps(data | {"workers": [workers[0] | {"baseline": False}]}))
        if claim:
            turn("restart-lost", "GSP", None, instance, claimed=True)
            lost = json.loads(state.read_text())
            assert lost["metadata"]["resourceVersion"] != current["metadata"]["resourceVersion"]
            assert lost["spec"] == current["spec"]
            turn("restart-ready", "GSPGS", "activated", b"replacement", claimed=True)
            rebound = json.loads(state.read_text())
            assert rebound["metadata"]["resourceVersion"] != lost["metadata"]["resourceVersion"]
            assert rebound["spec"] == current["spec"]
            turn("restart-stable", "GS", "running", b"replacement", claimed=True)
        else:
            turn("restart-ready", "GS", "waiting", instance)
            assert json.loads(state.read_text()) == current


def reports(stream, trace):
    pending = b""
    deadline = time.monotonic() + 30
    while True:
        while b"\n" not in pending:
            assert select.select([stream], [], [], max(0, deadline - time.monotonic()))[0], trace.read_text()
            chunk = stream.read1()
            assert chunk, trace.read_text()
            pending += chunk
        line, pending = pending.split(b"\n", 1)
        yield line


def lost_contraction(directory, scheduler, data):
    # B was admitted. Apply its zero PATCH but lose the acknowledgement.
    # A stays charged in the other lane. Neither worker launches work.
    config = directory / "config.json"
    config.write_text(json.dumps(data | {"parallelism": 2}))
    (directory / "case").write_text("lost-down")
    for name in ("builder-a", "builder-b", "trace"):
        (directory / name).write_text("")
    trace = directory / "trace"
    with subprocess.Popen([scheduler, "warm-pool", config], stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          start_new_session=True) as process:
        try:
            lines = reports(process.stdout, trace)
            running = dict(name="builder-a", claimant="19", action="running")
            for expected in ("waiting", "error", "cold"):
                line = next(lines)
                while line.startswith(b"{") and json.loads(line) == running:
                    line = next(lines)
                if expected == "error":
                    assert line == b"hydra-scheduler: warm-pool builder-b: Kubernetes command failed with exit code 3", line
                else:
                    assert json.loads(line) == dict(name="builder-b", claimant="20", action=expected), line
            # The same scaler continues serving both lanes after B's error.
            while (row := json.loads(next(lines))) != running:
                assert row == dict(name="builder-b", claimant="20", action="cold"), row
            with closing(sqlite3.connect(data["ledger"])) as conn:
                assert dict(conn.execute("SELECT claimant, instance FROM hydra_resource_worker_gate")) == {
                    "19": b"hot-final", "20": None,
                }
                check_inventory(conn, True)
            assert (directory / "builder-b").read_text().startswith("GSGSPG")
            assert "!" not in trace.read_text()
        finally:
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)


def inspect_active(directory, scheduler):
    # Inspect the running fleet on a separate provider trace while B is blocked.
    data = json.loads((directory / "config.json").read_text())
    b, c, a = data["workers"]
    reads = directory / "reads"
    reads.mkdir()
    data["kubernetes"]["kubeconfig"] = str(reads)
    data["pressure"] = [pressure_rule(directory)]
    config = directory / "inspect.json"

    def inspect(workers, expected):
        traces = [reads / worker["name"] for worker in workers]
        for trace in traces:
            trace.write_text("")
        config.write_text(json.dumps(data | {"workers": workers}))
        result = subprocess.run([scheduler, "warm-pool", config, "--inspect"],
                                capture_output=True, text=True, timeout=10)
        assert [trace.read_text() for trace in traces] == expected, result
        return result

    def row(worker, serving, matched=False):
        held = worker == a
        return dict(name=worker["name"], claimant=worker["claimant"], charged=held, epoch=3,
                    generation=int(held), admitted="pod-builder-a-active-1" if held else None,
                    provider=dict(version="10" if held else "8", ready=True, desired=True,
                                  serving=serving, matched=matched))

    with closing(sqlite3.connect(data["ledger"])) as conn:
        before = conn.execute("PRAGMA data_version").fetchone()
        unknown = inspect([b, c | dict(claimant="22"), a], ["", "", ""])
        assert unknown.returncode and not unknown.stdout and "unenrolled" in unknown.stderr, unknown
        result = inspect([b, c, a], ["GS", "GS", "GS"])
        assert result.returncode == 0 and not result.stderr, result
        standby = row(b, "pod-builder-b-initial") | dict(pressure=dict(source="19", observation=None))
        assert list(map(json.loads, result.stdout.splitlines())) == [
            standby, row(c, "pod-builder-c-initial"), row(a, "pod-builder-a-active-1", True),
        ], result

        # A failed read retains C's ledger row and does not hide A's new Pod.
        (reads / "replacement").touch()
        busy = CASES.index("busy")
        publish(directory, busy, config)
        partial = inspect([b, c | dict(uid="foreign"), a], ["GS", "G", "GS"])
        assert partial.returncode == 1 and partial.stderr.strip() == (
            "hydra-scheduler: warm-pool builder-c: provider observation unavailable"
        ), partial
        standby["pressure"]["observation"] = dict(clockUsec=(busy + 1) * 100_000_000, cpuMilli=501, candidate=True)
        assert list(map(json.loads, partial.stdout.splitlines())) == [
            standby, row(c, None) | dict(provider=None), row(a, "replacement"),
        ], partial
        assert conn.execute("PRAGMA data_version").fetchone() == before


def parallel(directory, scheduler):
    # B and C share the first lane. A has a real outstanding grant but
    # starts cold, and cannot observe its Deployment until B is blocked.
    config = directory / "config.json"
    data = json.loads(config.read_text())
    a, = data["workers"]
    b = dict(name="builder-b", claimant="20", uid="standby", baseline=False)
    c = dict(name="builder-c", claimant="21", uid="spare", baseline=False)
    command = [scheduler, "warm-pool", config]
    mode = directory / "case"
    trace = directory / "trace"
    trace.write_text("")
    mode.write_text("ordered")
    for worker in (a, b, c):
        (directory / worker["name"]).write_text("")

    def status(worker, action):
        return dict(name=worker["name"], claimant=worker["claimant"], action=action)

    def ownership(epoch, active=None):
        with closing(sqlite3.connect(data["ledger"])) as conn:
            check_inventory(conn, True)
            owners = dict(conn.execute("SELECT claimant, epoch FROM hydra_resource_worker_scaler"))
            assert owners == {"": epoch, "19": epoch if active else 1, "20": epoch, "21": epoch}, owners
            gates = dict(conn.execute("SELECT claimant, instance FROM hydra_resource_worker_gate"))
            assert gates == {"19": active, "20": None, "21": None}, gates

    # Rejection must leave the seed epoch alone. One-shot remains serial.
    data.update(workers=[b, c], intervalMs=100)
    for value, reason in [(0, b"positive warm pool parallelism"), (None, b"Natural number expected")]:
        config.write_text(json.dumps(data | {"parallelism": value}))
        result = subprocess.run(command + ["--once"], capture_output=True, timeout=30)
        assert result.returncode and reason in result.stderr, result
    assert not trace.read_text()
    config.write_text(json.dumps(data | {"parallelism": 99}))
    rows = subprocess.check_output(command + ["--once"], timeout=30).splitlines()
    assert list(map(json.loads, rows)) == [status(b, "waiting"), status(c, "waiting")]
    assert trace.read_text() == "bbcc"
    ownership(2)

    config.write_text(json.dumps(data | {"workers": [b, c, a], "parallelism": 2}))
    mode.write_text("lanes")
    trace.write_text("")
    release = directory / "release"
    with subprocess.Popen(command, stdout=subprocess.PIPE, start_new_session=True) as process:
        lines = reports(process.stdout, trace)

        def read():
            return json.loads(next(lines))

        try:
            assert read() == status(a, "activated")
            for _ in range(2):
                assert read() == status(a, "running")
            calls = trace.read_text()
            assert calls.count("a") >= 9 and calls.replace("a", "") == "b", calls
            ownership(3, b"pod-builder-a-active-1")
            inspect_active(directory, scheduler)
            release.touch()
            for action in ("waiting", "scaledDown"):
                for worker in (b, c):
                    row = read()
                    while row == status(a, "running"):
                        row = read()
                    assert row == status(worker, action), row
            ownership(3, b"pod-builder-a-active-1")
            assert trace.read_text().replace("a", "").startswith("bbccbbbccc")
            assert "!" not in trace.read_text()
        finally:
            release.touch()
            if process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)


ACTIVATION = "hydra.io/activation"


def owner(kind, name, uid):
    return dict(apiVersion="apps/v1", kind=kind, name=name, uid=uid, controller=True)


def list_pods(directory, resource, flags, mode, trace, previous):
    workers = json.loads((directory / "config.json").read_text())["workers"]
    if mode in ("ordered", "lanes", "lost-down", "inspect"):
        target, = [w for w in workers if w["name"] == trace.name]
    else:
        target = workers[0] if previous.endswith("A") else workers[-1]
    name, claimant = target["name"], target["claimant"]
    selector = f"hydra.io/worker={name},hydra.io/claimant={claimant},hydra.io/autoscale=true"
    assert flags == ["-l", selector, "--chunk-size=0", "-o", "json"], flags
    deployment = json.loads((directory / f"{name}.json").read_text())
    labels = deployment["spec"]["template"]["metadata"]["labels"]
    growing = deployment["spec"]["replicas"] == 0
    assert previous.endswith(("G", "A"))
    assert resource == ("pods" if growing else "pods,replicasets")
    trace.write_text(previous + ("L" if growing else "S"))
    # Reject bad evidence after a healthy observation and a successful write.
    after = previous.endswith("PG")
    fault = mode if growing or after else None
    if fault == "list-failed":
        sys.exit(3)
    if fault == "old-pod" and not growing:
        generation = deployment["metadata"]["generation"]
        assert labels[ACTIVATION] == f"active-{generation - 1}"
        labels[ACTIVATION] = f"active-{generation - 3}"
    identity = f"{name}-{labels.get(ACTIVATION, 'initial')}"
    uid = f"pod-{identity}"
    if mode in ("fence-zero", "fence-lost"):
        assert name == "builder-b" and labels[ACTIVATION] == "active-3"
        # Replacement under the existing template, independently of scaling.
        uid = "rebound" if after else "interim"
    if mode.startswith("restart-"):
        assert name == "builder-b" and not growing
        uid = "replacement" if after or mode == "restart-stable" else "interim"
    if mode == "defer":
        uid = "prior-ready"
    if mode == "inspect" and name == "builder-a" and (trace.parent / "replacement").exists():
        uid = "replacement"
    if name == "builder-a" and mode.startswith("replace-"):
        # The Pod can turn over twice even though the template never changes.
        uid = "hot-final" if after else "hot-interim"
        with closing(sqlite3.connect(directory / "ledger.sqlite")) as db:
            assert db.execute("SELECT instance FROM hydra_resource_worker_gate WHERE claimant='19'").fetchone() == (
                f"pod-{identity}".encode(),
            )
    if name == "builder-a" and mode in ("stable", "pressure", "lost-down"):
        uid = "hot-final"

    rs = dict(namespace="hydra", name=f"rs-{identity}", uid=f"rs-uid-{identity}", labels=labels,
              ownerReferences=[owner("Deployment", name, target["uid"])])
    meta = dict(namespace="hydra", name=identity, uid=uid, labels=labels.copy(),
                ownerReferences=[owner("ReplicaSet", rs["name"], rs["uid"])])
    pod = dict(apiVersion="v1", kind="Pod", metadata=meta,
               status=dict(phase="Running", conditions=[dict(type="Ready", status="True")]))
    if fault in ("Failed", "Succeeded", "Pending", "Unknown"):
        pod["status"]["phase"] = fault
    if fault == "missing-phase":
        del pod["status"]["phase"]
    if fault == "unmarked-pod":
        del meta["labels"][ACTIVATION]
    if fault == "wrong-pod":
        meta["labels"]["hydra.io/claimant"] = "99"
    if fault == "deleting":
        meta["deletionTimestamp"] = "2025-05-01T00:00:00Z"
    if fault == "unready":
        pod["status"]["conditions"][0]["status"] = "False"
    if fault == "bad-uid":
        meta["uid"] = "not valid"
    if fault == "wrong-rs":
        meta["ownerReferences"][0]["uid"] = "unrelated"
    if fault == "wrong-parent":
        rs["ownerReferences"][0]["uid"] = "replaced"

    if growing:
        items = [pod] if fault == "deleting" else []
    else:
        items = [dict(apiVersion="apps/v1", kind="ReplicaSet", metadata=rs)]
        if fault not in ("missing-pod", "replace-missing"):
            items.append(pod)
        if fault == "extra-pod":
            items.append(pod | {"metadata": meta | {"name": "old", "uid": "pod-2"}})
        if labels.get(ACTIVATION) == "active-3":
            prior = rs | dict(name="prior", uid="rs-prior", labels=labels | {ACTIVATION: "active-1"})
            items.insert(0, dict(apiVersion="apps/v1", kind="ReplicaSet", metadata=prior))
    page = {"continue": "more"} if fault == "partial-list" else {}
    kind = "ServiceList" if fault == "wrong-list" else "List"
    print(json.dumps(dict(apiVersion="v1", kind=kind, metadata=page, items=items)))


def ready(generation):
    return dict(observedGeneration=generation, replicas=1, updatedReplicas=1, readyReplicas=1, availableReplicas=1)


def kubectl(args):
    directory = Path(__file__).parent
    reads = directory / "reads"
    inspecting = args[1] == str(reads)
    cluster = reads if inspecting else directory / "cluster"
    assert args[:5] == ["--kubeconfig", str(cluster), "--namespace", "hydra", "--request-timeout=10s"]
    action, target, *flags = args[5:]
    mode = "inspect" if inspecting else (directory / "case").read_text()
    trace = directory / "trace"
    if mode in ("ordered", "lanes", "lost-down", "inspect"):
        name = target.split("/")[1] if target.startswith("deployment/") else flags[1].split(",")[0].split("=")[1]
        if inspecting:
            assert action == "get"
            return respond(directory, action, target, flags, mode, reads / name)
        # Mutual exclusion within each lane, including the stalled request.
        lock = directory / ("lane-a" if name == "builder-a" else "lane-bc")
        lock.mkdir()
        try:
            with trace.open("a") as output:
                output.write(name[-1])
            if mode == "lanes":
                blocked = directory / "blocked"
                if name == "builder-b" and not blocked.exists():
                    blocked.touch()
                    wait_for = directory / "release"
                else:
                    wait_for = blocked
                deadline = time.monotonic() + 45
                while not wait_for.exists():
                    assert time.monotonic() < deadline
                    time.sleep(0.01)
            worker_trace = directory / name
            respond(directory, action, target, flags, mode, worker_trace)
            if name == "builder-a" and mode != "lost-down":
                calls = worker_trace.read_text()
                assert ("GLP" + "GS" * len(calls)).startswith(calls), calls
            return
        finally:
            lock.rmdir()
    return respond(directory, action, target, flags, mode, trace)


def commit_patch(deployment, body):
    # Model the provider's comparison at the effect, independently of
    # SQLite ownership, command submission and response delivery.
    meta, spec = deployment["metadata"], deployment["spec"]
    if any(meta[k] != body["metadata"][k] for k in ("uid", "resourceVersion")):
        return False
    meta["resourceVersion"] = str(int(meta["resourceVersion"]) + 1)
    meta["labels"].update(body["metadata"]["labels"])
    if "template" in body["spec"]:
        spec["template"]["metadata"]["labels"].update(body["spec"]["template"]["metadata"]["labels"])
    if spec["replicas"] != body["spec"]["replicas"]:
        spec["replicas"] = body["spec"]["replicas"]
        meta["generation"] += 1
    return True


def respond(directory, action, target, flags, mode, trace):
    previous = trace.read_text()
    if action == "get" and target in ("pods", "pods,replicasets"):
        return list_pods(directory, target, flags, mode, trace, previous)
    assert target in ("deployment/builder-a", "deployment/builder-b", "deployment/builder-c")
    assert flags[-2:] == ["-o", "json"]
    state = directory / (target.split("/")[1] + ".json")
    deployment = json.loads(state.read_text())
    meta, spec, status = (deployment[key] for key in ["metadata", "spec", "status"])
    revision = "hydra.io/scale-revision"
    primary = mode == "pressure" and target == "deployment/builder-a"
    if action == "patch":
        assert not primary
        contract = (mode == "pressure" and "P" in previous) or (
            mode in ("lanes", "lost-down") and target != "deployment/builder-a"
        )
        replicas = 0 if contract else 1
        if target == "deployment/builder-b":
            with closing(sqlite3.connect(directory / "ledger.sqlite")) as db:
                admitted = b"pod-builder-b-active-5" if mode.startswith("restart-") else None
                assert db.execute("SELECT instance FROM hydra_resource_worker_gate WHERE claimant='20'").fetchone() == (
                    admitted,
                )
                if mode.startswith("restart-"):
                    check_inventory(db, True, standby=True, claimed=True)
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
        elif ACTIVATION in meta["labels"]:
            assert nonce.startswith("active-") and nonce != meta["labels"][ACTIVATION]
        assert body == expected, body
        version = meta["resourceVersion"]
        if mode == "lost-down" and contract:
            branch = directory / "pending"
            branch.mkdir()
            shutil.copy(state, branch / state.name)
            shutil.copy(directory / "kubectl", branch / "kubectl")
            (branch / "zero").write_text(flags[2])
            with closing(sqlite3.connect(directory / "ledger.sqlite")) as original, \
                    closing(sqlite3.connect(branch / "ledger.sqlite")) as copy:
                original.backup(copy)
        assert commit_patch(deployment, body)
        state.write_text(json.dumps(deployment))
        trace.write_text(previous + "P")
        if mode in ("lost", "restart-lost", "fence-lost") or (mode == "lost-down" and contract):
            sys.exit(3)
        if mode == "unchanged":
            meta["resourceVersion"] = version
    else:
        assert action == "get" and len(flags) == 2
        if primary:
            index = previous.count("A")
            with closing(sqlite3.connect(directory / "ledger.sqlite")) as db:
                gates = dict(db.execute("SELECT claimant, instance FROM hydra_resource_worker_gate"))
                held = db.execute("SELECT claimant, slot_held FROM hydra_resource_reserved_grants").fetchall()
                assert held in ([], [("19", 1)])
                warm = bool(held) and CASES.index("busy") < index <= CASES.index("busy") + 2
                assert gates == {"19": b"hot-final", "20": b"pod-builder-b-active-1" if warm else None}
            publish(directory, index)
        if mode == "lost-down" and target == "deployment/builder-b" and not previous:
            # Enrollment must retain B's admission until the idle close.
            with closing(sqlite3.connect(directory / "ledger.sqlite")) as db:
                assert db.execute("SELECT instance FROM hydra_resource_worker_gate WHERE claimant='20'").fetchone() == (
                    b"pod-builder-b-active-3",
                )
        with trace.open("a") as output:
            output.write("A" if primary else "G")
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
        if mode == "pending":
            status["readyReplicas"] = status["availableReplicas"] = 0
        if not primary and previous.endswith("P") and spec["replicas"] == 1 and mode != "delayed":
            # PATCH acknowledged the spec. Status catches up in a separate
            # resource version, which must preserve the activation identity.
            status = deployment["status"] = ready(meta["generation"])
            meta["resourceVersion"] = str(int(meta["resourceVersion"]) + 1)
            state.write_text(json.dumps(deployment))
            if mode == "wrong-activation":
                del spec["template"]["metadata"]["labels"][ACTIVATION]
            if mode == "stale":
                status["observedGeneration"] -= 1
            if mode in ("rolling", "replace-rolling"):
                status["updatedReplicas"] = 0
            if mode == "wrong-revision":
                del meta["labels"][revision]
    print(json.dumps(deployment))


def single(directory, scheduler, charged, mode, calls, expected=None, instance=None, *, standby=False, claimed=False):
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
    gates = {who: instance}
    if who != "19":
        gates["19"] = b"hot-final"
    with closing(sqlite3.connect(data["ledger"])) as conn:
        assert dict(conn.execute("SELECT claimant, instance FROM hydra_resource_worker_gate")) == gates, mode
        check_inventory(conn, charged, standby, claimed)


def delayed_reopen(directory, scheduler, successor):
    # Withhold the real SQLite batch after the final Ready observation.
    config = directory / "config.json"
    data = json.loads(config.read_text())
    proxy = directory / "defer-sqlite"
    held = directory / "reopen.json"
    proxy.write_text(f"""#!{sys.executable}
import json, os, sys
args = [{data["sqlite"]!r}, *sys.argv[1:]]
if "UPDATE hydra_resource_worker_gate SET instance = X'" in args[-1]:
    with open({str(held)!r}, "x") as output:
        json.dump(args, output)
    sys.exit(3)
os.execv(args[0], args)
""")
    proxy.chmod(0o700)
    config.write_text(json.dumps(data | {"sqlite": str(proxy)}))
    single(directory, scheduler, True, "defer", "GSPGS")
    config.write_text(json.dumps(data))
    command = json.loads(held.read_text())
    ledger = data["ledger"]

    def epoch(conn):
        owners = dict(conn.execute("SELECT claimant, epoch FROM hydra_resource_worker_scaler"))
        assert owners == {"": owners["19"], "19": owners["19"]}
        return owners["19"]

    def instance(conn):
        return conn.execute("SELECT instance FROM hydra_resource_worker_gate WHERE claimant='19'").fetchone()[0]

    # Only the database path differs in this positive control.
    control = directory / "control.sqlite"
    with closing(sqlite3.connect(ledger)) as db, closing(sqlite3.connect(control)) as copy:
        old = epoch(db)
        db.backup(copy)
        probe = command.copy()
        probe[probe.index(ledger)] = str(control)
        assert subprocess.check_output(probe, timeout=10).strip() == b"1"
        assert instance(copy) == b"prior-ready" and instance(db) is None

    single(directory, scheduler, True, "ready", "GSPGS", "activated", successor)
    with closing(sqlite3.connect(ledger)) as db:
        assert epoch(db) == old + 1
        version = db.execute("PRAGMA data_version").fetchone()
        assert subprocess.check_output(command, timeout=10).strip() == b"0"
        assert db.execute("PRAGMA data_version").fetchone() == version
        assert epoch(db) == old + 1 and instance(db) == successor
        check_inventory(db, True)


def fixture(directory, lean, source, sqlite, scheduler, charged, lanes=False):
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
    deployments = [("builder-a", "19", "original"), ("builder-b", "20", "standby")]
    if lanes:
        deployments.append(("builder-c", "21", "spare"))
    for name, claimant, uid in deployments:
        labels = {"hydra.io/worker": name, "hydra.io/claimant": claimant, "hydra.io/autoscale": "true"}
        warm = name != "builder-a" if lanes else name == "builder-a" and not charged
        (directory / f"{name}.json").write_text(json.dumps(dict(
            apiVersion="apps/v1", kind="Deployment",
            metadata=dict(name=name, namespace="hydra", uid=uid, labels=labels,
                          annotations={"hydra.io/history": pin["history"], "hydra.io/scope": pin["scope"]},
                          resourceVersion="8", generation=1),
            spec=dict(template=dict(metadata=dict(labels=labels)), replicas=int(warm), strategy=dict(type="Recreate")),
            status=ready(1) if warm else dict(observedGeneration=1),
        )))

    if lanes:
        return parallel(directory, scheduler)

    (directory / "case").write_text("ready")
    trace = directory / "trace"
    trace.write_text("")
    subprocess.run([lean, "-DwarningAsError=true", "--run", source, "directory", config,
                    "cold" if charged else "warm"], check=True, timeout=60)
    assert trace.read_text() == ("G" if charged else "GS" * 4), trace.read_text()

    def turn(mode, calls, expected=None, instance=None):
        single(directory, scheduler, charged, mode, calls, expected, instance)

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
        turn("stale", "GSPG", "warming")
        turn("rolling", "GSPG", "warming")
        turn("wrong-activation", "GSPG")
        for mode in ("missing-pod", "unmarked-pod", "wrong-pod", "unready", "extra-pod", "deleting",
                     "partial-list", "bad-uid", "wrong-rs", "wrong-parent",
                     "Failed", "Succeeded", "Pending", "Unknown", "missing-phase"):
            turn(mode, "GSPGS")
    initial = b"pod-builder-a-active-1" if charged else b"pod-builder-a-initial"
    if charged:
        delayed_reopen(directory, scheduler, initial)
    else:
        turn("ready", "GSPGS", "activated", initial)
    turn("repeat", "GS", "running", initial)
    # Loss of readiness alone does not revoke the existing permission.
    # The new lifetime is taken only from the observation after the write.
    turn("pending", "G", "warming", initial)
    turn("replace-missing", "GSPGS", None, initial)
    turn("replace-rolling", "GSPG", "warming", initial)
    turn("replace-twice", "GSPGS", "activated", b"hot-final")
    turn("stable", "GS", "running", b"hot-final")
    pressure(directory, scheduler, charged, lean, source)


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
        with TemporaryDirectory() as tmp:
            fixture(Path(tmp).resolve(), *sys.argv[1:], charged=True, lanes=True)
