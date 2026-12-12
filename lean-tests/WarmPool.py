"""Run the scheduler on one held SQLite assignment. Only kubectl is simulated."""

from contextlib import closing
import json
from pathlib import Path
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory


def kubectl(args):
    directory = Path(__file__).parent
    assert args[:5] == ["--kubeconfig", str(directory / "cluster"), "--namespace", "hydra", "--request-timeout=10s"]
    action, target, *flags = args[5:]
    assert target == "deployment/builder-a" and flags[-2:] == ["-o", "json"]
    state = directory / "deployment.json"
    deployment = json.loads(state.read_text())
    meta, spec, status = (deployment[key] for key in ["metadata", "spec", "status"])
    revision = "hydra.io/scale-revision"
    mode = (directory / "case").read_text()
    trace = directory / "trace"
    previous = trace.read_text()
    if action == "patch":
        assert flags[:2] == ["--type=merge", "-p"]
        body = json.loads(flags[2])
        nonce = body["metadata"]["labels"][revision]
        assert nonce and nonce != meta["labels"].get(revision)
        assert body == {
            "metadata": {"uid": "original", "resourceVersion": meta["resourceVersion"], "labels": {revision: nonce}},
            "spec": {"replicas": 1},
        }
        version = meta["resourceVersion"]
        meta["resourceVersion"] = str(int(version) + 1)
        meta["labels"][revision] = nonce
        if spec["replicas"] == 0:
            spec["replicas"] = 1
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
        trace.write_text(previous + "G")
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


def fixture(directory, lean, source, sqlite, scheduler):
    db = directory / "ledger.sqlite"
    pin = json.loads(subprocess.check_output(
        [lean, "-DwarningAsError=true", "--run", source, sqlite, db, "seed"], timeout=60,
    ))
    program = directory / "kubectl"
    program.write_text(f"#!{sys.executable}\n" + Path(__file__).read_text())
    program.chmod(0o700)
    config = directory / "config.json"
    config.write_text(json.dumps(dict(
        **pin, ledger=str(db), sqlite=sqlite, graceMs=10, intervalMs=1000,
        workers=[dict(name="builder-a", claimant="19", uid="original", baseline=False)],
        kubernetes=dict(kubectl=str(program), kubeconfig=str(directory / "cluster"), namespace="hydra"),
    )))
    labels = {"hydra.io/worker": "builder-a", "hydra.io/claimant": "19", "hydra.io/autoscale": "true"}
    (directory / "deployment.json").write_text(json.dumps(dict(
        apiVersion="apps/v1", kind="Deployment",
        metadata=dict(name="builder-a", namespace="hydra", uid="original", labels=labels,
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
            ], mode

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


if __name__ == "__main__":
    if sys.argv[1] == "--kubeconfig":
        kubectl(sys.argv[1:])
    else:
        with TemporaryDirectory() as tmp:
            fixture(Path(tmp).resolve(), *sys.argv[1:])
