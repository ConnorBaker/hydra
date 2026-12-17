"""Two independent scaler processes, a shared PostgreSQL fleet and a simulated Kubernetes API."""

import fcntl
import json
import os
from pathlib import Path
import subprocess
import sys
import time


owner = "hydra.io/scaler-owner"


def api(root):
    operation, target = sys.argv[6:8]
    if target == "pods,replicasets":
        def metadata(name, uid, kind, parent, controller):
            ref = dict(apiVersion="apps/v1", kind=kind, name=parent, uid=controller, controller=True)
            return dict(namespace="warm", labels=labels("active", "19"), name=name, uid=uid, ownerReferences=[ref])

        rs = dict(apiVersion="apps/v1", kind="ReplicaSet", metadata=metadata("rs", "set", "Deployment", "active", "a"))
        pod = dict(apiVersion="v1", kind="Pod", metadata=metadata("worker", "actor", "ReplicaSet", "rs", "set"),
                   status=dict(phase="Running", conditions=[dict(type="Ready", status="True")]))
        return dict(apiVersion="v1", kind="List", items=[rs, pod])
    name = target.removeprefix("deployment/")
    path = root / (name + ".json")
    with (root / "lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        deployment = json.loads(path.read_text())
        if operation == "patch":
            patch = json.loads(sys.argv[10])
            current, requested = deployment["metadata"], patch["metadata"]
            for key in ("uid", "resourceVersion"):
                assert current[key] == requested[key]
            if "spec" in patch:
                # Only the original admission may need to refresh the live Pod.
                assert name == "active" and patch["spec"] == {"replicas": 1}
                assert current["labels"][owner] == "4"
                assert json.loads((root / "idle.json").read_text())["metadata"]["labels"][owner] == "4"
            current["labels"].update(requested["labels"])
            current["resourceVersion"] += "x"
            temporary = root / "update"
            temporary.write_text(json.dumps(deployment))
            temporary.replace(path)
        else:
            assert operation == "get"
        return deployment


def labels(name, claimant):
    return {"hydra.io/worker": name, "hydra.io/claimant": claimant, "hydra.io/autoscale": "true"}


def exercise(profile, psql, command):
    root = profile.parent / "scaler-election"
    root.mkdir()
    program = [*command, psql, profile]
    pin = subprocess.check_output([*program, "install"], text=True, timeout=60).strip()
    client = root / "kubectl"
    client.write_text(f"#!{sys.executable}\n" + Path(__file__).read_text())
    client.chmod(0o700)
    workers = []
    for name, uid, who, replicas in (("active", "a", "19", 1), ("idle", "b", "20", 0)):
        workers.append(dict(name=name, uid=uid, claimant=who, baseline=False))
        meta = dict(namespace="warm", name=name, uid=uid, labels=labels(name, who), resourceVersion="v",
                    generation=1, annotations={"hydra.io/history": "c" * 64, "hydra.io/scope": "a" * 64})
        spec = dict(strategy=dict(type="Recreate"), replicas=replicas, template=dict(metadata=dict(labels=labels(name, who))))
        status = dict(observedGeneration=1, replicas=replicas, updatedReplicas=replicas,
                      readyReplicas=replicas, availableReplicas=replicas)
        (root / (name + ".json")).write_text(json.dumps(
            dict(apiVersion="apps/v1", kind="Deployment", metadata=meta, spec=spec, status=status)))
    config = root / "settings.json"
    config.write_text(json.dumps(dict(history=pin, workers=workers, parallelism=2, graceMs=1000, intervalMs=100,
                                      kubernetes=dict(namespace="warm", kubectl=str(client), kubeconfig=str(config)))))

    def start(name):
        state = root / name
        state.mkdir()
        env = os.environ | dict(HOME=str(state), TMPDIR=str(state), STATE_DIRECTORY=str(state))
        with (root / (name + ".log")).open("w") as log:
            return subprocess.Popen([*program, config], cwd=state, env=env, stdout=log, stderr=log)

    def wait(process, name, marker):
        deadline = time.monotonic() + 60
        log = root / (name + ".log")
        while process.poll() is None and time.monotonic() < deadline:
            if marker in log.read_text():
                return
            time.sleep(.1)
        raise AssertionError((name, marker, log.read_text()[-1500:]))

    def snapshot(epoch):
        for name in ("active", "idle"):
            deployment = json.loads((root / (name + ".json")).read_text())
            assert deployment["metadata"]["labels"][owner] == str(epoch), deployment
        query = """
            SELECT json_build_array(f.epoch, w.xmin::text, convert_from(w.instance,'UTF8'),
              g.request_id, g.generation, g.operation, g.claimant, g.assignment, s.charges, s.held,
              l.state, encode(g.descriptor,'hex'))
            FROM hydra_resource_reserved.warm_fleet f
            CROSS JOIN hydra_resource_reserved.warm_workers w
            CROSS JOIN hydra_resource_reserved.recoverable_grants g
            JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation)
            LEFT JOIN hydra_resource_reserved.launches l USING (request_id, generation, assignment)
            WHERE w.claimant=19"""
        data = subprocess.check_output([psql, "-XAtqw", "-d", "service=election", "-c", query],
                                       env={"PGSERVICEFILE": str(profile)}, timeout=10)
        row = json.loads(data)
        assert row[0] == epoch and row[2:-1] == ["actor", 17, 1, 3, 19, 0, [1], True, None], row
        return row[1:]

    processes = []
    try:
        first = start("first")
        processes.append(first)
        wait(first, "first", '"action":"running"')
        retained = snapshot(4)
        survivor = start("survivor")
        processes.append(survivor)
        wait(survivor, "survivor", "standby")
        assert snapshot(4) == retained
        first.kill()
        first.wait(timeout=5)
        (root / "first").rmdir()
        wait(survivor, "survivor", '"action":"running"')
        assert snapshot(5) == retained
        replacement = start("replacement")
        processes.append(replacement)
        wait(replacement, "replacement", "standby")
        assert snapshot(5) == retained
        survivor.kill()
        survivor.wait(timeout=5)
        (root / "survivor").rmdir()
        wait(replacement, "replacement", '"action":"running"')
        assert snapshot(6) == retained
    finally:
        for process in processes:
            if process.poll() is None:
                process.kill()
                process.wait(timeout=5)


if sys.argv[1] == "--kubeconfig":
    print(json.dumps(api(Path(sys.argv[2]).parent)))
else:
    exercise(Path(sys.argv[1]), sys.argv[2], sys.argv[3:])
