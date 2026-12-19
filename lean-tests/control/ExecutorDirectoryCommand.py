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

    # A read-only kubectl double has no replica writer or scaler lease.
    kubectl = directory / "kubectl"
    kubectl.write_text(f"#!{sys.executable}\n" + """
import sys
from pathlib import Path
root = Path(__file__).parent
config, ns, namespace, timeout, get, resource, *flags = sys.argv[2:]
assert sys.argv[1] == '--kubeconfig' and ns == '--namespace' and timeout == '--request-timeout=10s'
assert get == 'get' and flags[-2:] == ['-o', 'json']
print((root / {'deployment/builder': 'deployment', 'pods,replicasets': 'list'}[resource]).read_text())
""")
    kubectl.chmod(0o700)
    pool = directory / "pool.json"
    cluster = {"namespace": "ci", "kubectl": str(kubectl), "kubeconfig": str(directory / "cluster")}
    worker = {"name": "builder", "uid": "deployment-1", "claimant": "7", "baseline": False}
    settings = pins | {"ledger": current["ledger"], "intervalMs": 500, "graceMs": 500,
                       "workers": [worker], "kubernetes": cluster}
    pool.write_text(json.dumps(settings))
    labels = {"hydra.io/worker": "builder", "hydra.io/claimant": "7", "hydra.io/autoscale": "true"}
    metadata = {"namespace": "ci", "labels": labels}
    annotations = {"hydra.io/" + k: v for k, v in pins.items()}
    deploy = dict(apiVersion="apps/v1", kind="Deployment",
                  metadata=dict(metadata, annotations=annotations, name="builder", uid="deployment-1",
                                generation=1, resourceVersion="1"),
                  spec=dict(replicas=0, strategy=dict(type="Recreate"), template=dict(metadata=metadata)))
    (directory / "deployment").write_text(json.dumps(deploy))
    refresh = ("refresh-kubernetes", pool, "7")
    assert json.loads(call(*refresh)) == {"status": "unavailable"}
    observe(build, 4, route | {"instance": "node-B"})

    def owner(kind, name, uid):
        return [dict(apiVersion="apps/v1", kind=kind, name=name, uid=uid, controller=True)]

    deploy["spec"]["replicas"] = 1
    deploy["status"] = dict(observedGeneration=1, replicas=1, updatedReplicas=1, readyReplicas=1, availableReplicas=1)
    (directory / "deployment").write_text(json.dumps(deploy))
    rs = dict(apiVersion="apps/v1", kind="ReplicaSet", metadata=dict(
        metadata, name="rs", uid="s1", ownerReferences=owner("Deployment", "builder", "deployment-1")))
    pod = dict(apiVersion="v1", kind="Pod", metadata=dict(
        metadata, name="builder-1", uid="pod-1", ownerReferences=owner("ReplicaSet", "rs", "s1")),
        status=dict(phase="Running", conditions=[dict(type="Ready", status="True")]))
    (directory / "list").write_text(json.dumps(dict(apiVersion="v1", kind="List", items=[rs, pod])))
    for changed in ({"history": other_pins["history"]}, {"scope": other_pins["scope"]},
                    {"ledger": other["ledger"]}, {"kubernetes": cluster | {"namespace": "other"}},
                    {"workers": [worker | {"uid": "replaced"}]}, {"workers": [worker | {"claimant": "8"}]}):
        pool.write_text(json.dumps(settings | changed))
        call(*refresh, refuse=True)
    pool.write_text(json.dumps(settings))
    for workers in ([], [config["realizationWorkers"][0] | {"port": 50072}]):
        queue.write_text(json.dumps(current | {"realizationWorkers": workers}))
        call(*refresh, refuse=True)
    queue.write_text(json.dumps(current))
    observe(build, 4, route | {"instance": "node-B"})
    for _ in range(2):
        assert json.loads(call(*refresh)) == {"status": "ready", "host": "127.0.0.1", "port": 50071, "instance": "pod-1"}
        active = observe(build, 5, route | {"instance": "pod-1"})
    call("drain", active)
    kubectl.unlink()
    assert json.loads(call(*refresh)) == {"status": "disabled"}
    drained = observe(build, 6, route | {"instance": "pod-1", "draining": True})
    call("withdraw", drained)
    assert json.loads(call(*refresh)) == {"status": "disabled"}
    observe(build, 7, None)
    observe(evaluate, 1, route | {"port": 50061})
    print("Checked a cold worker, replacement, repeat observation and disabled discovery")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exercise(Path(tmp).resolve(), *sys.argv[1:])
