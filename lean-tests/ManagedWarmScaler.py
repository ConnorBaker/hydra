"""Exercise the installed scaler on the two fleets left by ManagedWarmRefresh."""

import json
from pathlib import Path
import subprocess
import sys


def kubectl(state):
    path = state / "deployment.json"
    deployment = json.loads(path.read_text())
    operation, target = sys.argv[6:8]
    if operation == "get" and target == "pods":
        print(json.dumps(dict(apiVersion="v1", kind="PodList", items=[])))
        return
    assert target == "deployment/builder"
    if operation == "patch":
        patch = json.loads(sys.argv[10])
        actual, update = deployment["metadata"], patch["metadata"]
        for key in ("uid", "resourceVersion"):
            assert update[key] == actual[key]
        if "spec" in patch:
            spec = deployment["spec"]
            assert "hydra.io/scaler-owner" in actual["labels"]
            assert spec["replicas"] == 0 and patch["spec"]["replicas"] == 1
            spec["replicas"] = 1
            spec["template"]["metadata"]["labels"].update(patch["spec"]["template"]["metadata"]["labels"])
            actual["generation"] += 1
        else:
            assert set(update["labels"]) == {"hydra.io/scaler-owner"}
        actual["resourceVersion"] += "x"
        actual["labels"].update(update["labels"])
        path.write_text(json.dumps(deployment))
        if (state / "lose").exists():
            (state / "lose").unlink()
            sys.exit(3)
    else:
        assert operation == "get"
    print(json.dumps(deployment))


def exercise(scaler, profile):
    state = profile.parent
    client = state / "kubectl"
    client.write_text(f"#!{sys.executable}\n" + Path(__file__).read_text())
    client.chmod(0o700)
    config = state / "scaler.json"

    def configure(role):
        binding = json.loads(Path(f"{profile}.{role}").read_text())
        for key in ("claimants", "profile", "realizationBatch", "route"):
            del binding[key]
        binding.update(
            intervalMs=25, graceMs=500,
            kubernetes=dict(kubectl=str(client), kubeconfig=str(profile), namespace="fixture"),
            workers=[dict(name="builder", uid="pinned", claimant="19", baseline=False)],
        )
        config.write_text(json.dumps(binding))
        return binding

    def run(mode, failure=None):
        result = subprocess.run([scaler, config, mode], capture_output=True, text=True, timeout=30)
        if failure:
            assert result.returncode and failure in result.stderr and not result.stdout, result
            return
        assert result.returncode == 0, result
        return json.loads(result.stdout)

    configure("protected")
    run("--once", "managed scaler requires a plain fleet")
    binding = configure("plain")
    labels = {"hydra.io/worker": "builder", "hydra.io/claimant": "19", "hydra.io/autoscale": "true"}
    metadata = dict(
        name="builder", namespace="fixture", labels=labels, uid="pinned", resourceVersion="v",
        generation=1, annotations={"hydra.io/history": binding["wireHistory"], "hydra.io/scope": binding["scope"]},
    )
    spec = dict(strategy=dict(type="Recreate"), replicas=0, template=dict(metadata=dict(labels=labels)))
    path = state / "deployment.json"
    path.write_text(json.dumps(dict(apiVersion="apps/v1", kind="Deployment", metadata=metadata, spec=spec,
                                    status=dict(observedGeneration=1))))
    before = run("--inspect")
    assert before["charged"] and before["admitted"] == "replacement", before
    assert json.loads(path.read_text())["metadata"] == metadata
    (state / "lose").touch()
    run("--once", "Kubernetes command failed with exit code 3")
    interrupted = run("--inspect")
    assert interrupted["epoch"] == before["epoch"] + 1
    assert json.loads(path.read_text())["metadata"]["labels"]["hydra.io/scaler-owner"] == str(interrupted["epoch"])
    assert not interrupted["provider"]["desired"]
    assert run("--once")["action"] == "warming"
    after = run("--inspect")
    assert after["provider"]["desired"] and not after["provider"]["ready"]
    assert after["epoch"] == interrupted["epoch"] + 1
    assert json.loads(path.read_text())["metadata"]["labels"]["hydra.io/scaler-owner"] == str(after["epoch"])
    for key in ("charged", "generation", "admitted"):
        assert before[key] == interrupted[key] == after[key]


if sys.argv[1] == "--kubeconfig":
    kubectl(Path(sys.argv[2]).parent)
else:
    exercise(sys.argv[1], Path(sys.argv[2]))
