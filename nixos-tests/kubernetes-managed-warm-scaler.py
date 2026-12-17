"""Separate a PostgreSQL epoch change from two Deployment owner commits."""

import base64
import json
import shlex

timeout = timedelta(seconds=120)
kubectl = "k3s kubectl -n hydra "
owner = "hydra.io/scaler-owner"
revision = "hydra.io/scale-revision"
names = ["builder-a", "builder-b"]
config = "/run/scaler.json"
scaler = shlex.join([tools["scaler"], config])


def deployment(name):
    return json.loads(kube1.succeed(kubectl + "get deployment/" + name + " -o json"))


def configure(baseline):
    workers[0]["baseline"] = baseline
    settings = binding | dict(workers=workers, graceMs=500, intervalMs=100, kubernetes=dict(
        k3s=tools["delayed"], namespace="hydra", kubeconfig="/etc/rancher/k3s/k3s.yaml"))
    kube1.succeed(f"printf %s {quote(json.dumps(settings))} > {config}")


def inspect(epoch, charged, admitted):
    a, b = map(json.loads, kube1.succeed(scaler + " --inspect").splitlines())
    assert [a["name"], b["name"]] == names and a["epoch"] == b["epoch"] == epoch, (a, b)
    assert a["charged"] == charged and a["generation"] == int(charged) and a["admitted"] == admitted, a
    assert a["provider"]["serving"] == pod and a["provider"]["matched"] == (admitted == pod), a
    assert b["admitted"] is None and not b["charged"] and not b["provider"]["desired"], b


def paused(name, before):
    path = f"/run/{name}.patch"
    kube1.wait_until_succeeds("test -s " + path, timeout=timeout)
    patch = json.loads(kube1.succeed("cat " + path))
    meta = before["metadata"]
    assert patch == {"metadata": {"uid": meta["uid"], "resourceVersion": meta["resourceVersion"],
                                  "labels": {owner: "3"}}}, patch
    assert deployment(name) == before and meta["labels"][owner] == "2"
    kube1.succeed("test ! -s /run/successor.out")


def create_workers(binding, names):
    workers = []
    for name, claimant, replicas in zip(names, ["19", "20"], [1, 0], strict=True):
        labels = {"hydra.io/worker": name, "hydra.io/claimant": claimant, "hydra.io/autoscale": "true"}
        pins = {"hydra.io/history": binding["wireHistory"], "hydra.io/scope": binding["scope"]}
        container = dict(name="idle", image=image, imagePullPolicy="Never")
        manifest = dict(apiVersion="apps/v1", kind="Deployment",
                        metadata=dict(name=name, labels=labels, annotations=pins),
                        spec=dict(strategy=dict(type="Recreate"), replicas=replicas, selector=dict(matchLabels=labels),
                                  template=dict(metadata=dict(labels=labels), spec=dict(containers=[container]))))
        kube1.succeed("printf %s " + quote(json.dumps(manifest)) + " | " + kubectl + "create -f -")
        kube1.succeed(kubectl + "rollout status deployment/" + name + " --timeout=120s")
        workers.append(dict(name=name, claimant=claimant, uid=deployment(name)["metadata"]["uid"], baseline=False))
    return workers


with subtest("Admit the live Pod and leave the other Deployment cold"):
    start_kubernetes()
    kube1.wait_for_unit("postgresql-setup.service")
    binding = json.loads(kube1.succeed(tools["ledger"] + " install"))
    history = binding["history"]
    image = next(ref for ref in kube1.succeed("k3s ctr images list --quiet").splitlines()
                 if ref.startswith("docker.io/rancher/mirrored-pause:"))
    workers = create_workers(binding, names)
    (selected,) = json.loads(kube1.succeed(kubectl + "get pods -l hydra.io/worker=builder-a -o json"))["items"]
    pod = selected["metadata"]["uid"]
    configure(True)
    assert [json.loads(line)["action"] for line in kube1.succeed(scaler + " --once").splitlines()] == [
        "activated", "cold"]
    inspect(1, False, pod)

with subtest("Delay the old idle zero after gate close and grant fresh work"):
    configure(False)
    kube1.succeed("systemd-run --unit=previous " + scaler)
    kube1.wait_until_succeeds("test -s /run/zero.args", timeout=timeout)
    inspect(2, False, None)
    kube1.succeed("systemctl kill --signal=KILL previous.service")
    kube1.wait_until_succeeds("systemctl is-failed --quiet previous.service", timeout=timeout)
    args = base64.b64decode(kube1.succeed("cat /run/zero.args").strip(), validate=True).decode().split("\0")
    assert args[0] == "kubectl" and args[6:10] == ["patch", "deployment/builder-a", "--type=merge", "-p"]
    assert args[11:] == ["-o", "json", ""]
    zero = json.loads(args[10])
    before, cold = map(deployment, names)
    meta = before["metadata"]
    assert zero["spec"] == {"replicas": 0} and before["spec"]["replicas"] == 1
    assert all(zero["metadata"][key] == meta[key] for key in ("uid", "resourceVersion"))
    assert zero["metadata"]["labels"][revision] != meta["labels"][revision]
    command = shlex.join([tools["k3s"], *args[:-1]])
    kube1.succeed(shlex.join([tools["ledger"], "grant", history]))
    inspect(2, True, None)

with subtest("Enrollment alone leaves the exact old zero acceptable to Kubernetes"):
    kube1.succeed("systemd-run --unit=successor --no-block --property=Type=oneshot --remain-after-exit "
                  "--property=StandardOutput=file:/run/successor.out " + scaler + " --once")
    paused(names[0], before)
    inspect(3, True, None)
    preview = json.loads(kube1.succeed(command + " --dry-run=server"))
    assert preview["spec"]["replicas"] == 0 and preview["metadata"]["uid"] == meta["uid"]
    assert preview["metadata"]["labels"][revision] == zero["metadata"]["labels"][revision]
    assert deployment(names[0]) == before

with subtest("The first owner commit fences zero before the second acknowledgment or any readmission"):
    kube1.succeed("touch /run/builder-a.release")
    paused(names[1], cold)
    inspect(3, True, None)
    fenced = deployment(names[0])
    changed = fenced["metadata"]
    assert fenced["spec"] == before["spec"] and changed["labels"] == meta["labels"] | {owner: "3"}
    assert changed["uid"] == meta["uid"] and changed["generation"] == meta["generation"]
    assert changed["resourceVersion"] != meta["resourceVersion"]
    error = kube1.fail(command + " 2>&1")
    assert "Error from server (Conflict)" in error and names[0] in error, error
    assert deployment(names[0]) == fenced
    # Negative control only. A stale client must never refresh the version.
    zero["metadata"]["resourceVersion"] = changed["resourceVersion"]
    args[10] = json.dumps(zero)
    preview = json.loads(kube1.succeed(shlex.join([tools["k3s"], *args[:-1], "--dry-run=server"])))
    assert preview["spec"]["replicas"] == 0 and deployment(names[0]) == fenced
    inspect(3, True, None)

with subtest("Only after both acknowledgments readmit the same Pod with its original unlaunched hold"):
    kube1.succeed("touch /run/builder-b.release")
    kube1.wait_until_succeeds("systemctl is-active --quiet successor.service", timeout=timeout)
    assert [json.loads(line)["action"] for line in kube1.succeed("cat /run/successor.out").splitlines()] == [
        "activated", "cold"]
    inspect(3, True, pod)
    assert deployment(names[0])["metadata"]["labels"][revision] != changed["labels"][revision]
    assert deployment(names[1])["metadata"]["labels"][owner] == "3"
    kube1.succeed(shlex.join([tools["ledger"], "check", history]))


controller = "hydra-managed-warm-scaler"
ledger = tools["ledger"] + " elected "
psql = shlex.join([tools["postgres"], "-XAtqw", "-U", "elected", "-d", "elected"])


def controllers():
    items = json.loads(kube1.succeed(kubectl + "get pods -l app=" + controller + " -o json"))["items"]
    return {item["metadata"]["name"]: item for item in items if "deletionTimestamp" not in item["metadata"]}


def identity(item):
    status, = item["status"]["containerStatuses"]
    assert status["ready"] and status["restartCount"] == 0, status
    return item["metadata"]["uid"], item["spec"]["nodeName"], status["containerID"]


def output(name):
    return kube1.succeed(kubectl + "logs " + name)


def progress():
    sql = "SELECT json_build_array(epoch, pulse) FROM hydra_resource_reserved.warm_fleet"
    return json.loads(kube1.succeed(psql + " -c " + quote(sql)))


def admission():
    sql = """SELECT json_build_array(xmin::text, convert_from(instance, 'UTF8'))
        FROM hydra_resource_reserved.warm_workers WHERE claimant = 19"""
    return json.loads(kube1.succeed(psql + " -c " + quote(sql)))


def targets(epoch):
    result = []
    for worker in elected_workers:
        resource = deployment(worker["name"])
        metadata = resource["metadata"]
        assert metadata["uid"] == worker["uid"] and metadata["labels"][owner] == str(epoch), metadata
        result.append((metadata["generation"], metadata["labels"].get(revision), resource["spec"]))
    return result


def ready_actor():
    selected, = json.loads(kube1.succeed(kubectl + "get pods -l hydra.io/worker=elected-a -o json"))["items"]
    assert any(c["type"] == "Ready" and c["status"] == "True" for c in selected["status"]["conditions"])
    return selected["metadata"]["uid"]


with subtest("Install two elected scaler Pods against a separate fresh fleet and one protected writer"):
    elected = json.loads(kube1.succeed(ledger + "install"))
    elected_workers = create_workers(elected, ["elected-a", "elected-b"])
    actor = ready_actor()
    kube1.succeed(ledger + "grant " + quote(elected["history"]))
    # Only the disposable test network carries this single-server service.
    kube1.succeed(
        "set -euo pipefail; password=$(cat /proc/sys/kernel/random/uuid); "
        "printf \"ALTER ROLE elected PASSWORD '%s';\\n\" \"$password\" | " + psql + " -v ON_ERROR_STOP=1; "
        "printf '[managed]\\nhostaddr=" + tools["writer"] + "\\ndbname=elected\\nuser=elected\\npassword=%s\\n' "
        "\"$password\" | " + kubectl + "create secret generic scaler-writer-v1 --from-file=pg_service.conf=/dev/stdin"
    )
    immutable = kube1.succeed(kubectl + "patch secret scaler-writer-v1 --type=merge -p " +
                              quote(json.dumps({"immutable": True})) + " -o jsonpath='{.immutable}'")
    assert immutable.strip() == "true"
    options = dict(image=tools["imageRef"], executable="/bin/hydra-managed-warm-scaler-postgres",
                   kubectl="/bin/kubectl", secret="scaler-writer-v1", workers=elected_workers,
                   history=elected["history"], wireHistory=elected["wireHistory"], scope=elected["scope"],
                   intervalMs=500, graceMs=5000, electionQuietMs=15000)
    install_hydra(kube1, "elected", {"managedWarmScaler": options}, timeout,
                  [f"{kind}/{controller}" for kind in ("deployment", "configmap", "role", "rolebinding", "serviceaccount")])
    kube1.succeed(kubectl + "rollout status deployment/" + controller + " --timeout=120s", timeout=timeout)
    pair = {name: identity(item) for name, item in controllers().items()}
    assert len(pair) == 2 and {value[1] for value in pair.values()} == {"kube1", "kube2"}, pair
    running = '"action":"running"'
    waiting = "hydra-managed-warm-scaler-postgres: standby"
    retry(lambda _: any(running in output(name) for name in pair), timeout=timeout)
    active, = [name for name in pair if running in output(name)]
    survivor, = set(pair) - {active}
    retry(lambda _: waiting in output(survivor), timeout=timeout)
    assert running not in output(survivor)
    epoch, pulse = progress()
    assert epoch == 1 and pulse > 1
    retained = targets(epoch)
    gate = admission()
    assert gate[1] == actor and retained[0][1]
    kube1.succeed(ledger + "check " + quote(elected["history"]))


with subtest("The existing standby retains the admitted actor and hold after the active Pod is deleted"):
    # Cordon only the active host so a replacement cannot compete with the surviving Pod.
    node = pair[active][1]
    kube1.succeed("k3s kubectl cordon " + node)
    kube1.succeed(kubectl + "delete pod " + active + " --wait=true --timeout=90s", timeout=timeout)
    retry(lambda _: running in output(survivor), timeout=timeout)
    retry(lambda _: len(controllers()) == 2, timeout=timeout)
    current = controllers()
    assert identity(current[survivor]) == pair[survivor]
    replacement, = set(current) - {survivor}
    pending = current[replacement]
    assert pending["status"]["phase"] == "Pending" and not pending["spec"].get("nodeName")
    pending_uid = pending["metadata"]["uid"]
    new_epoch, new_pulse = progress()
    assert new_epoch == epoch + 1 and new_pulse > pulse
    # Acquisition also increments the counter. Require a further completed roster.
    retry(lambda _: progress()[1] > new_pulse, timeout=timeout)
    assert progress()[0] == new_epoch
    assert targets(new_epoch) == retained and ready_actor() == actor and admission() == gate
    kube1.succeed(ledger + "check " + quote(elected["history"]))


with subtest("The replacement joins as standby without taking over a progressing fleet"):
    kube1.succeed("k3s kubectl uncordon " + node)
    kube1.succeed(kubectl + "wait --for=condition=Ready pod/" + replacement + " --timeout=120s", timeout=timeout)
    retry(lambda _: waiting in output(replacement), timeout=timeout)
    assert running not in output(replacement)
    restored = controllers()
    assert identity(restored[survivor]) == pair[survivor]
    assert identity(restored[replacement])[:2] == (pending_uid, node)
    final_epoch, final_pulse = progress()
    assert final_epoch == new_epoch and final_pulse > new_pulse
    assert targets(final_epoch) == retained and ready_actor() == actor and admission() == gate
    kube1.succeed(ledger + "check " + quote(elected["history"]))
