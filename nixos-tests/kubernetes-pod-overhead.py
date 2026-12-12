"""Disposable single-node probe only. The guest daemon is trusted by both arms."""
from time import monotonic_ns as now

entry = now()  # before the rest of the Python imports
import json
import os
from pathlib import Path
import resource
import statistics
import subprocess
import sys
from time import sleep

state = Path("/var/lib/hydra-pod-overhead")
fifo = state / "ready.fifo"
kubectl = ["k3s", "kubectl", "-n", "hydra"]


def emit(kind, **values):
    print("HYDRA_POD_" + kind, json.dumps(values, separators=(",", ":")), flush=True)


def run(*args, data=None):
    return subprocess.check_output(args, text=True, input=data, timeout=60).strip()


def publish(path, **values):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(values))
    tmp.rename(path)


def check_clock():
    offsets = Path("/proc/self/timens_offsets").read_text().splitlines()
    assert ["monotonic", "0", "0"] in [line.split() for line in offsets], offsets


def worker(nixbin, mode):
    check_clock()
    uid = os.environ["POD_UID"]
    if mode == "ready":
        queue = fifo.open()
        publish(state / "listening", uid=uid, entry=entry)
    while True:
        label = queue.readline().strip() if mode == "ready" else mode
        pickup = now()
        if label == "stop":
            return
        job = json.loads((state / label).read_text())
        cmd = [nixbin + "/nix-store", "--store", "daemon", "--realise", job["drv"]]
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        start = now()
        out = run(*cmd)
        end = now()
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        assert out == job["out"] and Path(out).read_bytes() == (label + "\n").encode()
        publish(state / (label + ".done"), uid=uid, entry=entry, pickup=pickup,
                start=start, end=end, checked=now(), label=label, out=out,
                clientUserUs=round(1e6 * (after.ru_utime - before.ru_utime)),
                clientSystemUs=round(1e6 * (after.ru_stime - before.ru_stime)))
        if mode != "ready":
            return


def manifest(image, nixbin, mode):
    dirs = {"state": str(state), "store": "/nix/store", "daemon": "/nix/var/nix/daemon-socket"}
    container = {
        "name": "probe", "image": image, "imagePullPolicy": "Never",
        "command": [sys.executable, "-B", __file__, "worker", nixbin, mode],
        "env": [
            {"name": "POD_UID", "valueFrom": {"fieldRef": {"fieldPath": "metadata.uid"}}},
            {"name": "HOME", "value": str(state)}, {"name": "TMPDIR", "value": str(state)},
        ],
        "volumeMounts": [{"name": name, "mountPath": path, "readOnly": name != "state"}
                         for name, path in dirs.items()],
    }
    return json.dumps({
        "apiVersion": "v1", "kind": "Pod", "metadata": {"name": mode},
        "spec": {
            "nodeSelector": {"kubernetes.io/hostname": "kube1"},
            "automountServiceAccountToken": False, "restartPolicy": "Never",
            "containers": [container],
            "volumes": [{"name": name, "hostPath": {"path": path, "type": "Directory"}}
                        for name, path in dirs.items()],
        },
    })


def read_result(name):
    path = state / name
    deadline = now() + 60_000_000_000
    while not path.exists():
        if now() > deadline:
            raise TimeoutError(name)
        sleep(0.002)
    return json.loads(path.read_text())


def check_pod(name, uid, phase):
    pod = "pod/" + name
    run(*kubectl, "wait", "--for=jsonpath={.status.phase}=" + phase, pod, "--timeout=45s")
    obj = json.loads(run(*kubectl, "get", pod, "-o", "json"))
    assert obj["metadata"]["uid"] == uid and obj["spec"]["nodeName"] == "kube1"
    status, = obj["status"]["containerStatuses"]
    assert status["restartCount"] == 0 and obj["status"]["phase"] == phase
    if phase == "Succeeded":
        assert status["state"]["terminated"]["exitCode"] == 0
    else:
        assert "running" in status["state"]
    return status["imageID"]


def measure(nixbin, jobs, image, fd):
    check_clock()
    store = nixbin + "/nix-store"
    emit("SETUP", image=image, nix=run(store, "--version"), k3s=run("k3s", "--version"))
    run(*kubectl, "create", "-f", "-", data=manifest(image, nixbin, "ready"))
    resident = read_result("listening")
    image_id = check_pod("ready", resident["uid"], "Running")
    assert image_id
    emit("NODE", imageID=image_id, clock="guest CLOCK_MONOTONIC ns", resident=resident)
    seen = {resident["uid"]}
    outputs = set()
    samples = {"ready": [], "fresh": []}
    for pair in range(9):
        order = ["ready", "fresh"] if pair % 2 == 0 else ["fresh", "ready"]
        for position, arm in enumerate(order):
            label = f"probe-{pair}-{position}"
            drv = run(nixbin + "/nix-instantiate", jobs, "--argstr", "label", label)
            out = run(store, "--query", "--outputs", drv)
            assert out not in outputs and not os.path.lexists(out)
            assert run(store, "--store", "local", "--check-validity", "--print-invalid", out) == out
            outputs.add(out)
            publish(state / label, drv=drv, out=out)
            request = (label + "\n").encode()
            spec = manifest(image, nixbin, label)
            submit = now()
            if arm == "ready":
                assert os.write(fd, request) == len(request)
            else:
                run(*kubectl, "create", "-f", "-", data=spec)
            returned = now()
            result = read_result(label + ".done")
            received = now()
            assert result["label"] == label and result["out"] == out
            uid = result["uid"]
            if arm == "ready":
                assert (uid, result["entry"]) == (resident["uid"], resident["entry"])
                assert result["entry"] < submit
                assert check_pod("ready", uid, "Running") == image_id
            else:
                assert uid not in seen and submit <= result["entry"] <= result["pickup"]
                seen.add(uid)
                assert check_pod(label, uid, "Succeeded") == image_id
            pickup, start, end, checked = (result[k] for k in ("pickup", "start", "end", "checked"))
            assert submit <= pickup <= start <= end <= checked <= received
            assert Path(out).read_bytes() == request
            run(store, "--store", "local", "--verify-path", out)
            assert "built-" + label in run(store, "--store", "local", "--read-log", drv).splitlines()
            ms = dict(submitCall=(returned-submit)/1e6, pickup=(pickup-submit)/1e6,
                      toNix=(start-submit)/1e6, nix=(end-start)/1e6,
                      checked=(checked-submit)/1e6, received=(received-submit)/1e6)
            if arm == "fresh":
                ms["pythonEntry"] = (result["entry"]-submit)/1e6
            emit("SAMPLE", pair=pair, position=position, warmup=pair == 0, arm=arm,
                 drv=drv, submit=submit, returned=returned, received=received, ms=ms, **result)
            if pair:
                samples[arm].append(ms)
            if arm == "fresh":
                run(*kubectl, "delete", "pod", label, "--wait=true", "--timeout=45s")
    assert os.write(fd, b"stop\n") == 5
    assert check_pod("ready", resident["uid"], "Succeeded") == image_id
    assert len(seen) == 10 and len(outputs) == 18
    for arm, rows in samples.items():
        assert len(rows) == 8
        summary = {}
        for key in rows[0]:
            values = [row[key] for row in rows]
            summary[key] = [min(values), statistics.median(values), max(values)]
        emit("SUMMARY", arm=arm, count=len(rows), minMedianMaxMs=summary)


if __name__ == "__main__":
    if sys.argv[1] == "worker":
        worker(*sys.argv[2:])
    else:
        state.mkdir(mode=0o700)
        os.environ["TMPDIR"] = str(state)
        os.mkfifo(fifo, 0o600)
        fd = os.open(fifo, os.O_RDWR | os.O_NONBLOCK)
        try:
            measure(*sys.argv[2:], fd)
        except Exception:
            subprocess.run([*kubectl, "get", "pods", "-o", "wide"], timeout=15)
            raise
        finally:
            os.close(fd)
