"""Run stock Nix in an admitted K3s Pod with one protected PostgreSQL pool."""

timeout = timedelta(seconds=120)
state = "/run/managed-warm-pod"
port = 20070
name = "warm-execution"
labels = {"hydra.io/worker": name, "hydra.io/claimant": "19", "hydra.io/autoscale": "true"}
grace_ms = 5000
kube = [tools["k3s"], "kubectl", "-n", "hydra"]


def run(*args):
    return kube1.succeed(shlex.join(args), timeout=timeout)


def kubectl(*args):
    return run(*kube, *args)


def get(*args):
    return json.loads(kubectl("get", *args, "-o=json"))


def write(path, text):
    kube1.succeed("umask 077 && " + shlex.join(["printf", "%s", text]) + " > " + quote(path))


def install(manifest):
    write(state + "/object.json", json.dumps(manifest))
    kubectl("create", "-f", state + "/object.json")


def desired():
    workload = get("deployment/" + name)
    assert workload["metadata"]["uid"] == deployment
    return workload["spec"]["replicas"]


def pods():
    return get("pods", "-l", "hydra.io/worker=" + name)["items"]


def native(action, key, actor="fixture"):
    return run(*tools["fixture"], action, pins["history"], address, str(key), drv, out, actor)


def snapshot():
    return json.loads(run(*scaler, "--inspect"))


def cold(_):
    return desired() == 0 and not pods() and snapshot()["admitted"] is None


def active(_):
    if desired() != 1:
        return False
    observed = pods()
    if len(observed) != 1 or "deletionTimestamp" in observed[0]["metadata"]:
        return False
    candidate = observed[0]
    ready = any(c["type"] == "Ready" and c["status"] == "True" for c in candidate["status"].get("conditions", []))
    if not ready or snapshot()["admitted"] != candidate["metadata"]["uid"]:
        return False
    service = get("service/" + name)
    assert service["metadata"]["uid"] == service_uid and service["spec"]["clusterIP"] == address
    slices = get("endpointslices", "-l", "kubernetes.io/service-name=" + name)["items"]
    targets = [r["targetRef"]["uid"] for s in slices for r in s["endpoints"] if r["conditions"].get("ready")]
    return targets == [candidate["metadata"]["uid"]]


def only_pod():
    retry(active, timeout=timeout)
    pod, = pods()
    container, = pod["status"]["containerStatuses"]
    assert pod["spec"]["nodeName"] == "kube1" and container["restartCount"] == 0, pod
    return pod["metadata"]["name"], pod["metadata"]["uid"]


def advertise():
    config = pins | {"postgres": postgres, "claimants": ["19"], "profile": "fixture", "realizationBatch": 2,
                     "route": {"host": address, "port": port, "claimant": "19"}}
    path = state + "/advertise.json"
    write(path, json.dumps(config))
    args = [tools["scheduler"], "advertise-managed-warm", path, "--once"]

    def observe(last):
        status, out = kube1.execute(shlex.join(args) + " 2>&1", timeout=timeout)
        if status and "unconfirmed managed worker instance" in out and not last:
            return False
        assert status == 0 and out.strip() == "advertised", (status, out)
        return True

    retry(observe, timeout=timeout)
    assert run(*args).strip() == "unchanged"


def compare_directory(revision, actor):
    assert query("""
        SELECT concat_ws(' ', claimant, octet_length(journal), draining::int, revision,
                         convert_from(worker, 'UTF8'), convert_from(host, 'UTF8'), port)
          FROM hydra_executor_directory.roles
    """) == f"19 0 0 {revision} {actor} {address} {port}"


def query(sql):
    return run(tools["pg"] + "/psql", "-XqAtw", "-v", "ON_ERROR_STOP=1", "-h", "/run/postgresql",
               "-U", "fleet", "-d", "fleet", "-c", sql).strip()


def pod_exec(pod, *command):
    return kubectl("exec", pod, "--", *command)


def worker_state(pod, actor):
    return pod_exec(pod, "/bin/ls", "-1", "/execution/pod-" + actor).splitlines()


def launch_history():
    return query("""
        SELECT concat_ws(' ', l.request_id, l.generation, l.assignment, l.state, CASE WHEN s.held THEN 'held' ELSE 'released' END)
          FROM hydra_resource_reserved.launches l
          JOIN hydra_resource_reserved.recoverable_grants g USING (request_id, generation, assignment)
          JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation)
         ORDER BY request_id
    """).splitlines()


start_kubernetes()
with subtest("Provision a cold pinned Deployment, private stock Nix store and managed fleet"):
    kube1.wait_for_unit("postgresql-setup.service", timeout=timeout)
    run("install", "-d", "-m", "0700", state)
    postgres = {"service": "fleet", "serviceFile": tools["profile"]}
    pins = {"history": run(*tools["fixture"], "provision").strip(), "wireHistory": "c" * 64,
            "scope": "a" * 64, "pool": "warm", "resourceLimits": [{"name": "cpu", "maximum": 1}]}
    assert len(pins["history"]) == 32
    drv = run(tools["nix"] + "/nix-instantiate", "--store", "local", tools["job"]).strip()
    out = run(tools["nix"] + "/nix-store", "--store", "local", "--query", "--outputs", drv).strip()
    kube1.fail("test -e " + quote(out))
    pins_for_worker = pins | {"postgres": {"service": "fleet", "serviceFile": "/config/pg_service.conf"},
                             "claimants": ["19"], "claimant": "19", "host": "0.0.0.0", "port": port,
                             "directory": "/execution", "launchScopes": [{"key": "fixture", "systems": [tools["system"]]}]}
    write(state + "/worker.json", json.dumps(pins_for_worker))
    write(state + "/pg_service.conf", f"[fleet]\nhost={tools['database']}\ndbname=fleet\nuser=fleet\nconnect_timeout=4\n")
    kubectl("create", "secret", "generic", name, "--from-file=" + state + "/worker.json",
            "--from-file=" + state + "/pg_service.conf")
    container = {
        "name": "worker", "image": tools["image"], "imagePullPolicy": "Never", "command": [tools["stage"]],
        # Linux stock Nix needs namespace and build-user capabilities here.
        "securityContext": {"privileged": True, "runAsUser": 0},
        "env": [{"name": "HYDRA_WORKER_INSTANCE", "valueFrom": {"fieldRef": {"fieldPath": "metadata.uid"}}}],
        "ports": [{"name": "grpc", "containerPort": port}],
        "readinessProbe": {"tcpSocket": {"port": "grpc"}, "periodSeconds": 1},
        "volumeMounts": [{"name": "config", "mountPath": "/config", "readOnly": True},
                         {"name": "execution", "mountPath": "/execution"}],
    }
    workload = {"containers": [container], "automountServiceAccountToken": False,
                "volumes": [{"name": "config", "secret": {"secretName": name}},
                            {"name": "execution", "emptyDir": {}}]}
    install({"apiVersion": "apps/v1", "kind": "Deployment",
             "metadata": {"name": name, "labels": labels, "annotations": {"hydra.io/history": pins["wireHistory"],
                                                                       "hydra.io/scope": pins["scope"]}},
             "spec": {"replicas": 0, "strategy": {"type": "Recreate"}, "selector": {"matchLabels": labels},
                      "template": {"metadata": {"labels": labels}, "spec": workload}}})
    install({"apiVersion": "v1", "kind": "Service", "metadata": {"name": name},
             "spec": {"selector": labels, "ports": [{"name": "grpc", "port": port, "targetPort": "grpc"}]}})
    service = get("service/" + name)
    address = service["spec"]["clusterIP"]
    service_uid = service["metadata"]["uid"]
    deployment = get("deployment/" + name)["metadata"]["uid"]
    config = state + "/scaler.json"
    write(config, json.dumps(pins | {"postgres": postgres, "intervalMs": 500, "graceMs": grace_ms,
                                   "kubernetes": {"k3s": tools["k3s"], "namespace": "hydra",
                                                  "kubeconfig": "/etc/rancher/k3s/k3s.yaml"},
                                   "workers": [{"name": name, "claimant": "19", "uid": deployment, "baseline": False}]}))
    scaler = [tools["scaler"], config]
    assert cold(None) and not snapshot()["charged"]
    run("systemd-run", "--unit", "managed-warm-pod-scaler", "--property=Type=exec", *scaler)

with subtest("A cold grant wakes one Pod; only its admitted UID may claim the charged build"):
    native("grant", 101)
    pod, first = only_pod()
    assert pod_exec(pod, "/bin/printenv", "HYDRA_WORKER_INSTANCE").strip() == first
    assert pod_exec(pod, tools["nix"] + "/nix-store", "--store", "local", "--query", "--outputs", drv).strip() == out
    pod_exec(pod, "/bin/sh", "-ec", 'test ! -S /nix/var/nix/daemon-socket/socket && test ! -e "$1"', "check", out)
    # A second service invocation in the same Pod can share the UID and emptyDir.
    message = kube1.fail(shlex.join([*kube, "exec", pod, "--", tools["worker"], "/config/worker.json"]) + " 2>&1",
                         timeout=timeout)
    assert "managed warm Pod UID already started; replace the Pod" in message, message
    assert active(None) and not launch_history()
    advertise()
    compare_directory(1, first)
    native("start", 101, first)
    gate_result: list[str] = []

    def sandbox(_):
        code, output = kube1.execute(shlex.join([*kube, "exec", pod, "--", tools["gate"]]), timeout=timeout)
        if code == 0:
            gate_result.append(output.strip())
        return code == 0

    retry(sandbox, timeout=timeout)
    expiry = monotonic() + grace_ms / 1000
    retry(lambda _: monotonic() >= expiry and active(None), timeout=timeout)
    assert snapshot()["charged"] and launch_history() == ["101 0 0 claimed held"]
    fifo, = gate_result
    assert fifo.startswith("/proc/") and fifo.endswith("/root/build/release")
    assert worker_state(pod, first).count("101-0-0.decision") == 1
    pod_exec(pod, "/bin/sh", "-ec", 'test -p "$1" && printf "release\n" > "$1"', "build", fifo)
    kube1.wait_until_succeeds(shlex.join([*kube, "exec", pod, "--", "/bin/test", "-f", out]), timeout=timeout)
    pod_exec(pod, tools["nix"] + "/nix-store", "--store", "local", "--verify-path", out)
    assert pod_exec(pod, "/bin/cat", out) == tools["contents"]
    kube1.fail("test -e " + quote(out))

with subtest("Joined completion releases exactly once before the Pod scales to zero"):
    receipt = json.loads(native("complete", 101, first))
    assert receipt and launch_history() == ["101 0 0 retired-claimed released"]
    retry(cold, timeout=timeout)
    assert not snapshot()["charged"]
    compare_directory(1, first)

with subtest("The replacement replays the receipt without a build and refuses the obsolete Pod UID"):
    native("grant", 102)
    replacement, second = only_pod()
    assert pod != replacement and first != second
    pod_exec(replacement, "/bin/test", "!", "-e", out)
    compare_directory(1, first)
    advertise()
    compare_directory(2, second)
    native("reject-stale", 102, first)
    assert launch_history() == ["101 0 0 retired-claimed released"]
    assert receipt == json.loads(native("replay", 101, first))
    pod_exec(replacement, "/bin/test", "!", "-e", out)
    assert not any(file.endswith(".decision") for file in worker_state(replacement, second))
    assert launch_history() == ["101 0 0 retired-claimed released"] and snapshot()["charged"]
    native("retire-unused", 102)
    retry(cold, timeout=timeout)
    assert launch_history() == ["101 0 0 retired-claimed released", "102 0 0 retired-unused released"]
    assert not snapshot()["charged"]
