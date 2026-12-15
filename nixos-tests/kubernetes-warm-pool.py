"""Bring up worker routes and verify dispatch against the committed grant."""

from time import monotonic, sleep

start_kubernetes()
timeout = timedelta(seconds=180)
gates = tools["gates"]
ledger = "/var/lib/queue.sqlite"
registrations = "/var/lib/registrations.sqlite"
queue_file = "/run/queue.json"
pool_file = "/run/pool.json"
browser = "evaluator" in tools
grant_only = not browser and "collector" not in tools
# Keep both endpoints available while the transfer test rotates the
# publication profile and evaluates a third job with no worker slot held.
grace = 95 if "cache" in tools else 35 if browser else 20
hosts = (kube1, kube3)
names = ("hydra-worker-a", "hydra-worker-b")
claimants = ("19", "20")
port = 20070
resources = (*names, "eval", "eval2") if browser else names
scopes = ['["demo","first"]', '["demo","second"]'] if browser else []
if "cache" in tools:
    scopes.append('["demo","third"]')
capacity = {"pool": "build", "resourceLimits": [{"name": name, "maximum": 1} for name in resources]}
queue = capacity | {"sqlite": tools["sqlite"], "ledger": ledger, "registrations": registrations,
                    "evaluationScopes": scopes}
# Keep the image's runtime in /nix/store. The daemon client reads node
# derivations through the read-only physical store at the second mount.
daemon = "daemon?real=/host/nix/store"
assert (setup_cache is not None) == ("cache" in tools)
trusted = setup_cache(kube2, hosts) if setup_cache is not None else None
selector = {"originStore": daemon, "targetStore": daemon, "storeDir": "/nix/store"}


def config(path, value):
    kube2.succeed(shlex.join(["printf", "%s", json.dumps(value)]) + " > " + path)


def sql(query, db=ledger):
    return kube2.succeed(shlex.join([tools["sqlite"], "-batch", "-bail", "-cmd", ".timeout 5000",
                                     db, query])).strip()


def get(*objects):
    return json.loads(kube2.succeed(shlex.join([
        "k3s", "kubectl", "-n", "hydra", "get", *objects, "-o", "json",
    ]), timeout=timeout))


def once(role="reconcile"):
    return kube2.succeed(shlex.join([tools["scheduler"], role, queue_file, "--once"]), timeout=timeout)


def until(check):
    deadline = monotonic() + timeout.total_seconds()
    while monotonic() < deadline:
        if check():
            return
        sleep(1)
    kube2.execute("journalctl --no-pager -u scaler -u scaler-replacement -n 40; k3s kubectl -n hydra get pods -o wide")
    raise AssertionError("warm pool did not reach the expected state")


def admitted_uid(index):
    # Only a SQL NULL on this route is closed. Do not accept a missing
    # row or a string that happens to render like the instance bytes.
    value = sql(f"""
        SELECT CASE WHEN instance IS NULL THEN 'closed'
                    WHEN typeof(instance)='blob' THEN hex(instance) END
        FROM hydra_resource_worker_gate
        WHERE claimant='{claimants[index]}' AND scope=X'{pins["scope"]}'
    """)
    assert value, (names[index], value)
    return None if value == "closed" else bytes.fromhex(value)


def pods(index):
    return get("pods", "-l", "hydra.io/worker=" + names[index])["items"]


def ready_pod(index):
    current = pods(index)
    if len(current) != 1 or current[0]["metadata"].get("deletionTimestamp"):
        return None
    pod = current[0]
    containers = pod["status"].get("containerStatuses", [])
    if len(containers) != 1 or not containers[0]["ready"]:
        return None
    conditions = pod["status"].get("conditions", [])
    if [c["status"] for c in conditions if c["type"] == "Ready"] != ["True"]:
        return None
    return pod


def ready(index):
    pod = ready_pod(index)
    return pod is not None and admitted_uid(index) == pod["metadata"]["uid"].encode()


def pod_identity(index):
    pod = ready_pod(index)
    assert pod is not None
    (worker,) = pod["status"]["containerStatuses"]
    assert worker["ready"] and worker["restartCount"] == 0
    assert pod["spec"]["nodeName"] == ("kube1", "kube3")[index]
    (container,) = pod["spec"]["containers"]
    assert container["image"] == tools["imageRef"] and container["imagePullPolicy"] == "Never"
    assert container["command"][0] == "/bin/hydra-realization-worker"
    (instance,) = [e for e in container["env"] if e["name"] == "HYDRA_WORKER_INSTANCE"]
    assert "value" not in instance
    assert instance["valueFrom"]["fieldRef"] == {"apiVersion": "v1", "fieldPath": "metadata.uid"}
    mounts = {m["mountPath"]: m for m in container["volumeMounts"]}
    assert "/nix/store" not in mounts and "/nix" not in mounts
    volumes = {v["name"]: v for v in pod["spec"]["volumes"]}
    socket = "/nix/var/nix/daemon-socket"
    for path, host in [("/host/nix/store", "/nix/store"), (socket, socket)]:
        mount = mounts[path]
        assert mount["readOnly"] and volumes[mount["name"]]["hostPath"]["path"] == host
    return pod["metadata"]["uid"], worker["containerID"]


def identity(index):
    uid, container = pod_identity(index)
    assert admitted_uid(index) == uid.encode()
    return uid, container


def cold():
    return (get("deployment/" + names[1])["spec"]["replicas"] == 0
            and admitted_uid(1) is None and not pods(1))


with subtest("Install a baseline worker and an elastic worker at zero on the same named ledger"):
    config(queue_file, queue)
    once()
    pins = json.loads(kube2.succeed(shlex.join([tools["scheduler"], "named-pins", queue_file]), timeout=timeout))
    assert set(pins) == {"history", "scope"}
    workers = []
    expected = []
    for i, name in enumerate(names):
        claimant = claimants[i]
        authority_port = tools["authorityPort"] + i
        path = f"/run/authority-{i}.json"
        config(path, pins | {"warmPool": True, "ledger": capacity | {
            "backend": "named-sqlite", "database": ledger, "executable": tools["sqlite"],
            "claimant": claimant, "durableLaunches": True,
        }})
        kube2.succeed(shlex.join(["systemd-run", f"--unit=authority-{i}", tools["authority"],
                                  "--serve-named-authority", path, f"0.0.0.0:{authority_port}"]))
        kube2.wait_for_open_port(authority_port, timeout=timeout)
        scope = selector | {"key": "builder", "systems": [tools["system"]]}
        if trusted is not None:
            scope["derivationCache"] = tools["cache"]
        workers.append({
            "name": name, "warm": i == 0, "hostname": ("kube1", "kube3")[i], "port": port,
            "image": tools["imageRef"], "executable": "/bin/hydra-realization-worker", "config": {
                "nix": "/bin/nix", "nixStore": "/bin/nix-store",
                "namedAuthority": pins | {"warmPool": True, "host": tools["server"], "port": authority_port,
                                          "claimant": claimant, "trustDirectSuccess": True},
                "launchScopes": [scope],
                **({"footprintScope": "daemon-" + claimant} if trusted is not None else {}),
            },
        })
        if trusted is not None:
            workers[-1]["trustedPublicKeys"] = trusted[i]
        expected.extend([f"{kind}/{name}" for kind in ("service", "deployment", "configmap")])
    install_hydra(kube2, "hydra-workers", {"workers": workers}, timeout, expected)
    for name, worker in zip(names, workers, strict=True):
        data = get("configmap/" + name)["data"]
        assert json.loads(data["worker.json"]) == worker["config"]
    deployments = [get("deployment/" + name)["metadata"]["uid"] for name in names]
    initial = [get("service/" + name) for name in names]
    service_ids = [item["metadata"]["uid"] for item in initial]
    services = [item["spec"]["clusterIP"] for item in initial]
    assert len(set(services)) == 2 and "None" not in services
    routes = [
        {"host": ip, "port": port, "claimant": claimant, "timeoutMs": 90000 if trusted is not None else 30000}
        for ip, claimant in zip(services, claimants)
    ]
    config(queue_file, queue | {"realizationWorkers": routes})
    config(pool_file, pins | {
        "sqlite": tools["sqlite"], "ledger": ledger, "intervalMs": 1000, "graceMs": grace * 1000,
        "kubernetes": {"k3s": tools["k3s"], "kubeconfig": "/etc/rancher/k3s/k3s.yaml", "namespace": "hydra"},
        "workers": [{"name": name, "uid": deployments[i], "claimant": claimants[i], "baseline": i == 0}
                    for i, name in enumerate(names)],
    })
    scaler = [tools["scheduler"], "warm-pool", pool_file]
    kube2.succeed("k3s kubectl -n hydra rollout status deployment/" + names[0] + " --timeout=120s")

    if grant_only:
        # Enrollment requests one replica even for an already ready baseline.
        initial_baseline = pod_identity(0)
        initial_deployment = get("deployment/" + names[0])

    def initialized():
        kube2.wait_until_succeeds(shlex.join([*scaler, "--once"]), timeout=timeout)
        return ready(0)

    until(initialized)
    assert cold() and ready(0)
    baseline = identity(0)
    for guest in hosts:
        guest.succeed(f"mkdir {gates} && touch {gates}/started && chmod 0666 {gates}/started")


def expected_worker(job):
    # Only the transfer reference returns to A on the third job.
    if job == 2 and "cache" in tools:
        return int(tools["locality"])
    # In the directory scenario B keeps a lost claim while A takes fresh work.
    if job == 4 and "psql" in tools:
        return 0
    return int(job != 0)


def state(job):
    row = sql(f"""
        SELECT g.claimant, CAST(c.resource AS TEXT), c.units, r.state, g.slot_held, l.state,
               g.operation, g.assignment, CAST(g.descriptor AS TEXT)
        FROM hydra_resource_reserved_grants g
        JOIN hydra_resource_reserved_requests r USING(request_id,generation)
        JOIN hydra_resource_reserved_charges c USING(request_id,generation,operation)
        LEFT JOIN hydra_resource_worker_launches l USING(request_id,generation,assignment)
        WHERE g.request_id='{2**63 + job}' AND g.generation='0' AND r.winning_operation=g.operation
    """)
    group, operation, assignment, descriptor = row.rsplit("|", 3)
    offered = placements[job][expected_worker(job)]
    assert operation == offered["operation"] and assignment == "0", row
    assert json.loads(descriptor) == {"work": offered["descriptor"], "demand": offered["demand"]}, row
    return group


def expect(job, status):
    i = expected_worker(job)
    actual = state(job)
    assert actual == f"{claimants[i]}|{names[i]}|1|{status}", actual


def launch(job):
    i = expected_worker(job)
    kube2.wait_for_open_port(port, addr=services[i], timeout=timeout)
    once("execute-realizations")
    hosts[i].wait_until_succeeds(f"grep -Fx {labels[job]} {gates}/started", timeout=timeout)
    expect(job, "pending|1|claimed")


def release(job, output):
    i = expected_worker(job)
    hosts[i].succeed(f"printf 'release\\n' > {gates}/{labels[job]}", timeout=timeout)

    def settled():
        once("execute-realizations")
        return state(job).endswith("|succeeded|0|retired-claimed")

    until(settled)
    expect(job, "succeeded|0|retired-claimed")
    hosts[i].succeed(shlex.join([tools["nixStore"], "--store", "daemon", "--verify-path", output]))
    assert hosts[i].succeed("cat " + quote(output)) == labels[job] + "\n"
