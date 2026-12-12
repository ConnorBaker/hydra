"""Exercise committed demand, reuse, idle retirement and lost worker evidence."""

from time import monotonic, sleep

start_kubernetes()
timeout = timedelta(seconds=180)
gates = tools["gates"]
ledger = "/var/lib/queue.sqlite"
registrations = "/var/lib/registrations.sqlite"
queue_file = "/run/queue.json"
pool_file = "/run/pool.json"
grace = 20
hosts = (kube1, kube3)
names = ("hydra-worker-a", "hydra-worker-b")
claimants = ("19", "20")
port = 20070
capacity = {"pool": "build", "resourceLimits": [{"name": name, "maximum": 1} for name in names]}
queue = capacity | {"sqlite": tools["sqlite"], "ledger": ledger, "registrations": registrations,
                    "evaluationScopes": []}
selector = {"originStore": "daemon", "targetStore": "daemon", "storeDir": "/nix/store"}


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
    kube2.succeed(shlex.join([tools["scheduler"], role, queue_file, "--once"]), timeout=timeout)


def until(check):
    deadline = monotonic() + timeout.total_seconds()
    while monotonic() < deadline:
        if check():
            return
        sleep(1)
    kube2.execute("journalctl --no-pager -u scaler -n 40; k3s kubectl -n hydra get pods -o wide")
    raise AssertionError("warm pool did not reach the expected state")


def enabled(index):
    return sql(f"SELECT enabled FROM hydra_resource_worker_gate WHERE claimant='{claimants[index]}'")


def pods(index):
    return get("pods", "-l", "hydra.io/worker=" + names[index])["items"]


def ready(index):
    current = pods(index)
    if len(current) != 1 or current[0]["metadata"].get("deletionTimestamp"):
        return False
    containers = current[0]["status"].get("containerStatuses", [])
    return len(containers) == 1 and containers[0]["ready"] and enabled(index) == "1"


def identity(index):
    (pod,) = pods(index)
    (worker,) = pod["status"]["containerStatuses"]
    assert worker["ready"] and worker["restartCount"] == 0
    assert pod["spec"]["nodeName"] == ("kube1", "kube3")[index]
    return pod["metadata"]["uid"], worker["containerID"]


def cold():
    return (get("deployment/" + names[1])["spec"]["replicas"] == 0
            and enabled(1) == "0" and not pods(1))


with subtest("Install a baseline worker and an elastic worker at zero on the same named ledger"):
    config(queue_file, queue)
    once()
    history, scope = sql("""
        SELECT lower(hex(l.identity)),lower(hex(r.identity)) FROM hydra_resource_reserved_lineage l
        JOIN hydra_resource_worker_scope r USING(singleton) WHERE singleton=1
    """).split("|")
    pins = {"history": history, "scope": scope}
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
        kube2.succeed(shlex.join(["systemd-run", f"--unit=authority-{i}", tools["worker"],
                                  "--serve-named-authority", path, f"0.0.0.0:{authority_port}"]))
        kube2.wait_for_open_port(authority_port, timeout=timeout)
        workers.append({
            "name": name, "warm": i == 0, "hostname": ("kube1", "kube3")[i], "port": port,
            "image": tools["imageRef"], "executable": tools["worker"], "config": {
                "nix": tools["nix"], "nixStore": tools["nixStore"],
                "namedAuthority": pins | {"host": tools["server"], "port": authority_port,
                                          "claimant": claimant, "trustDirectSuccess": True},
                "launchScopes": [selector | {"key": "builder", "systems": [tools["system"]]}],
            },
        })
        expected.extend([f"{kind}/{name}" for kind in ("service", "deployment", "configmap")])
    install_hydra(kube2, "hydra-workers", {"workers": workers}, timeout, expected)
    deployments = [get("deployment/" + name)["metadata"]["uid"] for name in names]
    initial = [get("service/" + name) for name in names]
    service_ids = [item["metadata"]["uid"] for item in initial]
    services = [item["spec"]["clusterIP"] for item in initial]
    assert len(set(services)) == 2 and "None" not in services
    config(queue_file, queue | {"realizationWorkers": [
        {"host": ip, "port": port, "claimant": claimant, "timeoutMs": 30000}
        for ip, claimant in zip(services, claimants)
    ]})
    config(pool_file, pins | {
        "sqlite": tools["sqlite"], "ledger": ledger, "intervalMs": 1000, "graceMs": grace * 1000,
        "kubernetes": {"k3s": tools["k3s"], "kubeconfig": "/etc/rancher/k3s/k3s.yaml", "namespace": "hydra"},
        "workers": [{"name": name, "uid": deployments[i], "claimant": claimants[i], "baseline": i == 0}
                    for i, name in enumerate(names)],
    })
    scaler = [tools["scheduler"], "warm-pool", pool_file]
    kube2.succeed("k3s kubectl -n hydra rollout status deployment/" + names[0] + " --timeout=120s")

    def initialized():
        kube2.wait_until_succeeds(shlex.join([*scaler, "--once"]), timeout=timeout)
        return ready(0)

    until(initialized)
    assert cold() and ready(0)
    baseline = identity(0)


labels = ("base", "burst", "reuse", "lost")
outputs = []
placements = []


def instantiate(guest, label):
    drv = guest.succeed(shlex.join([tools["instantiate"], "--store", "daemon", "--argstr", "label",
                                    label, tools["jobs"]])).strip()
    output = guest.succeed(shlex.join([tools["nixStore"], "--store", "daemon", "-q", "--outputs", drv])).strip()
    guest.fail("test -e " + quote(output))
    return drv, output


with subtest("Stage identical derivations with no realized outputs on either host"):
    for guest in hosts:
        guest.succeed(f"mkdir {gates}; touch {gates}/started; chmod 0666 {gates}/started")
        guest.succeed(shlex.join(["mkfifo", "-m", "0666", *(f"{gates}/{label}" for label in labels)]))
    for label in labels:
        drv, output = instantiate(kube1, label)
        assert instantiate(kube3, label) == (drv, output)
        outputs.append(output)
        descriptor = "hydra-realization:1:" + json.dumps(selector | {
            "profile": "builder", "derivationPath": drv, "outputName": "out", "outputPath": output,
        }, separators=(",", ":"), sort_keys=True)
        placements.append([{
            "id": name, "worker": name, "operation": str(73 + i), "claimant": claimants[i],
            "descriptor": descriptor, "demand": [{"name": name, "units": 1}],
        } for i, name in enumerate(names)])
    assert len(set(outputs)) == len(labels)


def state(job):
    row = sql(f"""
        SELECT g.claimant, CAST(c.resource AS TEXT), c.units, r.state, g.slot_held, l.state,
               g.operation, g.assignment, CAST(g.descriptor AS TEXT)
        FROM hydra_resource_reserved_grants g
        JOIN hydra_resource_reserved_requests r USING(request_id,generation)
        JOIN hydra_resource_reserved_charges c USING(request_id,generation,operation)
        LEFT JOIN hydra_resource_worker_launches l USING(request_id,generation,assignment)
        WHERE g.request_id='{2**63 + job}' AND g.generation='0'
    """)
    group, operation, assignment, descriptor = row.rsplit("|", 3)
    offered = placements[job][int(job != 0)]
    assert operation == offered["operation"] and assignment == "0", row
    assert json.loads(descriptor) == {"work": offered["descriptor"], "demand": offered["demand"]}, row
    return group


def expect(job, status):
    i = int(job != 0)
    actual = state(job)
    assert actual == f"{claimants[i]}|{names[i]}|1|{status}", actual


def admit(job):
    # Seed only the same enrollment boundary as NamedRealization.py.
    # All four registrations prefer A. Only committed capacity can force B.
    evidence = json.dumps({"placements": placements[job]}).encode().hex()
    sql(f"""
        BEGIN IMMEDIATE;
        INSERT INTO hydra_realization_intents VALUES ({job},'{job+1}','0',
            CAST('["job"]' AS BLOB), CAST('out' AS BLOB), '0', X'{evidence}');
        UPDATE hydra_realization_range SET next_request={job+1};
        COMMIT;
    """, registrations)
    once()
    expect(job, "pending|1|")


def launch(job):
    i = int(job != 0)
    kube2.wait_for_open_port(port, addr=services[i], timeout=timeout)
    once("execute-realizations")
    hosts[i].wait_until_succeeds(f"grep -Fx {labels[job]} {gates}/started", timeout=timeout)
    expect(job, "pending|1|claimed")


def finish(job):
    i = int(job != 0)
    hosts[i].succeed(f"printf 'release\\n' > {gates}/{labels[job]}", timeout=timeout)

    def settled():
        once("execute-realizations")
        return state(job).endswith("|succeeded|0|retired-claimed")

    until(settled)
    expect(job, "succeeded|0|retired-claimed")
    hosts[i].succeed(shlex.join([tools["nixStore"], "--store", "daemon", "--verify-path", outputs[job]]))
    assert hosts[i].succeed("cat " + quote(outputs[job])) == labels[job] + "\n"
    hosts[1-i].fail("test -e " + quote(outputs[job]))


with subtest("A committed second grant wakes B while the baseline build is still running"):
    admit(0)
    launch(0)
    admit(1)
    assert cold()
    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler", *scaler]))
    until(lambda: ready(1))
    elastic = identity(1)
    launch(1)
    expect(0, "pending|1|claimed")


with subtest("Reuse the same worker for another output and contract after settlement"):
    finish(1)
    admit(2)
    launch(2)
    assert identity(1) == elastic
    expect(0, "pending|1|claimed")
    before_release = float(kube2.succeed("cat /proc/uptime").split()[0])
    finish(2)
    assert identity(1) == elastic
    until(cold)
    assert float(kube2.succeed("cat /proc/uptime").split()[0]) - before_release >= grace - 0.1
    assert identity(0) == baseline
    expect(0, "pending|1|claimed")
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse"]


with subtest("Renewed pressure reactivates B and allows A to settle independently"):
    admit(3)
    until(lambda: ready(1))
    renewed = identity(1)
    assert renewed[0] != elastic[0] and renewed[1] != elastic[1]
    launch(3)
    finish(0)
    expect(3, "pending|1|claimed")
    assert kube1.succeed(f"cat {gates}/started").splitlines() == ["base"]


with subtest("A lost direct worker keeps its unresolved charge through scaler restart"):
    # Killing the client does not tell us whether the daemon stopped its build.
    # Leave this final FIFO closed. Only an explicit settlement could release B.
    (old,) = pods(1)
    kube2.succeed(shlex.join(["k3s", "kubectl", "-n", "hydra", "delete", "pod",
                              old["metadata"]["name"], "--timeout=90s"]), timeout=timeout)
    kube2.succeed("systemctl restart scaler")
    until(lambda: ready(1))
    replacement = identity(1)
    assert replacement[0] != renewed[0] and replacement[1] != renewed[1]
    kube2.wait_for_open_port(port, addr=services[1], timeout=timeout)
    rejected = kube2.fail(shlex.join([tools["scheduler"], "execute-realizations", queue_file, "--once"])
                          + " 2>&1", timeout=timeout)
    assert "worker could not recover realization binding" in rejected, rejected
    kube2.succeed(f"sleep {grace+3}; systemctl is-active --quiet scaler")
    # A live process alone could be failing every query. Check a fresh
    # successful observation without running two writers for the fleet.
    kube2.succeed("systemctl stop scaler")
    turns = kube2.succeed(shlex.join([*scaler, "--once"]), timeout=timeout)
    assert {"claimant": claimants[1], "name": names[1], "action": "running"} in [
        json.loads(line) for line in turns.splitlines()
    ], turns
    assert ready(1) and identity(1) == replacement
    assert identity(0) == baseline
    expect(3, "pending|1|claimed")
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "4"
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse", "lost"]
    final = [get("service/" + name) for name in names]
    assert service_ids == [item["metadata"]["uid"] for item in final]
    assert services == [item["spec"]["clusterIP"] for item in final]
    assert deployments == [get("deployment/" + name)["metadata"]["uid"] for name in names]
