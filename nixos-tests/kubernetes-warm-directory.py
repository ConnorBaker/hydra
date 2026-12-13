# The directory can change which routes accept fresh work. The named ledger
# still owns the grant, its charge and the Pod allowed to claim it.
def run_directory(*args):
    return kube2.succeed(shlex.join([tools["scheduler"], "directory", queue_file, *args]), timeout=timeout)


def route(i, instance):
    return {"instance": instance, "host": services[i], "port": port}


def observe(i, version, instance=None, draining=False):
    role = ["realization", claimants[i]]
    entry = None if instance is None else route(i, instance) | {"draining": draining}
    row = json.loads(run_directory("show", *role))
    assert row == pins | {"role": role, "revision": str(version), "entry": entry}, row
    path = f"/run/route-{i}-{version}.json"
    config(path, row)
    return path


def refresh(i, expected):
    result = json.loads(run_directory("refresh-kubernetes", pool_file, claimants[i]))
    assert result == expected, result


def current(i, version, uid):
    refresh(i, {"status": "ready"} | route(i, uid))
    return observe(i, version, uid)


with subtest("Enroll the fixed Services and admit a cold worker before it has a Pod"):
    kube2.wait_for_unit("postgresql.service")
    config(queue_file, queue | {"realizationWorkers": routes, "executorDirectory": {"psql": tools["psql"]}})
    run_directory("provision")
    run_directory("register", observe(0, 0), baseline[0], services[0], str(port))
    current(0, 1, baseline[0])
    admit(0)
    launch(0)
    # A is occupied and B has a configured Service but no enrolled route.
    enroll(1)
    once()
    expect(0, "pending|1|claimed")
    assert sql("SELECT count(*) FROM hydra_resource_reserved_grants") == "1"
    run_directory("register", observe(1, 0), "cold-20", services[1], str(port))
    refresh(1, {"status": "unavailable"})
    observe(1, 1, "cold-20")
    once()
    expect(1, "pending|1|")
    assert cold()
    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler", *scaler]))
    until(lambda: ready(1))
    kube2.succeed("systemctl stop scaler")
    first_uid = identity(1)[0]
    current(1, 2, first_uid)


observer = "hydra-worker-observer-20"


def observed(expected):
    lines = kube2.succeed(f"journalctl -q -o cat -u {observer}.service --no-pager").splitlines()
    return any(json.loads(line) == expected for line in lines if line.startswith("{"))


with subtest("The observer publishes a replacement on the same Service while the launch gate pins its predecessor"):
    kube2.succeed(f"systemctl start {observer}.timer")
    until(lambda: observed({"status": "ready"} | route(1, first_uid)))
    observe(1, 2, first_uid)
    (old,) = pods(1)
    assert old["metadata"]["uid"] == first_uid
    kube2.succeed(shlex.join(["k3s", "kubectl", "-n", "hydra", "delete", "pod",
                              old["metadata"]["name"], "--timeout=90s"]), timeout=timeout)
    until(lambda: ready_pod(1) is not None)
    new_uid = pod_identity(1)[0]
    assert new_uid != first_uid

    def replaced():
        dep = get("deployment/" + names[1])
        assert dep["metadata"]["uid"] == deployments[1]
        status = dep.get("status", {})
        slices = get("endpointslices", "-l", "kubernetes.io/service-name=" + names[1])
        serving = [e["targetRef"]["uid"] for s in slices["items"] for e in s.get("endpoints", [])
                   if e["conditions"].get("ready")]
        return (serving == [new_uid] and status.get("observedGeneration") == dep["metadata"]["generation"]
                and all(status.get(k) == 1 for k in ("replicas", "readyReplicas", "updatedReplicas", "availableReplicas"))
                and not status.get("terminatingReplicas") and not status.get("unavailableReplicas"))

    until(replaced)
    service = get("service/" + names[1])
    assert service["metadata"]["uid"] == service_ids[1] and service["spec"]["clusterIP"] == services[1]
    until(lambda: observed({"status": "ready"} | route(1, new_uid)))
    active_route = observe(1, 3, new_uid)
    assert admitted_uid(1) == first_uid.encode() and not ready(1)
    expect(1, "pending|1|")

    # Require an application refusal through the enrolled Service. Neither
    # failed transport nor a missing binding demonstrates a closed gate.
    held = {
        "request": str(2**63 + 1), "generation": "0", "operation": placements[1][1]["operation"],
        "claimant": claimants[1], "assignment": "0",
        "profile": sql("SELECT CAST(descriptor AS TEXT) FROM hydra_resource_reserved_grants "
                       f"WHERE request_id='{2**63 + 1}' AND generation='0'"),
    }
    kube2.wait_for_open_port(port, addr=services[1], timeout=timeout)
    for operation, result in (("BIND", "BOUND"), ("START", "UNAVAILABLE")):
        request = {"dispatch": held, "operation": operation, "reservationScope": pins["scope"]}
        reply = json.loads(kube2.succeed(shlex.join([
            tools["grpcurl"], "-plaintext", "-connect-timeout", "5", "-max-time", "30",
            "-import-path", tools["authorityProto"], "-proto", "authority.proto",
            "-d", json.dumps(request), f"{services[1]}:{port}", "hydra.worker.v1.RealizationWorker/Control",
        ]), timeout=timeout))
        assert reply == request | {"result": result}, reply
    expect(1, "pending|1|")
    assert kube3.succeed(f"cat {gates}/started") == ""


with subtest("Drain survives another refresh and the scaler can still authorize the held assignment"):
    kube2.succeed(f"systemctl stop {observer}.timer {observer}.service")
    run_directory("drain", active_route)
    kube2.succeed(f"systemctl start {observer}.timer")
    until(lambda: observed({"status": "disabled"}))
    observe(1, 4, new_uid, draining=True)
    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler-rebound", *scaler]))
    until(lambda: ready(1))
    replacement = identity(1)
    assert replacement[0] == new_uid
    launch(1)
    expect(0, "pending|1|claimed")
    # Stop before releasing B so scale-down cannot race the admission check.
    kube2.succeed("systemctl stop scaler-rebound")
    finish(1)
    observe(1, 4, new_uid, draining=True)


with subtest("A drained worker with free capacity accepts fresh work only after explicit registration"):
    enroll(2)
    once()
    expect(0, "pending|1|claimed")
    expect(1, "succeeded|0|retired-claimed")
    assert sql("SELECT count(*) FROM hydra_resource_reserved_grants") == "2"
    assert identity(1) == replacement
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst"]
    drained = observe(1, 4, new_uid, draining=True)

    # Reconcile the same intent against the same Pod, Service and launch gate.
    run_directory("register", drained, new_uid, services[1], str(port))
    observe(1, 5, new_uid)
    once()
    expect(2, "pending|1|")
    launch(2)
    finish(2)
    assert identity(1) == replacement
    expect(0, "pending|1|claimed")
    finish(0)
    assert kube1.succeed(f"cat {gates}/started").splitlines() == ["base"]
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse"]
