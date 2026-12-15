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


def replace_standby(previous_uid, version):
    (old,) = pods(1)
    assert old["metadata"]["uid"] == previous_uid
    kube2.succeed(shlex.join(["k3s", "kubectl", "-n", "hydra", "delete", "pod",
                              old["metadata"]["name"], "--timeout=90s"]), timeout=timeout)
    until(lambda: ready_pod(1) is not None)
    new_uid = pod_identity(1)[0]
    assert new_uid != previous_uid

    def replaced():
        dep = get("deployment/" + names[1])
        assert dep["metadata"]["uid"] == deployments[1]
        status = dep.get("status", {})
        slices = get("endpointslices", "-l", "kubernetes.io/service-name=" + names[1])
        serving = [e["targetRef"]["uid"] for s in slices["items"] for e in (s.get("endpoints") or [])
                   if e["conditions"].get("ready")]
        return (serving == [new_uid] and status.get("observedGeneration") == dep["metadata"]["generation"]
                and all(status.get(k) == 1 for k in ("replicas", "readyReplicas", "updatedReplicas", "availableReplicas"))
                and not status.get("terminatingReplicas") and not status.get("unavailableReplicas"))

    until(replaced)
    service = get("service/" + names[1])
    assert service["metadata"]["uid"] == service_ids[1] and service["spec"]["clusterIP"] == services[1]
    until(lambda: observed({"status": "ready"} | route(1, new_uid)))
    active = observe(1, version, new_uid)
    assert admitted_uid(1) == previous_uid.encode() and not ready(1)
    return new_uid, active


with subtest("The observer publishes a replacement on the same Service while the launch gate pins its predecessor"):
    kube2.succeed(f"systemctl start {observer}.timer")
    until(lambda: observed({"status": "ready"} | route(1, first_uid)))
    observe(1, 2, first_uid)
    new_uid, active_route = replace_standby(first_uid, 3)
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
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse"]


def lost_descriptor():
    return sql("SELECT hex(descriptor) FROM hydra_resource_reserved_grants "
               f"WHERE request_id='{2**63 + 3}' AND generation='0'")


def check_lost():
    expect(3, "pending|1|claimed")
    assert lost_descriptor() == original_descriptor
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse", "lost"]
    kube3.fail("test -e " + quote(outputs[3]))


def sweep_with_loss():
    # The consumer joins all rows before failing the pass. Only the lost
    # dispatch may fail, even when the same sweep advances A's fresh work.
    command = shlex.join([tools["scheduler"], "execute-realizations", queue_file, "--once"])
    errors = kube2.fail(command + " 2>&1", timeout=timeout)
    anchor = f"{2**63 + 3}:0:{placements[3][1]['operation']}"
    failures = [line for line in errors.splitlines() if "held realization" in line]
    assert failures == [f"hydra-scheduler: held realization {anchor}: worker could not recover realization binding"], errors
    assert "the realization pass had unavailable observations" in errors, errors
    check_lost()


with subtest("Refreshing a lost worker after claim preserves the original charge"):
    admit(3)
    launch(3)
    original_descriptor = lost_descriptor()
    assert original_descriptor
    finish(0)
    assert identity(1) == replacement
    check_lost()
    # Keep B's FIFO closed. Losing the Pod cannot prove its daemon stopped.
    successor_uid, _ = replace_standby(new_uid, 6)
    check_lost()
    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler-successor", *scaler]))
    until(lambda: ready(1))
    successor = identity(1)
    assert successor[0] == successor_uid and successor[1] != replacement[1]
    kube2.wait_for_open_port(port, addr=services[1], timeout=timeout)
    sweep_with_loss()


with subtest("A completes fresh work while B's replacement refuses the old binding"):
    assert identity(0) == baseline
    observe(0, 1, baseline[0])
    observe(1, 6, successor_uid)
    admit(4)
    sweep_with_loss()
    kube1.wait_until_succeeds(f"grep -Fx fresh {gates}/started", timeout=timeout)
    expect(4, "pending|1|claimed")
    kube1.succeed(f"printf 'release\\n' > {gates}/fresh", timeout=timeout)

    def fresh_settled():
        sweep_with_loss()
        return state(4).endswith("|succeeded|0|retired-claimed")

    until(fresh_settled)
    expect(4, "succeeded|0|retired-claimed")
    kube1.succeed(shlex.join([tools["nixStore"], "--store", "daemon", "--verify-path", outputs[4]]))
    assert kube1.succeed("cat " + quote(outputs[4])) == "fresh\n"
    kube3.fail("test -e " + quote(outputs[4]))
    assert kube1.succeed(f"cat {gates}/started").splitlines() == ["base", "fresh"]
    assert sql("SELECT count(*), sum(slot_held) FROM hydra_resource_reserved_grants") == "5|1"
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "5"
    assert identity(0) == baseline and identity(1) == successor
    check_lost()
