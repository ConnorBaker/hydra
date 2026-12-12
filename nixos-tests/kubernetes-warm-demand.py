# A cold wake labels the rollout with the pre-write Deployment generation.
# Readiness fences at one replica must keep that activation.
activation_key = "hydra.io/activation"


def observed_generation():
    deployment = get("deployment/" + names[1])
    return deployment.get("status", {}).get("observedGeneration") == deployment["metadata"]["generation"]


def standby(replicas, marker):
    if not replicas:
        until(observed_generation)
    deployment = get("deployment/" + names[1])
    meta, spec = deployment["metadata"], deployment["spec"]
    assert meta["uid"] == deployments[1] and spec["replicas"] == replicas
    assert meta["labels"].get(activation_key) == marker
    assert spec["template"]["metadata"]["labels"].get(activation_key) == marker
    if replicas:
        (pod,) = pods(1)
        assert not pod["metadata"].get("deletionTimestamp")
        assert pod["metadata"]["labels"][activation_key] == marker
        assert admitted_uid(1) == pod["metadata"]["uid"].encode()
    else:
        assert not pods(1) and admitted_uid(1) is None
    return meta["generation"]


with subtest("A committed second grant wakes B while the baseline build is still running"):
    active = get("deployment/" + names[0])
    assert baseline == initial_baseline
    assert activation_key not in active["metadata"]["labels"]
    assert active["spec"]["template"] == initial_deployment["spec"]["template"]
    revision = "hydra.io/scale-revision"
    assert active["metadata"]["labels"][revision] != initial_deployment["metadata"]["labels"].get(revision)
    admit(0)
    launch(0)
    admit(1)
    first_generation = standby(0, None)
    first_marker = f"active-{first_generation}"
    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler", *scaler]))
    until(lambda: ready(1))
    standby(1, first_marker)
    expect(1, "pending|1|")
    elastic = identity(1)
    launch(1)
    expect(0, "pending|1|claimed")


with subtest("Reuse the same worker for another output and contract after settlement"):
    finish(1)
    admit(2)
    launch(2)
    standby(1, first_marker)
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


def scaler_owner():
    # Initialization may have taken more than one serial sweep.
    rows = sql("SELECT claimant,epoch FROM hydra_resource_worker_scaler ORDER BY claimant").splitlines()
    epoch = int(rows[0].split("|")[1])
    assert epoch > 0 and rows == [f"{key}|{epoch}" for key in ("", *claimants)], rows
    return epoch


def incumbent():
    unit = kube2.succeed("systemctl show scaler.service -p ActiveState -p MainPID -p InvocationID -p NRestarts")
    props = dict(line.split("=", 1) for line in unit.splitlines())
    assert props["ActiveState"] == "active" and props["NRestarts"] == "0", props
    assert int(props["MainPID"]) > 0 and props["InvocationID"], props
    return props, scaler_owner()


def deployment_binding(name):
    obj = get("deployment/" + name)
    meta = obj["metadata"]
    return meta["uid"], meta["generation"], meta["labels"][revision], obj["spec"]["replicas"]


def inspect_fleet(b_generation, b_charged, b_serving):
    epoch = scaler_owner()
    before = [deployment_binding(name) for name in names]
    gates_before = [admitted_uid(i) for i in range(2)]
    output = kube2.succeed(shlex.join([*scaler, "--inspect"]), timeout=timeout)
    rows = [json.loads(line) for line in output.splitlines()]
    for i, (row, serving) in enumerate(zip(rows, (baseline[0], b_serving), strict=True)):
        uid = gates_before[i]
        admitted = uid.decode() if uid is not None else None
        assert row["claimant"] == claimants[i] and row["name"] == names[i], row
        assert type(row["epoch"]) is int and type(row["generation"]) is int, row
        assert row["epoch"] == epoch and row["generation"] == (1, b_generation)[i], row
        assert row["charged"] is (True, b_charged)[i] and row["admitted"] == admitted, row
        provider = row["provider"]
        assert provider and isinstance(provider["version"], str) and provider["version"], row
        assert provider["desired"] is (serving is not None) and provider["ready"] is (serving is not None), row
        assert provider["serving"] == serving, row
        assert provider["matched"] is (serving is not None and serving == admitted), row
    assert epoch == scaler_owner()
    assert gates_before == [admitted_uid(i) for i in range(2)]
    assert before == [deployment_binding(name) for name in names]


with subtest("Inspecting the charged baseline and cold standby preserves the active scaler"):
    second_generation = standby(0, first_marker)
    original = incumbent()
    inspect_fleet(2, False, None)
    assert identity(0) == baseline and cold()
    expect(0, "pending|1|claimed")
    assert incumbent() == original


with subtest("Renewed pressure reactivates B and allows A to settle independently"):
    assert second_generation > first_generation
    second_marker = f"active-{second_generation}"
    admit(3)
    until(lambda: ready(1))
    standby(1, second_marker)
    assert incumbent() == original
    expect(3, "pending|1|")
    expect(0, "pending|1|claimed")
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse"]


def serving(uid):
    slices = get("endpointslices", "-l", "kubernetes.io/service-name=" + names[1])
    targets = [e["targetRef"]["uid"] for s in slices["items"] for e in s.get("endpoints", [])
               if e["conditions"].get("ready")]
    return targets == [uid]


def invoke(address, method, request):
    command = shlex.join([
        tools["grpcurl"], "-plaintext", "-connect-timeout", "5", "-max-time", "30",
        "-import-path", tools["authorityProto"], "-proto", "authority.proto",
        "-d", json.dumps(request), address, method,
    ])
    return json.loads(kube2.succeed(command, timeout=timeout))


def control(operation, result, **observed):
    request = {"dispatch": held, "operation": operation, "reservationScope": pins["scope"]}
    reply = invoke(f"{services[1]}:{port}", "hydra.worker.v1.RealizationWorker/Control", request)
    assert reply == request | {"result": result} | observed, reply


def authority_probe(operation, result, **extra):
    import base64
    import secrets

    request = pins | {
        "invocation": base64.b64encode(secrets.token_bytes(32)).decode(),
        "claimant": claimants[1], "operation": operation, "dispatch": held,
    } | extra
    reply = invoke(f"127.0.0.1:{tools['authorityPort'] + 1}", "hydra.authority.v1.NamedAuthority/Invoke", request)
    assert reply == {"echo": request, "result": result}, reply


def unconsumed():
    expect(0, "pending|1|claimed")
    expect(3, "pending|1|")
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "3"
    assert sql("SELECT count(*) FROM hydra_resource_reserved_grants") == "4"
    authority_probe("CURRENT", "CURRENT_YES")
    authority_probe("PERMISSION", "UNRECORDED")
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse"]


with subtest("Replace B after binding and before consuming the fourth grant"):
    kube2.succeed("systemctl stop scaler")
    previous = identity(1)
    assert previous[0] != elastic[0] and previous[1] != elastic[1]
    until(lambda: serving(previous[0]))
    # Preserve the exact outer descriptor, including its resource demand.
    held = {
        "request": str(2**63 + 3), "generation": "0", "operation": placements[3][1]["operation"],
        "claimant": claimants[1], "assignment": "0",
        "profile": sql("SELECT CAST(descriptor AS TEXT) FROM hydra_resource_reserved_grants "
                       f"WHERE request_id='{2**63 + 3}' AND generation='0'"),
    }
    control("BIND", "BOUND")
    control("OBSERVE", "FOUND", phase="PENDING")
    unconsumed()

    (prior_pod,) = pods(1)
    assert prior_pod["metadata"]["uid"] == previous[0]
    kube2.succeed(shlex.join(["k3s", "kubectl", "-n", "hydra", "delete", "pod",
                              prior_pod["metadata"]["name"], "--timeout=90s"]), timeout=timeout)
    until(lambda: ready_pod(1) is not None)
    renewed = pod_identity(1)
    assert renewed[0] != previous[0] and renewed[1] != previous[1]
    assert renewed[0] != elastic[0] and renewed[1] != elastic[1]
    until(lambda: serving(renewed[0]))
    kube2.wait_for_open_port(port, addr=services[1], timeout=timeout)
    assert admitted_uid(1) == previous[0].encode() and not ready(1)


with subtest("Inspection distinguishes the Ready replacement from the admitted Pod"):
    # Pod readiness can precede the Deployment status update.
    def replacement_available():
        deployment = get("deployment/" + names[1])
        status = deployment.get("status", {})
        return (status.get("observedGeneration") == deployment["metadata"]["generation"]
                and all(status.get(k) == 1 for k in ("replicas", "readyReplicas", "updatedReplicas", "availableReplicas"))
                and not status.get("terminatingReplicas") and not status.get("unavailableReplicas"))

    until(replacement_available)
    inspect_fleet(3, True, renewed[0])
    assert admitted_uid(1) == previous[0].encode() and not ready(1)
    unconsumed()
    control("OBSERVE", "UNKNOWN")
    control("BIND", "BOUND")
    # Require an application refusal through the live Service. A disconnect
    # or an unavailable RPC would not establish that START was denied.
    control("START", "UNAVAILABLE")
    control("OBSERVE", "FOUND", phase="PENDING")
    unconsumed()

    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler-rebound", *scaler]))
    until(lambda: ready(1))
    standby(1, second_marker)
    assert identity(1) == renewed
    # Present the deleted Pod's UID to the live authority while the grant
    # is still usable. Send a fresh invocation for the old UID.
    authority_probe("CLAIM_AT", "REFUSED", instance=previous[0])
    unconsumed()
    launch(3)
    control("OBSERVE", "FOUND", phase="ACTIVE")
    finish(3)
    assert identity(1) == renewed
    # While A is still occupied, a fifth grant must reuse the new Pod.
    expect(0, "pending|1|claimed")
    admit(4)
    launch(4)
    standby(1, second_marker)
    assert identity(1) == renewed
    finish(0)
    expect(4, "pending|1|claimed")
    assert kube1.succeed(f"cat {gates}/started").splitlines() == ["base"]


with subtest("A lost direct worker keeps its unresolved charge through scaler restart"):
    # Killing the client does not tell us whether the daemon stopped its build.
    # Leave this final FIFO closed. Only an explicit settlement could release B.
    kube2.succeed("systemctl stop scaler-rebound")
    old_revision = get("deployment/" + names[1])["metadata"]["labels"][revision]
    (old,) = pods(1)
    assert old["metadata"]["uid"] == renewed[0]
    kube2.succeed(shlex.join(["k3s", "kubectl", "-n", "hydra", "delete", "pod",
                              old["metadata"]["name"], "--timeout=90s"]), timeout=timeout)
    # Kubernetes can replace a Pod without changing the activation label.
    # With the scaler stopped, a Ready replacement is still unadmitted.
    until(lambda: ready_pod(1) is not None)
    replacement = pod_identity(1)
    assert replacement[0] != elastic[0] and replacement[1] != elastic[1]
    assert replacement[0] != renewed[0] and replacement[1] != renewed[1]
    assert admitted_uid(1) == renewed[0].encode() and not ready(1)
    expect(4, "pending|1|claimed")

    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler-replacement", *scaler]))
    until(lambda: ready(1))
    standby(1, second_marker)
    assert identity(1) == replacement
    assert get("deployment/" + names[1])["metadata"]["labels"][revision] != old_revision
    expect(4, "pending|1|claimed")
    kube2.wait_for_open_port(port, addr=services[1], timeout=timeout)
    rejected = kube2.fail(shlex.join([tools["scheduler"], "execute-realizations", queue_file, "--once"])
                          + " 2>&1", timeout=timeout)
    assert "worker could not recover realization binding" in rejected, rejected
    kube2.succeed(f"sleep {grace+3}; systemctl is-active --quiet scaler-replacement")
    # A live process alone could be failing every query. Check a fresh
    # successful observation without running two writers for the fleet.
    kube2.succeed("systemctl stop scaler-replacement")
    turns = kube2.succeed(shlex.join([*scaler, "--once"]), timeout=timeout)
    assert {"claimant": claimants[1], "name": names[1], "action": "running"} in [
        json.loads(line) for line in turns.splitlines()
    ], turns
    assert ready(1) and identity(1) == replacement
    assert identity(0) == baseline
    standby(1, second_marker)
    expect(3, "succeeded|0|retired-claimed")
    expect(4, "pending|1|claimed")
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "5"
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse", "renewed", "lost"]
    final = [get("service/" + name) for name in names]
    assert service_ids == [item["metadata"]["uid"] for item in final]
    assert services == [item["spec"]["clusterIP"] for item in final]
    assert deployments == [get("deployment/" + name)["metadata"]["uid"] for name in names]
