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


with subtest("Renewed pressure reactivates B and allows A to settle independently"):
    second_generation = standby(0, first_marker)
    assert second_generation > first_generation
    second_marker = f"active-{second_generation}"
    admit(3)
    until(lambda: ready(1))
    standby(1, second_marker)
    expect(3, "pending|1|")
    expect(0, "pending|1|claimed")
    assert kube3.succeed(f"cat {gates}/started").splitlines() == ["burst", "reuse"]
    renewed = identity(1)
    assert renewed[0] != elastic[0] and renewed[1] != elastic[1]
    launch(3)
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
    kube2.succeed("systemctl stop scaler")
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
