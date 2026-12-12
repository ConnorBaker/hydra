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
