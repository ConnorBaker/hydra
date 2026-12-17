with subtest("Two committed reservations wake a pool with no baseline worker"):
    assert all(cold(i) for i in range(len(names)))
    admit(0)
    admit(1)
    assert all(cold(i) for i in range(len(names)))
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "0"
    queue_host.succeed(shlex.join(["systemd-run", "--unit=scaler", *scaler]))
    until(lambda: all(ready(i) for i in range(len(names))))
    launch(0)
    launch(1)
    expect(0, "pending|1|claimed")
    expect(1, "pending|1|claimed")

with subtest("Both workers settle their outputs and return to zero"):
    finish(0)
    finish(1)
    until(lambda: all(cold(i) for i in range(len(names))))
    assert sql("SELECT count(*),sum(slot_held) FROM hydra_resource_reserved_grants") == "2|0"
    assert deployments == [get("deployment/" + name)["metadata"]["uid"] for name in names]
    assert service_ids == [get("service/" + name)["metadata"]["uid"] for name in names]
