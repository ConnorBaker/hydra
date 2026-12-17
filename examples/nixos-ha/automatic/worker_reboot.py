# Only the builder goes down. Keep both the original browser process on
# the evaluator and the receiving store on the live controller.
store = [nix_store, "--store", destination]
schema = "hydra_reserved_evidenced"


def survivors():
    assert one(dbs, "primary") == leader and one(dbs, "sync") == synced
    assert query(leader, "SELECT " + sync_sql) == "t"
    assert query(leader, f"SELECT count(*){streaming}") == "2"
    ids = []
    for host, units in [
        (controller, ["haproxy", "hydra-browser", "listener", "hydra-reconciler"]),
        (evaluator, ["evaluator", "nix-serve"]),
        *((db, ["patroni", "etcd"]) for db in dbs.values()),
    ]:
        ids.append(host.succeed("cat /proc/sys/kernel/random/boot_id"))
        for unit in units:
            uid = host.succeed(f"systemctl is-active --quiet {unit} && systemctl show -P InvocationID {unit}")
            assert len(uid.strip()) == 32
            ids.append(uid)
    for name in dbs:
        ids.append(query(name, "SELECT system_identifier, timeline_id, pg_postmaster_start_time(), pg_is_in_recovery() "
                         "FROM pg_control_system(), pg_control_checkpoint()"))
    return ids


def retained(label, evidence):
    _, dependency, output = artifacts[label]
    key = f"native-publication-81-{evidence[0]}-0-0"
    pin = f"{roots}/{key}.root-0"
    assert json.loads(controller.succeed(f"cat {roots}/{key}.json")) == evidence[3]
    assert controller.succeed(f"stat -c %i {pin}") == evidence[4]
    assert closure(controller, destination, output) == evidence[2]
    controller.succeed(shlex.join(store + ["--verify-path", output, dependency]))
    assert controller.succeed(shlex.join(store + ["--query", "--roots", output])).splitlines() == [
        f"{pin} -> {output}"
    ]
    assert controller.succeed(f"cat {state}/receiver{output}") == f"{label} with {dependency}\n"
    assert controller.succeed(f"cat {state}/receiver{dependency}") == label
    assert invalid(controller, output) == invalid(evaluator, output) == {output}


def joined(records, request):
    grant, = [row for row in records[5] if row["request_id"] == request]
    launch, = [row for row in records[7] if row["request_id"] == request]
    occurrence = f"{request}-0-0"
    assert blob(launch["boundary"]).decode() == scope and blob(launch["occurrence"]).decode() == occurrence
    prefix = f"{boundary}/{occurrence}"
    decision = worker.succeed(f"cat {prefix}.decision")
    assert json.loads(decision) == dict(
        request=str(request), generation="0", assignment="0", operation="0", claimant=str(grant["claimant"]),
        descriptor=blob(grant["descriptor"]).decode(), decision="admitted-bound-join")
    quiet = json.loads(worker.succeed(f"cat {prefix}.quiescence"))
    assert quiet["version"] == 2 and quiet["scope"] == scope and quiet["admission"] == decision
    link, = [row for row in records[9] if row["request_id"] == request]
    native = json.loads(blob(link["native_result"]))["result"]
    result, = json.loads(json.loads(quiet["result"])["report"])
    assert result["drvPath"] == native["derivationPath"] and result["outputs"] == {"out": native["path"]}
    return worker.succeed(f"sha256sum {state}/worker.json {state}/cache.key {boundary}/boundary.json "
                          f"{boundary}/ledger.json {prefix}.decision {prefix}.quiescence")


def fresh_absent():
    cold("fresh")
    for path in artifacts["fresh"]:
        worker.succeed(f"test ! -e {path} && test ! -L {path}")


with subtest("Power off the settled worker with its original execution and signing state"):
    cut = query(leader, "SELECT pg_current_wal_flush_lsn()")
    for name in (synced, other):
        until(name, f"pg_is_in_recovery() AND pg_last_wal_replay_lsn() >= '{cut}'")
        assert snapshot(name, 1) == saved
    unchanged = survivors()
    form_id = evaluator.succeed("systemctl show -P InvocationID forms").strip()
    assert len(form_id) == 32 and live() == lifetimes
    worker_ip = address("worker")
    rpc = f"timeout 5 bash -c 'exec 3<>/dev/tcp/{worker_ip}/20070'"
    cache = shlex.join(curl + [origin + "/" + narinfo(artifacts["original"][2])])
    controller.succeed(rpc, cache)
    scope = worker.succeed(f"cat {boundary}/boundary.json")
    lineage = query(leader, f"SELECT encode(uuid_send(lineage), 'hex') FROM {schema}.slot_pool")
    assert json.loads(worker.succeed(f"cat {boundary}/ledger.json")) == [scope, [schema, lineage]]
    files = joined(saved, first[0])
    public_trust = worker.succeed("cat /run/retained-trust.conf")
    fresh_absent()
    worker.succeed("sync")
    started = time.monotonic()
    worker.crash()
    assert not worker.booted and worker.process is not None and worker.process.poll() is not None


with subtest("Replay the lost redirect and verify the collected receiver while the worker is off"):
    # Do not call check(), clients() or live() here. A guest command can boot the worker.
    controller.fail(rpc, cache)
    controller.succeed(shlex.join(store + ["--gc"]))
    retained("original", first)
    signal("retry")
    assert response("retried") == registration["runId"]
    assert receipt("original", token) == registration
    latest = json.loads(evaluator.succeed(detail("original")))["latest"]
    assert latest["id"] == registration["runId"] and latest["status"] == "succeeded"
    assert latest["builds"] == [first[5]]
    assert snapshot(leader, 1) == saved and survivors() == unchanged
    assert not worker.booted and worker.process is not None and worker.process.poll() is not None
    print(f"Retained run {registration['runId']} verified offline after {time.monotonic() - started:.2f}s")


with subtest("Reopen the original worker at the same address without reinitializing the boundary"):
    worker.start()
    worker.wait_for_unit("multi-user.target", timeout=timeout)
    worker.wait_for_unit("nix-daemon.socket", timeout=timeout)
    assert address("worker") == worker_ip and joined(saved, first[0]) == files
    worker.succeed(shlex.join(["printf", "%s", public_trust]) + " > /run/retained-trust.conf")
    assert worker.succeed("cat /run/retained-trust.conf") == public_trust
    clients(leader)
    worker.succeed("systemctl start nix-serve worker")
    controller.wait_until_succeeds(cache, timeout=timeout)
    controller.wait_until_succeeds(rpc, timeout=timeout)
    restarted = live()
    assert all(a != b for a, b in zip(lifetimes[5:9], restarted[5:9], strict=True))
    assert survivors() == unchanged and snapshot(leader, 1) == saved
    assert check(saved, "original", token, registration) == first
    fresh_absent()


with subtest("Build the disjoint cold revision and recover both receipts after receiver collection"):
    signal("submit-fresh")
    new_token, invocation = response("accepted")
    assert new_token != token and invocation != registration["runId"]
    fresh = receipt("fresh", new_token)
    assert fresh["runId"] == invocation
    complete = settled(leader, "fresh", 2)
    assert all(old[0] in group for old, group in zip(saved, complete, strict=True))
    second = check(complete, "fresh", new_token, fresh)
    assert second[0] != first[0]
    joined(complete, second[0])
    assert joined(complete, first[0]) == files
    controller.succeed(shlex.join(store + ["--gc"]))
    retained("original", first)
    retained("fresh", second)
    assert evaluator.succeed("systemctl show -P InvocationID forms").strip() == form_id
    signal("rejoined")
    assert response("replayed") == [registration["runId"], invocation]
    assert check(complete, "original", token, registration) == first
    assert check(complete, "fresh", new_token, fresh) == second
    assert snapshot(leader, 2) == complete and survivors() == unchanged and live() == restarted
    print(f"Fresh request {second[0]} and both replays verified after {time.monotonic() - started:.2f}s")
