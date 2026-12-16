with subtest("Confirm both replicas applied the exact publication before losing the writer"):
    worker.succeed(f"systemd-run --unit=stale-session {session} {addresses[leader]}")
    worker.wait_until_succeeds("test -f /run/session-ready")
    until(leader, "EXISTS (SELECT FROM pg_stat_activity WHERE application_name='hydra_stale' "
                  "AND state='idle in transaction')")
    cluster = query(leader, identity)
    timeline = int(query(leader, "SELECT timeline_id FROM pg_control_checkpoint()"))
    cut = query(leader, "SELECT pg_current_wal_flush_lsn()")
    for name in (synced, other):
        until(name, f"pg_is_in_recovery() AND pg_last_wal_replay_lsn() >= '{cut}'")
        assert query(name, identity) == cluster and snapshot(name, 1) == saved
        dbs[name].wait_until_succeeds(check_replay, timeout=timeout)
    dbs[leader].succeed("touch /var/lib/original-writer && sync")
    assert db1.succeed(sync_member).strip() == synced
    assert query(leader, "SELECT " + sync_sql) == "t" and one(dbs, "sync") == synced

with subtest("Crash only the writer, reject a stale commit and replay the original browser POST"):
    started = time.monotonic()
    dbs[leader].crash()
    worker.succeed("touch /run/commit")
    # Both fixed clients must fail closed while no primary is eligible.
    for node in (controller, worker):
        node.fail(f"PGSERVICEFILE={tools['services']} {psql} -XAtqw service=writer -c 'SELECT 1'")
    worker.wait_until_succeeds("test -f /run/session-rejected", timeout=timeout)
    worker.fail("test -e /run/unexpected-commit")
    dbs[synced].wait_until_succeeds(api(synced, "primary"), timeout=timeout)
    until(synced, "NOT pg_is_in_recovery()")
    assert one([synced, other], "primary") == synced
    dbs[synced].succeed("journalctl -u patroni | grep -F 'activated with'")
    dbs[synced].succeed("journalctl -u patroni | grep -F 'pre_promote script' | grep -F 'exited with 0'")
    assert query(synced, identity) == cluster
    new_timeline = query(synced, "SELECT left(pg_walfile_name(pg_current_wal_insert_lsn()), 8)")
    assert int(new_timeline, 16) == timeline + 1
    history = query(synced, f"SELECT pg_read_file('pg_wal/{new_timeline}.history')")
    parent, fork, *_ = history.splitlines()[-1].split()
    assert int(parent) == timeline
    until(synced, f"'{fork}'::pg_lsn >= '{cut}'::pg_lsn AND pg_current_wal_flush_lsn() >= '{cut}'")
    assert query(synced, "SELECT to_regclass('public.uncommitted') IS NULL") == "t"
    until(synced, f"EXISTS (SELECT{streaming} AND sync_state='sync' AND application_name='{other}')")
    clients(synced)
    assert snapshot(synced, 1) == saved and live() == lifetimes
    signal("retry")
    assert response("retried") == registration["runId"]
    print(f"Patroni {leader} -> {synced}, cut {cut}, fork {fork}, "
          f"original form replayed as {registration['runId']} after {time.monotonic() - started:.2f}s")
    assert check(saved, "original", token, registration) == first
    assert snapshot(synced, 1) == saved

with subtest("The same browser submits distinct cold work before the former writer returns"):
    cold("fresh")
    signal("submit-fresh")
    new_token, invocation = response("accepted")
    assert new_token != token and invocation != registration["runId"]
    fresh = receipt("fresh", new_token)
    assert fresh["runId"] == invocation
    complete = settled(synced, "fresh", 2)
    assert all(old[0] in group for old, group in zip(saved, complete, strict=True))
    second = check(complete, "fresh", new_token, fresh)
    assert second[0] != first[0] and live() == lifetimes
    print(f"Fresh invocation {invocation}, request {second[0]}, verified {artifacts['fresh'][2]} "
          f"after {time.monotonic() - started:.2f}s")

with subtest("Both received closures survive GC and the original writer rejoins read-only"):
    store = [nix_store, "--store", destination]
    controller.succeed(shlex.join(store + ["--gc"]))
    for label, evidence in [("original", first), ("fresh", second)]:
        _, dependency, output = artifacts[label]
        pin = f"{roots}/native-publication-81-{evidence[0]}-0-0.root-0"
        controller.succeed(shlex.join(store + ["--verify-path", output, dependency]))
        assert controller.succeed(shlex.join(store + ["--query", "--roots", output])).splitlines() == [
            f"{pin} -> {output}"
        ]
    dbs[leader].start()
    dbs[leader].wait_until_succeeds(api(leader, "replica"), timeout=timeout)
    dbs[leader].succeed("test -e /var/lib/original-writer")
    until(leader, "pg_is_in_recovery() AND current_setting('transaction_read_only')='on'")
    final_cut = query(synced, "SELECT pg_current_wal_flush_lsn()")
    until(leader, f"pg_last_wal_replay_lsn() >= '{final_cut}'")
    assert query(leader, identity) == cluster and snapshot(leader, 2) == complete
    assert one(dbs, "primary") == synced
    status, error = worker.execute(
        f"{psql} -Xqw -h {addresses[leader]} -U hydra_registry -d hydra_registry "
        "-v ON_ERROR_STOP=1 -v VERBOSITY=verbose -c 'CREATE TABLE public.stale(n int)' 2>&1"
    )
    assert status and "25006" in error, error
    assert query(leader, "SELECT to_regclass('public.stale') IS NULL") == "t"
    clients(synced)
    signal("rejoined")
    assert response("replayed") == [registration["runId"], invocation]
    assert check(complete, "original", token, registration) == first
    assert check(complete, "fresh", new_token, fresh) == second
    assert snapshot(synced, 2) == complete and live() == lifetimes
