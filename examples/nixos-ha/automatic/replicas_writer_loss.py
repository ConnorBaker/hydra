import base64


def leader_key(expected):
    # Read from a surviving voter. Keep the full integer lease and revisions.
    raw = dbs[other].succeed(
        f"{etcdctl} --endpoints=http://{addresses[other]}:2379 --command-timeout=3s "
        "get /service/hydra-registry/leader --consistency=l --write-out=json"
    )
    data = json.loads(raw)
    record, = data["kvs"]
    assert base64.b64decode(record["value"]).decode() == expected, record
    assert int(record["lease"]) != 0 and int(record["create_revision"]) > 0, record
    assert int(record["mod_revision"]) >= int(record["create_revision"]), record
    return data["header"]["cluster_id"], record


def policies(name):
    relations = [
        "hydra_web_gateway.completion_mode", "hydra_web_gateway.evaluation_mode",
        "hydra_reserved_evaluation.slot_pool", f"{build_schema}.slot_pool",
        f"{build_schema}.worker_scope", f"{build_schema}.publication_policy",
    ]
    statement = "SELECT json_build_array(" + ", ".join(
        f"(SELECT row_to_json(t) FROM {relation} t)" for relation in relations
    ) + f", (SELECT count(*) FROM {build_schema}.publications))"
    *records, published = json.loads(query(name, statement))
    assert all(records) and published == 0
    assert records[3]["lineage"] == records[4]["lineage"]
    return records


def capture_writer():
    worker.succeed(f"systemd-run --unit=stale-session {session} {addresses[leader]}")
    worker.wait_until_succeeds("test -f /run/session-ready")
    until(leader, "EXISTS (SELECT FROM pg_stat_activity WHERE application_name='hydra_stale' "
                  "AND state='idle in transaction')")
    dbs[leader].succeed("touch /var/lib/original-writer && sync")
    cluster = query(leader, identity)
    timeline = int(query(leader, "SELECT timeline_id FROM pg_control_checkpoint()"))
    policy = policies(leader)
    for name in (synced, other):
        dbs[name].wait_until_succeeds(check_replay, timeout=timeout)
        assert query(name, identity) == cluster and policies(name) == policy
        assert query(name, "SELECT count(*) FROM public.releases") == "0"
    assert db1.succeed(sync_member).strip() == synced and one(dbs, "sync") == synced
    return dict(name=leader, node=dbs[leader], cluster=cluster, timeline=timeline,
                policy=policy, key=leader_key(leader))


def promote(prior, cut):
    # Avoid probing a powered-off VM through the driver, which can start it.
    former = dbs.pop(prior["name"])
    former.crash()
    assert not former.booted and former.process is not None and former.process.poll() is not None
    worker.succeed("touch /run/commit")
    second.wait_until_succeeds(owns, timeout=timeout)
    assert all(query(name, "SELECT pg_is_in_recovery()") == "t" for name in dbs)
    probe = shlex.join(curl + ["-o", "/dev/null", "-w", "%{http_code}", "-H", "Accept: application/json",
                               f"{browser}/jobset/demo/original"])
    evaluator.wait_until_succeeds(shlex.join(curl + ["-f", "-o", "/dev/null", f"{browser}/static/css/hydra.css"]),
                                  timeout=timeout)
    assert evaluator.succeed(probe).strip() == "502"
    second.succeed("journalctl -u haproxy -o cat | grep -F 'status=502 method=GET path=/jobset/demo/original'")
    for node in ([second, worker, evaluator] if managed_journal else [second, worker]):
        node.fail(f"PGSERVICEFILE={tools['services']} {tools['psql']} -XAtqw service=writer -c 'SELECT 1'")
    assert all(query(name, "SELECT pg_is_in_recovery()") == "t" for name in dbs)
    worker.wait_until_succeeds("test -f /run/session-rejected", timeout=timeout)
    worker.fail("test -e /run/unexpected-commit")

    dbs[synced].wait_until_succeeds(api(synced, "primary"), timeout=timeout)
    until(synced, "NOT pg_is_in_recovery()")
    assert one(dbs, "primary") == synced
    dbs[synced].succeed("journalctl -u patroni | grep -F 'activated with'")
    dbs[synced].succeed("journalctl -u patroni | grep -F 'pre_promote script' | grep -F 'exited with 0'")
    old_cluster, old = prior["key"]
    new_cluster, new = leader_key(synced)
    assert old_cluster == new_cluster and int(new["lease"]) != int(old["lease"])
    assert int(new["create_revision"]) > int(old["mod_revision"])
    assert query(synced, identity) == prior["cluster"]
    timeline = query(synced, "SELECT left(pg_walfile_name(pg_current_wal_insert_lsn()), 8)")
    assert int(timeline, 16) == prior["timeline"] + 1
    history = query(synced, f"SELECT pg_read_file('pg_wal/{timeline}.history')")
    parent, fork, *_ = history.splitlines()[-1].split()
    assert int(parent) == prior["timeline"]
    until(synced, f"'{fork}'::pg_lsn >= '{cut}'::pg_lsn AND pg_current_wal_flush_lsn() >= '{cut}'")
    assert query(synced, "SELECT to_regclass('public.uncommitted') IS NULL") == "t"
    new_sync = f"EXISTS (SELECT{streaming} AND sync_state='sync' AND application_name='{other}')"
    until(synced, new_sync)
    # Capture stable post-promotion identities before comparing lifetimes.
    until(synced, f"(SELECT timeline_id FROM pg_control_checkpoint()) = {int(timeline, 16)}")
    until(other, f"(SELECT received_tli FROM pg_stat_wal_receiver) = {int(timeline, 16)}")
    print(f"Patroni {prior['name']} -> {synced}, cut {cut}, fork {fork}, timeline {timeline}")
    return synced, new_sync


def recovered(before, prior):
    check_proxy(second, addresses["second"])
    check_proxy(worker, addresses["worker"])
    if managed_journal:
        check_proxy(evaluator, addresses["evaluator"])
    second.succeed(f"mkdir -m 700 {state}/after-promotion")
    observed_pending(second, grant, f"{state}/after-promotion")
    assert policies(leader) == prior["policy"] and held() == original
    after = surviving()
    assert before[:3] == after[:3]
    return after


def rejoin(prior):
    with subtest("Rejoin only the former writer after both forms and both results survive"):
        name, node = prior["name"], prior["node"]
        assert not first.booted and not node.booted
        assert policies(leader) == prior["policy"]
        releases = "SELECT json_agg(prior ORDER BY (prior->>'request_id')::numeric) FROM public.releases"
        history = json.loads(query(leader, releases))
        assert len(history) == 2 and charge in history
        final_cut = query(leader, "SELECT pg_current_wal_flush_lsn()")
        dbs[name] = node
        node.start()
        node.wait_until_succeeds(api(name, "replica"), timeout=timeout)
        node.succeed("test -e /var/lib/original-writer")
        until(name, "pg_is_in_recovery() AND current_setting('transaction_read_only')='on' "
                    f"AND pg_last_wal_replay_lsn() >= '{final_cut}'")
        assert query(name, identity) == prior["cluster"] and policies(name) == prior["policy"]
        assert json.loads(query(name, inventory)) == complete and json.loads(query(name, releases)) == history
        if managed_journal:
            assert reports(name) == reports()
            check_proxy(evaluator, addresses["evaluator"])
        assert query(name, "SELECT to_regclass('public.uncommitted') IS NULL") == "t"
        status, error = worker.execute(
            f"{tools['psql']} -Xqw -h {addresses[name]} -U hydra_registry -d hydra_registry "
            "-v ON_ERROR_STOP=1 -v VERBOSITY=verbose -c 'CREATE TABLE public.stale(n int)' 2>&1"
        )
        assert status and "25006" in error, error
        assert query(name, "SELECT to_regclass('public.stale') IS NULL") == "t"
        assert one(dbs, "primary") == leader
        check_proxy(second, addresses["second"])
        check_proxy(worker, addresses["worker"])
        assert verify(complete, "original", token, registration) == original_result
        assert verify(complete, "fresh", new_token, fresh) == fresh_result
        assert snapshot(2) == complete and not first.booted
        second.succeed(owns)
