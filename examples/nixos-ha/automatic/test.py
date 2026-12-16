import shlex
import time
from datetime import timedelta

dbs = {"db1": db1, "db2": db2, "db3": db3}
timeout = timedelta(seconds=180)


def api(name, path):
    return f"curl -fsS --max-time 3 http://{addresses[name]}:8008/{path} >/dev/null"


def sql(statement):
    return shlex.join([
        "runuser", "-u", "patroni", "--", "psql", "-XAtqw", "-h", "/var/lib/patroni",
        "-d", "hydra_registry", "-U", "postgres", "-v", "ON_ERROR_STOP=1", "-c", statement,
    ])


def query(name, statement):
    return dbs[name].succeed(sql(statement)).strip()


def until(name, condition):
    dbs[name].wait_until_succeeds(f'test "$({sql("SELECT " + condition)})" = t', timeout=timeout)


def one(names, path):
    found = [name for name in names if dbs[name].execute(api(name, path))[0] == 0]
    assert len(found) == 1, (path, found)
    return found[0]


rows = "SELECT row_to_json(r) FROM hydra_jobset_run_registry.runs r ORDER BY invocation"
identity = "SELECT system_identifier FROM pg_control_system()"
streaming = " FROM pg_stat_replication WHERE state='streaming'"
check_replay = f"runuser -u patroni -- {hook}"
start_all()

with subtest("Three voters, one leader and one synchronous candidate"):
    for name, node in dbs.items():
        node.wait_for_unit("etcd.service")
        node.wait_for_unit("patroni.service")
        node.wait_until_succeeds(api(name, "health"), timeout=timeout)
    sync_member = "patronictl list hydra-registry -f json | jq -er " + shlex.quote(
        'map(select(.Role == "Sync Standby")) | select(length == 1 and .[0].State == "streaming") | .[0].Member'
    )
    synced = db1.wait_until_succeeds(sync_member, timeout=timeout).strip()
    leader = one(dbs, "primary")
    assert synced in dbs and synced != leader, (leader, synced)
    other, = set(dbs) - {leader, synced}
    until(leader, f"(SELECT count(*){streaming}) = 2")
    until(leader, "NOT pg_is_in_recovery()")
    sync_sql = f"EXISTS (SELECT{streaming} AND sync_state='sync' AND application_name='{synced}')"
    until(leader, sync_sql)
    # /sync uses the replica's cached DCS state, refreshed on its own HA cycle.
    dbs[synced].wait_until_succeeds(api(synced, "sync"), timeout=timeout)
    assert one(dbs, "sync") == synced
    dbs[leader].succeed("journalctl -u patroni | grep -F 'activated with'")
    first.wait_until_succeeds(owns, timeout=timeout)
    second.wait_until_fails(owns, timeout=timeout)
    caller.wait_until_succeeds(f"{rpc} ready original", timeout=timeout)
    caller.wait_until_succeeds(f"{witness} ready original", timeout=timeout)

with subtest("Refuse a paused receiver that has WAL it has not applied"):
    # Patroni resumes replay on a normal replica cycle. Stop only this replica's
    # supervisor briefly. PostgreSQL and the etcd voter must keep running.
    supervisor = int(dbs[other].succeed("systemctl show -p MainPID --value patroni.service"))
    assert supervisor > 1
    dbs[other].succeed(f"kill -STOP {supervisor}")
    try:
        dbs[other].succeed(sql("SELECT pg_wal_replay_pause()"))
        until(other, "pg_get_wal_replay_pause_state()='paused'")
        point = query(leader, "SELECT pg_create_restore_point('lag_control')")
        until(other, f"pg_last_wal_receive_lsn() >= '{point}' AND pg_last_wal_replay_lsn() < '{point}'")
        dbs[other].fail(check_replay)
        dbs[other].succeed(sql("SELECT pg_wal_replay_resume()"))
        until(other, f"pg_last_wal_replay_lsn() >= '{point}'")
        dbs[other].wait_until_succeeds(check_replay, timeout=timeout)
    finally:
        dbs[other].succeed(f"kill -CONT {supervisor}")
    dbs[other].wait_until_succeeds(api(other, "replica"), timeout=timeout)

with subtest("Retain the commit independently of its lost gRPC reply"):
    second.succeed(f"systemd-run --unit=stale-session {session} {addresses[leader]}")
    second.wait_until_succeeds("test -f /run/session-ready")
    until(leader, "EXISTS (SELECT FROM pg_stat_activity WHERE application_name='hydra_stale' "
                  "AND state='idle in transaction')")
    first.succeed("touch /run/hold-registration")
    caller.succeed(f"systemd-run --unit=register {rpc} lose original")
    first.wait_until_succeeds("test -s /run/hydra-registry/committed", timeout=timeout)
    first.succeed("rm /run/hold-registration")
    caller.succeed(f"{witness} save original")
    saved = query(leader, rows)
    assert saved and len(saved.splitlines()) == 1
    cluster = query(leader, identity)
    timeline = int(query(leader, "SELECT timeline_id FROM pg_control_checkpoint()"))
    cut = query(leader, "SELECT pg_current_wal_flush_lsn()")
    for name in (synced, other):
        until(name, f"pg_is_in_recovery() AND pg_last_wal_replay_lsn() >= '{cut}'")
        assert query(name, identity) == cluster and query(name, rows) == saved
        dbs[name].wait_until_succeeds(check_replay, timeout=timeout)
    caller.wait_until_succeeds("test -f /run/lost-reply", timeout=timeout)
    dbs[leader].succeed("touch /var/lib/original-writer && sync")
    assert db1.succeed(sync_member).strip() == synced
    assert query(leader, "SELECT " + sync_sql) == "t"
    assert one(dbs, "sync") == synced

with subtest("Crash only the writer and leave promotion to Patroni"):
    started = time.monotonic()
    dbs[leader].crash()
    second.succeed("touch /run/commit")
    caller.succeed(f"{witness} unavailable original")
    second.wait_until_succeeds("test -f /run/session-rejected", timeout=timeout)
    second.fail("test -e /run/unexpected-commit")
    dbs[synced].wait_until_succeeds(api(synced, "primary"), timeout=timeout)
    # Patroni can hold the leader lease before PostgreSQL finishes promotion.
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
    assert query(synced, rows) == saved
    assert query(synced, "SELECT to_regclass('public.uncommitted') IS NULL") == "t"
    until(synced, f"EXISTS (SELECT{streaming} AND sync_state='sync' AND application_name='{other}')")
    first.succeed(owns)
    caller.wait_until_succeeds(f"{rpc} replay original", timeout=timeout)
    print(f"Automatic promotion {leader} -> {synced}, protected cut {cut}, fork {fork}, "
          f"exact registry replay after {time.monotonic() - started:.2f}s")
    second.succeed(f"{rpc} save original")
    second.succeed(f"{rpc} fresh promoted")
    caller.succeed(f"{rpc} save promoted")
    complete = query(synced, rows)
    assert len(complete.splitlines()) == 2 and saved in complete.splitlines()

with subtest("The former writer returns with the same disk as a recovering replica"):
    dbs[leader].start()
    dbs[leader].wait_until_succeeds(api(leader, "replica"), timeout=timeout)
    dbs[leader].succeed("test -e /var/lib/original-writer")
    until(leader, "pg_is_in_recovery() AND current_setting('transaction_read_only')='on'")
    final_cut = query(synced, "SELECT pg_current_wal_flush_lsn()")
    until(leader, f"pg_last_wal_replay_lsn() >= '{final_cut}'")
    assert query(leader, identity) == cluster and query(leader, rows) == complete
    assert one(dbs, "primary") == synced
    status, error = second.execute(
        f"{psql} -Xqw -h {addresses[leader]} -U hydra_registry -d hydra_registry "
        "-v ON_ERROR_STOP=1 -v VERBOSITY=verbose -c 'CREATE TABLE public.stale(n int)' 2>&1"
    )
    assert status and "25006" in error, error
    assert query(leader, "SELECT to_regclass('public.stale') IS NULL") == "t"
    for key in ("original", "promoted"):
        caller.succeed(f"{rpc} replay {key}")
