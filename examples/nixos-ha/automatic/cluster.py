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
