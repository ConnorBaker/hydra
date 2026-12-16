import base64
import json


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


def incarnation():
    return dbs[leader].succeed(
        "cat /proc/sys/kernel/random/boot_id && systemctl is-active patroni && "
        "systemctl show patroni -p InvocationID -p MainPID"
    )


def client_access(reachable):
    # Include the local voter. Peer voting and SQL traffic use different ports.
    for address in addresses.values():
        status, _ = dbs[leader].execute(f"curl -fsS --max-time 2 http://{address}:2379/health")
        # A peer's HTTP error is not evidence of a broken connection.
        assert status in ((0,) if reachable else (7, 56)), (address, status)


postmaster = "SELECT pg_postmaster_start_time()"


def read_only():
    assert query(leader, "SELECT pg_is_in_recovery() AND current_setting('transaction_read_only')='on'") == "t"
    assert query(leader, identity) == cluster and query(leader, rows) == saved
    status, error = second.execute(
        f"{psql} -Xqw -h {addresses[leader]} -U hydra_registry -d hydra_registry "
        "-v ON_ERROR_STOP=1 -v VERBOSITY=verbose -c 'BEGIN; CREATE TABLE public.stale(n int); ROLLBACK' 2>&1"
    )
    assert status and "25006" in error, error


def lose_contact():
    client_access(True)
    boot = incarnation()
    original_pg = query(leader, postmaster)
    original_key = leader_key(leader)
    print(f"Retained leader {leader} at revision {original_key[1]['mod_revision']}")
    assert query(leader, "SELECT NOT pg_is_in_recovery()") == "t"
    # Reject new and established DCS client traffic, even to the writer's own
    # address. No SQL, Patroni REST, etcd peer or ingress rule changes.
    dbs[leader].succeed(
        f"{nft} -f - <<'EOF'\n"
        "table inet registry_test {\n"
        " chain client {\n"
        "  type filter hook output priority -100; policy accept;\n"
        "  tcp dport 2379 counter reject with tcp reset\n"
        " }\n"
        "}\nEOF"
    )
    client_access(False)
    dbs[leader].wait_until_succeeds(
        "journalctl -u patroni | grep -F 'Demoting self (offline)'", timeout=timeout
    )
    until(leader, "pg_is_in_recovery()")
    assert query(leader, postmaster) != original_pg
    read_only()
    return boot, original_key


def check_exclusion(previous):
    # The old SQL session has now failed. Even after the direct SQL refusal
    # and transaction rejection the original leader key must be unchanged.
    boot, original_key = previous
    assert leader_key(leader) == original_key
    assert incarnation() == boot
    status = dbs[leader].succeed(
        f"curl -sS --max-time 3 -o /dev/null -w '%{{http_code}}' http://{addresses[leader]}:8008/primary"
    )
    assert status.strip() == "503", status
    print(f"Old writer {leader} demoted under its original lease after {time.monotonic() - started:.2f}s")


def restore_contact(previous):
    boot, (cluster_id, old_key) = previous
    current_cluster, current_key = leader_key(synced)
    assert current_cluster == cluster_id
    assert int(current_key["create_revision"]) > int(old_key["mod_revision"])
    assert current_key["lease"] != old_key["lease"]
    assert incarnation() == boot
    client_access(False)
    read_only()
    dbs[leader].succeed(f"{nft} delete table inet registry_test")
    client_access(True)
