

# The worker and its clients keep their original libpq routes. Only the test
# driver's direct inspection changes node after confirmed promotion.
import ipaddress
import re

managed_primary = writer
promotion_evidence = {}


def inspect_history(node, statement, database="managed"):
    args = [tools["runuser"], "-u", "postgres", "--", tools["psql"], "-XqAtw",
            "-v", "ON_ERROR_STOP=1", "-d", database, "-c", statement]
    return node.succeed("cd / && " + shlex.join(args), timeout=timeout).strip()


def managed_sql(query):
    return inspect_history(managed_primary, query)


def managed_route(profile):
    return shlex.join(["env", "PGSERVICEFILE=" + tools["services"], tools["psql"], "-XqAtw",
                       "-v", "ON_ERROR_STOP=1", "-d", "service=" + profile, "-c",
                       "SELECT host(inet_server_addr()),pg_is_in_recovery(),current_user,"
                       "current_setting('transaction_read_only')"])


def check_profiles(primary):
    addresses = tools["primaryAddresses"][primary]
    for profile, state in (("managed", "f|managed|off"), ("managed_ro", "f|reader|on")):
        actual = kube1.succeed(managed_route(profile)).strip()
        expected = {f"{ipaddress.ip_address(address)}|{state}" for address in addresses}
        assert actual in expected, (profile, primary, expected, actual)


def before_provision():
    with subtest("Stream the managed realization database before installing its protected fleet"):
        writer.start()
        replica.start()
        writer.wait_for_unit("postgresql-setup.service", timeout=timeout)
        managed_sql("ALTER ROLE reader SET default_transaction_read_only=on")
        replica.wait_until_succeeds(f"{tools['pg']}/pg_isready -q -h writer -t 2", timeout=timeout)
        replica.succeed(shlex.join(["install", "-d", "-o", "postgres", "-g", "postgres", "-m", "0700",
                                    tools["dataDir"]]), timeout=timeout)
        replica.succeed("cd / && " + shlex.join([
            tools["runuser"], "-u", "postgres", "--", tools["pg"] + "/pg_basebackup",
            "--pgdata", tools["dataDir"], "--wal-method=stream", "--checkpoint=fast",
            "--write-recovery-conf", "--no-password", "--dbname",
            "host=writer user=managed_replication application_name=managed_standby connect_timeout=5",
        ]), timeout=timeout)
        replica.succeed("systemctl start postgresql.target", timeout=timeout)
        replica.wait_for_unit("postgresql-setup.service", timeout=timeout)
        assert inspect_history(replica, "SELECT pg_is_in_recovery()") == "t"
        cluster_id = managed_sql("SELECT system_identifier FROM pg_control_system()")
        assert cluster_id.isdecimal()
        assert inspect_history(replica, "SELECT system_identifier FROM pg_control_system()") == cluster_id
        promotion_evidence["cluster"] = cluster_id
        managed_sql("ALTER SYSTEM SET synchronous_standby_names TO 'FIRST 1 (managed_standby)'")
        assert managed_sql("SELECT pg_reload_conf()") == "t"
        retry(lambda _: synchronous(), timeout=timeout)
        check_profiles("writer")


def synchronous():
    return managed_sql("""
        SELECT EXISTS (SELECT FROM pg_stat_replication WHERE application_name = 'managed_standby'
                        AND sync_state = 'sync' AND state = 'streaming')
    """) == "t"


def committed_build(node):
    # Physical row versions expose even a delete/reinsert with identical values.
    return json.loads(inspect_history(node, """
        SELECT json_build_array(b,g,s,r,l,f,w,d,c,h,g.xmin,s.xmin,l.xmin,w.xmin,d.xmin)
          FROM hydra_realization_registration.bindings b
          JOIN hydra_resource_reserved.recoverable_grants g USING (request_id)
          JOIN hydra_resource_reserved.slot_grants s USING (request_id,generation,operation)
          JOIN hydra_resource_reserved.recoverable_requests r USING (request_id,generation)
          JOIN hydra_resource_reserved.launches l USING (request_id,generation,assignment)
          JOIN hydra_resource_reserved.warm_workers w ON w.claimant=g.claimant AND w.instance=l.instance
          JOIN hydra_executor_directory.roles d ON d.claimant=g.claimant AND d.worker=l.instance
          CROSS JOIN hydra_resource_reserved.warm_fleet f
          CROSS JOIN hydra_resource_reserved.registration_cursor c
          CROSS JOIN hydra_resource_reserved.held_cursor h
         WHERE r.winning_operation=g.operation AND s.held AND l.state='claimed'
           AND l.quiet_evidence IS NULL AND NOT d.draining AND octet_length(d.journal)=0
    """))


def local_build():
    live_pod, = pods()
    status, = live_pod["status"]["containerStatuses"]
    assert status["ready"] and status["restartCount"] == 0 and "deletionTimestamp" not in live_pod["metadata"]
    assert status["containerID"] and status["state"]["running"]["startedAt"]
    assert live_pod["metadata"]["uid"] == actor and desired() == 1
    assert pod_exec(pod, tools["gate"]).strip() == fifo
    # Pin the sandbox process and FIFO as well as the worker's decision.
    root = fifo.split("/root/")[0]
    started = pod_exec(pod, "/bin/cat", root + "/stat").rsplit(")", 1)[1].split()[19]
    occurrence = "-".join(str(grant[k]) for k in ("request", "generation", "assignment"))
    directory = "/execution/pod-" + actor + "/"
    decision = directory + occurrence + ".decision"
    records = pod_exec(pod, "/bin/stat", "-Lc", "%d:%i", fifo, decision)
    data = pod_exec(pod, "/bin/cat", decision)
    assert json.loads(data) == {k: str(grant[k]) for k in (
        "request", "generation", "assignment", "operation", "claimant", "descriptor"
    )} | {"decision": "admitted-bound-join"}
    scope = pod_exec(pod, "/bin/cat", directory + "boundary.json")
    assert managed_sql("""
        SELECT convert_from(boundary,'UTF8'),convert_from(occurrence,'UTF8')
          FROM hydra_resource_reserved.launches
    """) == f"{scope}|{occurrence}"
    return status["containerID"], status["state"]["running"]["startedAt"], started, records, data, scope


def unit_identity(role):
    unit_name = f"warm-jobset-{role}.service"
    run("systemctl", "is-active", "--quiet", unit_name)
    identity = run("systemctl", "show", unit_name, "-p", "InvocationID", "--value").strip()
    assert re.fullmatch(r"[0-9a-f]{32}", identity)
    return identity


def scaler_events(marker):
    history = run("journalctl", "-u", "warm-jobset-scaler.service", "-o", "cat", "--no-pager")
    return sum(marker in line for line in history.splitlines())


def during_build():
    global managed_primary
    with subtest("Fence the original writer after synchronous replay of the live Pod claim"):
        units = {role: unit_identity(role) for role in ("gateway", "scaler", "evaluator")}
        promotion_evidence["gateway"] = units["gateway"]
        observed = local_build()
        current = committed_build(writer)
        initial = fleet()
        assert initial["charged"] and initial["admitted"] == actor and synchronous()
        cutoff = managed_sql("SELECT pg_current_wal_flush_lsn()")
        assert re.fullmatch(r"[0-9A-F]+/[0-9A-F]+", cutoff)
        replayed = f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn"
        retry(lambda _: inspect_history(replica, replayed) == "t", timeout=timeout)
        assert committed_build(replica) == current
        error = f"hydra-managed-warm-scaler-postgres: warm-pool {worker}: {tools['psql']} exited with status "
        previous = scaler_events(error)
        writer.succeed("touch /var/lib/managed-writer-fenced && systemctl stop postgresql.target postgresql.service",
                       timeout=timeout)
        writer.succeed("systemctl start postgresql.service", timeout=timeout)
        assert writer.succeed("systemctl show postgresql.service -p ConditionResult --value").strip() == "no"
        writer.fail("systemctl is-active --quiet postgresql.service", timeout=timeout)
        kube1.fail(f"{tools['pg']}/pg_isready -q -h writer -t 2", timeout=timeout)
        for profile in ("managed", "managed_ro"):
            kube1.fail(managed_route(profile), timeout=timeout)
        retry(lambda _: scaler_events(error) > previous, timeout=timeout)
        assert inspect_history(replica, "SELECT pg_is_in_recovery()") == "t"
        assert inspect_history(replica, replayed) == "t" and committed_build(replica) == current
        assert pod_exec(pod, tools["gate"]).strip() == fifo
        assert journal_state() == open_attempt and evaluation_held() == "t"

    with subtest("Promote while the same stock build remains charged and replay at the live gateway"):
        running = scaler_events('"action":"running"')
        assert inspect_history(replica, "SELECT pg_promote(true, 20)") == "t"
        managed_primary = replica
        assert managed_sql("SELECT pg_is_in_recovery()") == "f"
        assert managed_sql("SELECT system_identifier FROM pg_control_system()") == promotion_evidence["cluster"]
        check_profiles("replica")
        retry(lambda _: scaler_events('"action":"running"') > running, timeout=timeout)
        assert fleet() == initial and serving(None)
        replay_trigger()
        pending_build, = read_run()["builds"]
        assert pending_build["status"] == "pending"
        assert trigger_row() == original_trigger and journal_state() == open_attempt
        assert managed_grant() == active and committed_build(replica) == current
        assert local_build() == observed and all(unit_identity(k) == value for k, value in units.items())
        print(f"Replayed through {cutoff} and promoted under live grant {grant['request']} for Pod {actor}")


def after_replay():
    with subtest("Both cold runs settled on the promoted history without reopening the previous writer"):
        writer.fail("systemctl is-active --quiet postgresql.service")
        check_profiles("replica")
        assert unit_identity("gateway") == promotion_evidence["gateway"]
        assert managed_sql("""
            SELECT count(*),count(DISTINCT instance),count(DISTINCT (boundary,occurrence))
              FROM hydra_resource_reserved.launches
             WHERE state='retired-claimed' AND convert_from(quiet_evidence,'UTF8')='whole-action-joined'
        """) == "2|2|2"
        assert managed_sql("SELECT count(*) FROM hydra_resource_reserved.launches") == "2"
        assert managed_sql("SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held") == "0"
