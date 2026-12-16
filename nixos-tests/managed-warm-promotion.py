"""Continue one managed Nix occurrence after a controlled database writer loss."""

import json
import re
import shlex
from datetime import timedelta

timeout = timedelta(seconds=30)
short = timedelta(seconds=8)
pg = settings["pg"]
stock = settings["stock"]
nix_store, profile = stock["nixStore"], stock["profile"]
assert isinstance(nix_store, str) and isinstance(profile, str)
state = stock["directory"]
client_unit = "managed-warm-promotion-client.service"
runuser = [settings["runuser"], "-u", "postgres", "--"]
psql = [f"{pg}/psql", "-XqAtw", "-v", "ON_ERROR_STOP=1"]


def admin_command(statement):
    return shlex.join(runuser + psql + ["-d", settings["database"], "-c", statement])


def admin(node, statement, deadline=short):
    return node.succeed(admin_command(statement), timeout=deadline).strip()


def wait_query(node, statement):
    node.wait_until_succeeds(f'test "$({admin_command(statement)})" = t', timeout=timeout)


def cutoff():
    position = admin(primary, "SELECT pg_current_wal_flush_lsn()")
    assert re.fullmatch(r"[0-9A-F]+/[0-9A-F]+", position), position
    return position


def assignment(node):
    return json.loads(admin(node, """
        SELECT json_build_object(
          'history', encode(uuid_send(p.lineage), 'hex'), 'pool', encode(p.binding, 'hex'),
          'request', g.request_id::text, 'generation', g.generation::text, 'operation', g.operation::text,
          'claimant', g.claimant::text, 'expected', g.expected, 'descriptor', encode(g.descriptor, 'hex'),
          'assignment', g.assignment::text, 'charges', s.charges, 'held', s.held, 'status', r.state,
          'receipt', encode(r.success_reference, 'hex'), 'admitted', convert_from(w.instance, 'UTF8'),
          'launch', CASE WHEN l.assignment IS NOT NULL THEN json_build_object(
            'actor', convert_from(l.instance, 'UTF8'), 'state', l.state,
            'boundary', encode(l.boundary, 'hex'), 'occurrence', encode(l.occurrence, 'hex'),
            'quiet', encode(l.quiet_evidence, 'hex')) END)
        FROM hydra_resource_reserved.pool p, hydra_resource_reserved.recoverable_grants g
        JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation)
        JOIN hydra_resource_reserved.recoverable_requests r USING (request_id, generation)
        JOIN hydra_resource_reserved.warm_workers w ON w.claimant = g.claimant
        LEFT JOIN hydra_resource_reserved.launches l USING (request_id, generation, assignment)
        WHERE p.singleton AND r.winning_operation = g.operation
    """))


def await_client(condition):
    worker.wait_until_succeeds(f"{condition} || systemctl is-failed --quiet {client_unit}", timeout=timeout)
    worker.succeed(condition, timeout=short)


def checkpoint(phase):
    flag = f"{state}/{phase}"
    await_client(f"test -s {flag}.ready")
    actor, executor, build = worker.succeed(f"cat {flag}.ready", timeout=short).splitlines()
    assert re.fullmatch(r"[0-9a-f]{32}", actor), actor
    return flag, actor, executor, build


def instance(unit):
    return worker.succeed(f"systemctl show -p InvocationID --value {shlex.quote(unit)}", timeout=short).strip()


def release_checkpoint(flag):
    worker.succeed(f"touch {shlex.quote(flag + '.checked')}", timeout=short)


start_all()

with subtest("Prepare a synchronous standby and the independent worker boundary"):
    primary.wait_for_unit("postgresql-setup.service", timeout=timeout)
    replica.wait_until_succeeds(f"{pg}/pg_isready -h primary -t 2", timeout=timeout)
    replica.succeed(shlex.join([
        settings["install"], "-d", "-o", "postgres", "-g", "postgres", "-m", "0700", settings["replicaData"],
    ]), timeout=timeout)
    replica.succeed(shlex.join([
        *runuser, f"{pg}/pg_basebackup", "--pgdata", settings["replicaData"], "--wal-method=stream",
        "--checkpoint=fast", "--write-recovery-conf", "--no-password", "--dbname",
        f"host=primary user={settings['replicationUser']} application_name={settings['standbyName']} connect_timeout=5",
    ]), timeout=timeout)
    replica.succeed("systemctl start postgresql.target", timeout=timeout)
    replica.wait_for_unit("postgresql-setup.service", timeout=timeout)
    assert admin(replica, "SELECT pg_is_in_recovery()") == "t"
    cluster = admin(primary, "SELECT system_identifier FROM pg_control_system()")
    timeline = admin(primary, "SELECT timeline_id FROM pg_control_checkpoint()")
    assert cluster.isdecimal() and timeline.isdecimal()
    assert admin(replica, "SELECT system_identifier FROM pg_control_system()") == cluster
    primary.succeed(shlex.join(runuser + psql + ["-d", "postgres", "-c",
        f"ALTER SYSTEM SET synchronous_standby_names TO 'FIRST 1 ({settings['standbyName']})'",
    ]), timeout=short)
    assert admin(primary, "SELECT pg_reload_conf()") == "t"
    wait_query(primary, "SELECT EXISTS (SELECT FROM pg_stat_replication WHERE sync_state = 'sync' AND state = 'streaming')")
    worker.succeed(f"systemctl start {settings['prepareUnit']}", timeout=short)
    drv = worker.succeed(shlex.join([settings["instantiate"], "--store", "local", settings["job"]]), timeout=timeout).strip()
    out = worker.succeed(shlex.join([nix_store, "--store", "local", "--query", "--outputs", drv]), timeout=short).strip()
    config_file = f"{state}/stock.json"
    config = stock | {"connectHost": "127.0.0.1", "derivation": drv, "output": out}
    worker.succeed(shlex.join(["printf", "%s", json.dumps(config)]) + " > " + shlex.quote(config_file), timeout=short)
    worker.succeed(shlex.join([settings["systemdRun"], "--unit", client_unit, "--remain-after-exit",
                               "--property=Type=exec", settings["client"], config_file]), timeout=short)

try:
    with subtest("Withhold replay of the exact committed Start claim"):
        pending, actor, executor, build = checkpoint("pending")
        assert instance(stock["unit"]) == actor
        prior = assignment(primary)
        worker_config = json.loads(worker.succeed(f"cat {state}/worker.json", timeout=short))
        assert prior["history"] == worker_config["history"]
        assert prior["held"] and prior["status"] == "pending" and prior["receipt"] is None
        assert (prior["request"], prior["generation"], prior["operation"], prior["claimant"], prior["assignment"]) == (
            "9223372036854775808", "1", "3", "19", "0",
        )
        assert prior["admitted"] == actor and prior["launch"] is None and prior["charges"] == [1]
        wait_query(replica, f"SELECT pg_last_wal_replay_lsn() >= '{cutoff()}'::pg_lsn")
        assert assignment(replica) == prior
        admin(replica, "SELECT pg_wal_replay_pause()")
        wait_query(replica, "SELECT pg_get_wal_replay_pause_state() = 'paused'")
        release_checkpoint(pending)

        claimed, same_actor, same_executor, same_build = checkpoint("claimed")
        assert (same_actor, same_executor, same_build) == (actor, executor, build)
        original = assignment(primary)
        launch = original["launch"]
        assert launch["state"] == "claimed" and launch["actor"] == actor and launch["quiet"] is None
        assert launch["boundary"] and launch["occurrence"]
        assert original == prior | {"launch": launch}
        required = cutoff()
        wait_query(replica, f"SELECT pg_last_wal_receive_lsn() >= '{required}'::pg_lsn "
                   f"AND pg_last_wal_replay_lsn() < '{required}'::pg_lsn")
        assert assignment(replica) == prior

    with subtest("Stop the former writer and refuse a candidate missing the consumption"):
        primary.crash()
        worker.fail(f"{pg}/pg_isready -h primary -t 2", timeout=short)
        worker.fail(f"PGSERVICEFILE={shlex.quote(profile)} "
                    + shlex.join(psql + ["-d", "service=fixture", "-c", "SELECT 1"]), timeout=short)
        guarded_promotion = f"""
            SELECT CASE WHEN pg_is_in_recovery()
              AND (SELECT system_identifier FROM pg_control_system()) = {cluster}
              AND (SELECT timeline_id FROM pg_control_checkpoint()) = {timeline}
              AND current_setting('recovery_target_timeline') = 'current'
              AND pg_last_wal_replay_lsn() >= '{required}'::pg_lsn
            THEN pg_promote(true, 10) ELSE false END
        """
        assert admin(replica, "SHOW recovery_target_timeline") == "current"
        assert admin(replica, guarded_promotion) == "f"
        assert admin(replica, "SELECT pg_is_in_recovery()") == "t" and assignment(replica) == prior
        assert instance(stock["unit"]) == actor

    with subtest("Apply the exact launch, promote and continue the original local action"):
        admin(replica, "SELECT pg_wal_replay_resume()")
        wait_query(replica, f"SELECT pg_last_wal_replay_lsn() >= '{required}'::pg_lsn")
        assert assignment(replica) == original
        assert admin(replica, guarded_promotion, deadline=timeout) == "t"
        assert admin(replica, "SELECT pg_is_in_recovery()") == "f" and assignment(replica) == original
        release_checkpoint(claimed)
        await_client(f'test "$(systemctl show -p SubState --value {client_unit})" = exited')
        final = assignment(replica)
        assert final["admitted"] != actor and re.fullmatch(r"[0-9a-f]{32}", final["admitted"])
        assert final["status"] == "succeeded" and final["receipt"] and not final["held"]
        assert final["launch"]["state"] == "retired-claimed" and final["launch"]["quiet"]
        assert final == original | {
            "admitted": final["admitted"], "held": False, "status": "succeeded", "receipt": final["receipt"],
            "launch": launch | {"state": "retired-claimed", "quiet": final["launch"]["quiet"]},
        }
        worker.succeed(f"test \"$(systemctl show -p ExecMainStatus --value {client_unit})\" = 0", timeout=short)
finally:
    print(worker.succeed(f"journalctl --no-pager -u {client_unit} -u {stock['unit']} -n 80", timeout=short))
