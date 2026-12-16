"""Promote one registry writer while a separate direct evaluation stays charged."""

import shlex
from datetime import timedelta

deadline = timedelta(seconds=60)
root = "/var/lib/scoped"
ledger = root + "/ledger.sqlite"
journal = root + "/journal.sqlite"
source = root + "/jobs.nix"
producer = tools["producer"]
owner = tools["authority"]
ranges = [dict(authority=owner, first=51, last=60), dict(authority="peer", first=61, last=70)]
owners = [dict(project="demo", jobset="jobs", authority=owner),
          dict(project="tools", jobset="jobs", authority="peer")]
route = dict(authority=owner, invocationRanges=ranges, scopeOwners=owners,
             host=tools["virtualIP"], port=50081, timeoutMs=7000)
owns = f"ip -4 addr show dev eth1 | grep -F 'inet {route['host']}/32 '"
gateway = shlex.join([tools["gateway"], "/run/gateway.json", "8089"])
curl = [tools["curl"], "-sS", "--max-time", "20"]
url = "http://127.0.0.1:8089/api/v1/jobsets/demo/jobs"


def save(node, name, value):
    node.succeed(f"printf %s {shlex.quote(json.dumps(value))} > /run/{name}.json && chmod 644 /run/{name}.json")


def sql(statement):
    return shlex.join(["runuser", "-u", "postgres", "--", tools["psql"], "-d", "hydra_registry",
                       "-XAtq", "-v", "ON_ERROR_STOP=1", "-c", statement])


def until(node, statement):
    node.wait_until_succeeds(f'test "$({sql(statement)})" = t', timeout=deadline)


def allocation(node):
    return node.succeed(sql("SELECT encode(manifest,'hex') FROM hydra_jobset_run_registry.allocation")).strip()


def receipts(node):
    return [json.loads(row) for row in node.succeed(sql("""
        SELECT json_build_array(invocation, convert_from(scope,'UTF8'), convert_from(trigger_id,'UTF8'),
               convert_from(submission,'UTF8'), encode(binding,'hex'))
          FROM hydra_jobset_run_registry.runs ORDER BY invocation
    """)).splitlines()]


def sqlite(path, query):
    return shlex.join([tools["sqlite"], "-readonly", "-cmd", ".timeout 3000", path, query])


def rows(path, query):
    return [json.loads(row) for row in caller.succeed(sqlite(path, query)).splitlines()]


def policy():
    pin, = rows(ledger, """
        SELECT json_array(lower(hex(identity)), cast(binding as text))
          FROM hydra_scoped_reserved_evaluation_lineage CROSS JOIN hydra_web_evaluator_pool
    """)
    return pin


def grants():
    return rows(ledger, """
        SELECT json_array(g.request_id, g.generation, g.operation, g.claimant, g.expected, g.assignment,
                 cast(g.descriptor as text), g.slot_held, r.state, r.winning_operation)
          FROM hydra_scoped_reserved_evaluation_grants g
          JOIN hydra_scoped_reserved_evaluation_requests r USING (request_id, generation)
         ORDER BY g.request_id
    """)


def attempts():
    return rows(journal, """
        SELECT json_array(invocation,number,lower(hex(source)),next_ordinal,cast(outcome as text))
          FROM hydra_eval_attempts ORDER BY invocation
    """)


def check_run(receipt, grant, attempt, token, number, pending):
    assert receipt[:4] == [number, '["demo","jobs"]', token, "false"], receipt
    info = json.loads(bytes.fromhex(receipt[4]))["producer"]
    op, profile = bytes(info["operation"]), bytes(info["journalSource"])
    assert len(op) == 32 and info["profile"] == "jobs" and info["authority"] == "direct"
    assert json.loads(profile) == dict(profile="jobs", executable=producer, source=source, evaluationArgs=[])
    assert grant[:6] == [str(number), "0", "0", "0", None, "0"], grant
    assert json.loads(grant[6]) == dict(invocation=str(number), attempt="0", authority="direct",
                                        profile="jobs", operation=list(op), profileBinding=profile.decode())
    assert grant[7:] == ([1, "pending", "0"] if pending else [0, "succeeded", "0"])
    bound = (b"\x00hydra.jobset-operation.v1" + op + profile).hex()
    assert attempt == [str(number), "0", bound, "0" if pending else "1", None if pending else '"completed"']
    return info


def trigger(token, number, replayed=False, force=False):
    payload = json.dumps(dict(force=force, triggerId=token))
    command = curl + ["-w", "\\n%{http_code}", "-H", "Content-Type: application/json",
                      "--data-binary", payload, url + "/trigger"]
    body, status = caller.succeed(shlex.join(command)).strip().rsplit("\n", 1)
    if force:
        assert status == "409" and json.loads(body)["code"] == "trigger_conflict"
    else:
        assert status == "202" and json.loads(body) == dict(accepted=True, runId=number,
                                                            durable=True, replayed=replayed)


def start_route(edge, name):
    edge.succeed("systemctl start hydra-registry")
    edge.wait_for_open_port(50080, timeout=deadline)
    edge.wait_until_succeeds(owns, timeout=deadline)
    # Startup itself performs an authorized lookup through the unchanged VIP.
    caller.succeed(f"systemd-run --unit={name} {gateway}")
    caller.wait_for_open_port(8089, timeout=deadline)


def launches(count):
    assert caller.succeed(f"cat {root}/launches").splitlines() == ["launched"] * count


def settled(count):
    query = "SELECT count(*) FROM hydra_scoped_reserved_evaluation_grants WHERE slot_held=0"
    caller.wait_until_succeeds(f'test "$({sqlite(ledger, query)})" = {count}', timeout=deadline)
    launches(count)


start_all()
with subtest("Pin the caller's direct pool and initialize one replicated registration owner"):
    primary.wait_for_unit("multi-user.target")
    primary.succeed("touch /run/hydra-primary-enabled; systemctl start postgresql.target")
    primary.wait_for_unit("postgresql-setup.service")
    standby.wait_for_unit("multi-user.target")
    standby.succeed("systemctl start hydra-seed-standby.service", "systemctl start postgresql.target")
    until(primary, "SELECT EXISTS (SELECT FROM pg_stat_replication WHERE "
          "application_name='hydra_standby' AND state='streaming' AND sync_state='sync')")
    caller.wait_for_unit("multi-user.target")
    caller.succeed(f"mkdir {root} && echo '{{}}' > {source}")
    save(caller, "gateway", {
        "tools": dict(iets=producer, nix=producer, nixStore=producer, store="daemon", storeDir="/nix/store"),
        "jobsets": [dict(project="demo", name="jobs", enabled=True, source=source, evaluationArgs=[],
                         selections=[dict(name=["unreported"], output="out")])],
        "remote": dict(registry=dict(backend="sqlite", executable=tools["sqlite"], database=ledger),
                       evaluator=dict(authority="direct", host="127.0.0.1", port=20060, iets=producer),
                       profiles=[dict(project="demo", jobset="jobs", profile="jobs")],
                       evaluationAdmission=dict(pool="shared", slots=1), independentRegistry=route),
    })
    caller.fail(gateway)
    pinned = policy()
    quota = json.loads(pinned[1])["quota"]
    assert len(pinned[0]) == 64 and quota["scopeOwners"] == owners
    admission = dict(ledger=pinned[0], quota=quota)
    for edge in (first, second):
        edge.wait_for_unit("multi-user.target")
        edge.fail("systemctl is-active --quiet hydra-registry")
        save(edge, "scoped-registry", dict(authority=owner, invocationRanges=ranges, admissionPolicy=admission,
             backend="postgres", postgres=dict(service="registry", serviceFile=tools["serviceFile"])))
    first.succeed(tools["registry"] + " --initialize /run/scoped-registry.json")
    pin = allocation(primary)
    manifest, encoded = bytes.fromhex(pin).split(b"\xfe")
    assert manifest[0] == 255 and json.loads(manifest[1:]) == [owner, ranges] and json.loads(encoded) == admission
    setup = primary.succeed(sql("SELECT pg_current_wal_flush_lsn()")).strip()
    until(standby, f"SELECT pg_last_wal_replay_lsn() >= '{setup}'")
    assert allocation(standby) == pin and not receipts(standby)
    start_route(first, "gateway-before")

with subtest("Retain an acknowledged registration and a separate live evaluation charge"):
    standby.succeed(sql("SELECT pg_wal_replay_pause()"))
    until(standby, "SELECT pg_get_wal_replay_pause_state() = 'paused'")
    trigger("original", 51)
    original, = receipts(primary)
    save(caller, "evaluator", dict(iets=producer, sqlite=tools["sqlite"], journal=journal,
                                  profiles=[dict(key="jobs", source=source, evaluationArgs=[])]))
    caller.succeed(f"systemd-run --unit=evaluator {tools['evaluator']} /run/evaluator.json 127.0.0.1:20060")
    caller.wait_until_succeeds(f"test -s {root}/launches", timeout=deadline)
    caller.succeed("systemctl stop gateway-before")
    first.succeed("systemctl stop hydra-registry")
    first.wait_until_fails(owns, timeout=deadline)
    held, = grants()
    opened, = attempts()
    info = check_run(original, held, opened, "original", 51, True)
    evaluator_id = caller.succeed("systemctl show -P InvocationID evaluator").strip()
    assert evaluator_id


def still_held():
    assert policy() == pinned and grants() == [held] and attempts() == [opened]
    assert caller.succeed("systemctl show -P InvocationID evaluator").strip() == evaluator_id
    launches(1)


with subtest("Refuse promotion until the acknowledged scope and binding are applied"):
    still_held()
    identity = primary.succeed(sql("SELECT system_identifier FROM pg_control_system()")).strip()
    cutoff = primary.succeed(sql("SELECT pg_current_wal_flush_lsn()")).strip()
    until(standby, f"SELECT pg_last_wal_receive_lsn() >= '{cutoff}' AND pg_last_wal_replay_lsn() < '{cutoff}'")
    assert not receipts(standby)
    primary.crash()
    standby.succeed(f"printf 'CLUSTER=%s\\nCUTOFF=%s\\n' {identity} {cutoff} > /run/hydra-primary-fenced")
    promote = "systemctl start hydra-promote-standby.service"
    standby.fail(promote)
    until(standby, "SELECT pg_is_in_recovery()")
    still_held()
    standby.succeed(sql("SELECT pg_wal_replay_resume()"))
    until(standby, f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}' AND pg_is_in_recovery()")
    assert receipts(standby) == [original] and allocation(standby) == pin
    standby.succeed(promote)
    until(standby, "SELECT NOT pg_is_in_recovery()")
    primary.start()
    primary.wait_for_unit("multi-user.target")
    primary.fail("test -e /run/hydra-primary-enabled")
    primary.succeed("systemctl start postgresql.service")
    primary.fail("systemctl is-active --quiet postgresql.service")
    second.fail(f"{tools['psql'].rsplit('/', 1)[0]}/pg_isready -h {tools['old']}")
    assert receipts(standby) == [original] and allocation(standby) == pin
    still_held()

with subtest("Recover through the same ingress without repeating the original launch"):
    start_route(second, "gateway-after")
    trigger("original", 51, replayed=True)
    trigger("original", 51, force=True)
    view = json.loads(caller.succeed(shlex.join(curl + ["-f", url])))["jobset"]
    assert view["epoch"] == info["historyEpoch"] and view["latest"]["id"] == 51
    assert view["latest"]["evaluation"] == dict(status="pending", message="The evaluator journal remains open")
    assert receipts(standby) == [original]
    still_held()

with subtest("Settle the first evaluation and admit fresh work on the promoted writer"):
    caller.succeed(f"touch {root}/release")
    settled(1)
    closed, = attempts()
    released, = grants()
    check_run(original, released, closed, "original", 51, False)
    assert released[:7] == held[:7]
    trigger("fresh", 52)
    settled(2)
    first_row, next_row = receipts(standby)
    first_grant, next_grant = grants()
    first_attempt, next_attempt = attempts()
    assert (first_row, first_grant, first_attempt) == (original, released, closed)
    fresh = check_run(next_row, next_grant, next_attempt, "fresh", 52, False)
    assert fresh["operation"] != info["operation"] and allocation(standby) == pin and policy() == pinned
