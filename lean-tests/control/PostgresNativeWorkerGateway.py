"""Exercise native gateways and a managed worker against fixed and promoted PostgreSQL."""

from contextlib import ExitStack
import json
import os
from pathlib import Path
import shlex
import socket
import subprocess
import sys
import time
from urllib.error import HTTPError
from urllib.request import Request, urlopen


PROJECT = "fixed-writer"
JOBSET = "managed"
POOL = "fixed-writer-realization"
SERVICE = "hydra_gateway_fixture"
TRIGGER = {"force": False, "triggerId": "committed-before-reply"}
ROUTE = f"/api/v1/jobsets/{PROJECT}/{JOBSET}"
EVIDENCED = os.getenv("HYDRA_FIXTURE_POSTGRES_EVIDENCE") == "1"
LAUNCH_SCHEMA = "hydra_reserved_evidenced" if EVIDENCED else "hydra_reserved_launch_completion"
EVALUATION_SCHEMA = "hydra_reserved_evaluation"
SCOPE = "gateway-and-worker"


def until(probe, description, seconds=60):
    deadline = time.monotonic() + seconds
    while time.monotonic() < deadline:
        try:
            if answer := probe():
                return answer
        except (OSError, subprocess.CalledProcessError):
            pass
        time.sleep(0.15)
    raise RuntimeError(f"timed out waiting for {description}")


def stop(process):
    if process.poll() is None:
        process.terminate()
        try:
            process.wait(timeout=3)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait(timeout=3)


def free_ports(count):
    with ExitStack() as sockets:
        reserved = [sockets.enter_context(socket.socket()) for _ in range(count)]
        for address in reserved:
            address.bind(("127.0.0.1", 0))
        return [address.getsockname()[1] for address in reserved]


def checked(arguments, *, env=None):
    return subprocess.run(arguments, check=True, capture_output=True, env=env, text=True, timeout=15).stdout.strip()


def json_file(path, value):
    path.write_text(json.dumps(value))
    return path


def log_entries(path):
    return path.read_text().splitlines() if path.exists() else []


def http(port, trigger=False, payload=TRIGGER, *, route=ROUTE):
    data = json.dumps(payload).encode() if trigger else None
    suffix = "/trigger" if trigger else ""
    request = Request(f"http://127.0.0.1:{port}{route}{suffix}", data=data,
                      headers={"Content-Type": "application/json"})
    with urlopen(request, timeout=4) as reply:
        return json.load(reply)


def drop_trigger_reply(connection):
    payload = json.dumps(TRIGGER).encode()
    headers = (f"POST {ROUTE}/trigger HTTP/1.1\r\nHost: 127.0.0.1\r\n"
               f"Content-Type: application/json\r\nContent-Length: {len(payload)}\r\n"
               "Connection: close\r\n\r\n").encode()
    connection.sendall(headers + payload)


def instrument(work, bash, executable, role, log, signing_key=None):
    wrapper = work / f"trace-{role}"
    gate = ""
    if role == "nix":
        gate = (
            'for argument in "$@"; do\n'
            '  if test "$argument" = build; then\n'
            f"    printf '%s\\n' \"$BASHPID\" >> {shlex.quote(str(log))}\n"
            '    break\n'
            '  fi\n'
            'done\n'
        )
    else:
        gate = f"printf '%s\\n' launched >> {shlex.quote(str(log))}\n"
    if signing_key:
        # The detached systemd unit deliberately clears inherited NIX_CONFIG.
        gate += f"export NIX_CONFIG={shlex.quote('secret-key-files = ' + str(signing_key))}\n"
    wrapper.write_text(f"#!{bash}\n{gate}exec {shlex.quote(executable)} \"$@\"\n")
    wrapper.chmod(0o700)
    return str(wrapper)


def build_gate(systemctl, unit):
    scope = checked([systemctl, "show", "--property=ControlGroup", "--value", unit])
    if not scope:
        return None
    for pid in (Path("/sys/fs/cgroup") / scope.lstrip("/") / "cgroup.procs").read_text().split():
        marker = Path(f"/proc/{pid}/root/build/release")
        if marker.is_fifo():
            return pid, marker
    return None


def release_builder(marker):
    fd = os.open(marker, os.O_WRONLY | os.O_NONBLOCK)
    try:
        os.write(fd, b"release\n")
    finally:
        os.close(fd)
    return True


class DetachedReadGate:
    """Observe a real executor restart while the route remains pending."""

    def __init__(self, work, bash, systemd_run, sqlite):
        self.fifo = work / "executor-release"
        self.pid_log = work / "executor-pid.log"
        self.unit_log = work / "executor-unit.log"
        self.read_log = work / "executor-route-reads.log"
        self.manager = work / "gate-systemd-run"
        self.sqlite = work / "trace-route-read"
        start = work / "gate-detached-executor"
        os.mkfifo(self.fifo, 0o600)
        start.write_text(
            f"#!{bash}\nset -eu\n"
            f"exec 3<> {shlex.quote(str(self.fifo))}\n"
            f"printf '%s\\n' \"$$\" >> {shlex.quote(str(self.pid_log))}\n"
            "IFS= read -r -t 60 release <&3\n"
            'test "$release" = release\n'
            "exec 3>&-\n"
            "export HYDRA_FIXTURE_DETACHED_EXECUTOR=1\n"
            'exec "$@"\n'
        )
        self.manager.write_text(
            f"#!{bash}\nset -eu\n"
            "options=()\n"
            "unit=\n"
            'while (( $# )) && [[ "$1" != -- ]]; do\n'
            '  if [[ "$1" == --unit=hydra-executor-* ]]; then unit=${1#--unit=}; fi\n'
            '  options+=("$1")\n'
            "  shift\n"
            "done\n"
            'if [[ -n "$unit" ]]; then\n'
            "  shift\n"
            f"  printf '%s\\n' \"$unit\" >> {shlex.quote(str(self.unit_log))}\n"
            f'  exec {shlex.quote(systemd_run)} "${{options[@]}}" -- {shlex.quote(str(start))} "$@"\n'
            "fi\n"
            f'exec {shlex.quote(systemd_run)} "${{options[@]}}" "$@"\n'
        )
        self.sqlite.write_text(
            f"#!{bash}\nset -eu\n"
            'if [[ "${HYDRA_FIXTURE_DETACHED_EXECUTOR:-}" != 1 ]]; then\n'
            f'  exec {shlex.quote(sqlite)} "$@"\n'
            "fi\n"
            f'result=$({shlex.quote(sqlite)} "$@")\n'
            # Log one route row per SQLite batch. Keep the client framing intact on stdout.
            "row=${result%$'\\nhydra-batch-finished'}\n"
            "if [[ -z \"$row\" || \"$row\" == \"$result\" || \"$row\" == *$'\\n'* ]]; then\n"
            "  printf -v row 'invalid-batch:%q' \"$result\"\n"
            "fi\n"
            f"printf '%s\\n' \"$row\" >> {shlex.quote(str(self.read_log))}\n"
            "printf '%s\\n' \"$result\"\n"
        )
        for executable in (start, self.manager, self.sqlite):
            executable.chmod(0o700)

    def observe_process(self):
        until(lambda: log_entries(self.pid_log), "the real detached executor to enter its FIFO")
        pid, = log_entries(self.pid_log)
        unit, = log_entries(self.unit_log)
        assert not log_entries(self.read_log), "the detached executor read a route before the gate opened"
        return int(pid), unit

    def await_restart(self, systemctl, original_pid, unit):
        started = time.monotonic()
        until(lambda: release_builder(self.fifo), "the detached executor to accept release")
        until(lambda: log_entries(self.read_log), "the first detached executor to observe the unpublished route")
        until(lambda: len(log_entries(self.pid_log)) == 2, "systemd to restart the detached executor", seconds=85)
        waited = time.monotonic() - started
        assert waited >= 59, f"detached executor restarted before its actual observation budget: {waited:.2f}s"
        first, replacement = map(int, log_entries(self.pid_log))
        assert first == original_pid and replacement != first
        assert log_entries(self.unit_log) == [unit], "another supervisor submission produced the restart"
        assert checked([systemctl, "show", "--property=NRestarts", "--value", unit]) == "1"
        assert checked([systemctl, "show", "--property=MainPID", "--value", unit]) == str(replacement)
        first_reads = len(log_entries(self.read_log))
        until(lambda: release_builder(self.fifo), "the restarted detached executor to accept release")
        until(lambda: len(log_entries(self.read_log)) > first_reads, "the restarted executor to observe the pending route")
        reads = log_entries(self.read_log)
        assert all(read.startswith("pending:") for read in reads), reads
        print(f"systemd restarted the same detached executor unit after {waited:.2f}s", flush=True)
        return replacement

    def assert_continued(self, systemctl, original_pid, replacement_pid, unit):
        assert log_entries(self.pid_log) == [str(original_pid), str(replacement_pid)]
        assert log_entries(self.unit_log) == [unit]
        assert checked([systemctl, "show", "--property=NRestarts", "--value", unit]) == "1"
        assert checked([systemctl, "show", "--property=MainPID", "--value", unit]) == str(replacement_pid)
        reads = log_entries(self.read_log)
        assert reads and reads[0].startswith("pending:"), reads
        active = [json.loads(bytes.fromhex(read.split(":")[1])) for read in reads if read.startswith("active:")]
        assert active and all(route == {"writer": "replica", "epoch": 1} for route in active), reads


def sql_command(psql, service, sql):
    return [psql, "--no-psqlrc", "--no-password", "--quiet", "--tuples-only", "--no-align",
            "--set=ON_ERROR_STOP=1", "--dbname", f"service={service}", "--command", sql]


def contend(psql, env, query, port):
    # Hold registration's allocator row until both hosts are proposing the same new intent.
    with subprocess.Popen(sql_command(psql, SERVICE, "")[:-2], stdin=subprocess.PIPE, text=True,
                          env=env | {"PGAPPNAME": "hold-allocator"}) as lock:
        lock.stdin.write("BEGIN; SELECT 1 FROM hydra_realization_registration.allocator FOR UPDATE;\n")
        lock.stdin.flush()
        until(lambda: query("SELECT count(*) FROM pg_stat_activity WHERE application_name = 'hold-allocator' "
                            "AND state = 'idle in transaction'") == "1", "allocator lock")
        receipt = http(port, True, TRIGGER | {"triggerId": "both-controllers"})
        assert receipt["durable"] and not receipt["replayed"]
        run = int(receipt["runId"])
        waiting = f"""SELECT count(DISTINCT client_addr) FROM pg_stat_activity
            WHERE wait_event_type = 'Lock'
            AND position('hydra_realization_registration.register_intent({run},'
                in regexp_replace(query, '[[:space:]]', '', 'g')) > 0"""
        until(lambda: query(waiting) == "2", "both controllers waiting to register the new invocation")
        lock.communicate("ROLLBACK;\n", timeout=10)
        assert lock.returncode == 0
    return run


# The sequence increments survive the failed transaction. Observe a real attempted
# write before killing the controller. No controller is running when a gate is removed.
def interrupt_issuance(work, query, controller, local):
    until(lambda: len(log_entries(work / "empty-plans")) >= 2, "repeated empty plans for a real offer")
    assert len(set(log_entries(work / "empty-plans"))) == 1
    assert query("SELECT count(*) FROM hydra_grant_proposals.calls") == "0"
    assert query(f"SELECT count(*) FROM {LAUNCH_SCHEMA}.slot_grants") == "0"
    assert not log_entries(work / "build-invocations.log")
    query(f"""
        CREATE SEQUENCE public.charge_attempt;
        CREATE SEQUENCE public.receipt_attempt;
        CREATE FUNCTION public.interrupt_issuance() RETURNS trigger LANGUAGE plpgsql AS $$
        BEGIN
          PERFORM nextval(TG_ARGV[0]::regclass);
          RAISE EXCEPTION 'interrupted issuance at %', TG_ARGV[0];
        END;
        $$;
        CREATE TRIGGER fail_charge BEFORE INSERT ON {LAUNCH_SCHEMA}.slot_grants
          FOR EACH ROW EXECUTE FUNCTION public.interrupt_issuance('public.charge_attempt');
        CREATE TRIGGER fail_receipt BEFORE UPDATE OF receipt ON hydra_grant_proposals.calls
          FOR EACH ROW EXECUTE FUNCTION public.interrupt_issuance('public.receipt_attempt');
    """)
    (work / "allow-plan").touch()

    def interrupt(process, marker):
        until(lambda: query(f"SELECT is_called FROM public.{marker}_attempt") == "t", f"{marker} attempt")
        assert process.poll() is None
        process.kill()
        process.wait(timeout=5)

    interrupt(local, "charge")
    (work / "allow-plan").unlink()
    assert set(log_entries(work / "selected")) == {log_entries(work / "empty-plans")[0].split()[0]}
    proposal = "SELECT (to_jsonb(c) - 'receipt')::text FROM hydra_grant_proposals.calls c"
    pending = proposal + " WHERE receipt IS NULL"
    original = query(pending)
    assert original and len(original.splitlines()) == 1
    assert query(f"SELECT count(*) FROM {LAUNCH_SCHEMA}.recoverable_grants") == "0"
    assert query(f"SELECT count(*) FROM {LAUNCH_SCHEMA}.slot_grants") == "0"
    assert not log_entries(work / "build-invocations.log")
    query(f"DROP TRIGGER fail_charge ON {LAUNCH_SCHEMA}.slot_grants")
    interrupt(controller("resume-preparation"), "receipt")
    assert query(pending) == original
    assert query(f"SELECT held::text FROM {LAUNCH_SCHEMA}.slot_grants") == "true"
    assert query(EXACT_PROPOSAL + " AND c.receipt IS NULL") == original
    query("DROP TRIGGER fail_receipt ON hydra_grant_proposals.calls")
    resumed = controller("resume-grant")
    until(lambda: query(SETTLED_PROPOSAL) == original, "same proposal to recover its exact assignment")
    return resumed, original


EXACT_PROPOSAL = f"""SELECT (to_jsonb(c) - 'receipt')::text FROM hydra_grant_proposals.calls c
    JOIN {LAUNCH_SCHEMA}.recoverable_grants r USING (request_id, generation, operation, claimant, descriptor)
    JOIN {LAUNCH_SCHEMA}.slot_grants g USING (request_id, generation, operation)
    WHERE c.expected IS NOT DISTINCT FROM r.expected AND r.assignment IS NOT NULL"""
SETTLED_PROPOSAL = EXACT_PROPOSAL + " AND c.receipt = r.assignment::text"


def execution_snapshot(query):
    # Each scalar subquery requires at most one row. An inner join could
    # hide an extra admission or a launch for another assignment.
    rows = json.loads(query(f"""
        SELECT json_build_array(
          (SELECT row_to_json(r) FROM hydra_jobset_run_registry.runs r),
          (SELECT row_to_json(b) FROM hydra_realization_registration.bindings b),
          (SELECT row_to_json(q) FROM {LAUNCH_SCHEMA}.recoverable_requests q),
          (SELECT row_to_json(g) FROM {LAUNCH_SCHEMA}.recoverable_grants g),
          (SELECT row_to_json(s) FROM {LAUNCH_SCHEMA}.slot_grants s),
          (SELECT row_to_json(l) FROM {LAUNCH_SCHEMA}.launches l))
    """))
    assert all(rows), "missing registration, grant or launch"
    return rows


def check_execution(rows, invocation, profile, trigger, *, settled=False):
    run, intent, request, grant, slot, launch = rows
    assert bytes.fromhex(run["trigger_id"][2:]).decode() == trigger["triggerId"]
    assert run["invocation"] == intent["invocation"] == int(invocation)
    assert json.loads(bytes.fromhex(intent["name"][2:])) == ["job"]
    assert bytes.fromhex(intent["selection"][2:]).decode() == profile["outputName"]
    assert json.loads(bytes.fromhex(intent["evidence"][2:])) == {
        "derivationPath": profile["derivationPath"], "outputs": [[profile["outputName"], profile["outputPath"]]],
    }
    assert all(row["request_id"] == intent["request_id"] and row["generation"] == 0 for row in rows[2:])
    assert request["winning_operation"] == grant["operation"] == slot["operation"]
    assert grant["assignment"] == launch["assignment"]
    if settled:
        assert request["state"] == "succeeded" and not slot["held"]
        assert launch["state"] == "retired-claimed" and launch["quiet_evidence"] == "\\x" + b"whole-action-joined".hex()
    else:
        assert request["state"] == "pending" and slot["held"]
        assert launch["state"] == "claimed" and launch["quiet_evidence"] is None
    occurrence = "-".join(str(grant[key]) for key in ("request_id", "generation", "assignment"))
    assert bytes.fromhex(launch["occurrence"][2:]).decode() == occurrence
    return occurrence


def check_held(rows, invocation, profile, trigger=TRIGGER):
    return check_execution(rows, invocation, profile, trigger)


def settled_execution(held):
    run, intent, request, grant, slot, launch = held
    return [
        run, intent, request | {"state": "succeeded"}, grant, slot | {"held": False},
        launch | {"state": "retired-claimed", "quiet_evidence": "\\x" + b"whole-action-joined".hex()},
    ]


def wal_offset(lsn):
    high, low = lsn.split("/")
    return (int(high, 16) << 32) | int(low, 16)


class RoutedPostgres:
    """The real promotion CLI controls an independently retained route to two guests."""

    def __init__(self, work, psql, sqlite, service_file, promotion, external=False):
        self.work = work
        self.psql = psql
        self.sqlite = sqlite
        self.promotion = promotion
        self.external = external
        self.service = f"{SERVICE}_primary"
        self.env = {"PGSERVICEFILE": service_file, "PGCONNECT_TIMEOUT": "5"}
        self.database = work / "routes.sqlite"
        self.config = {"database": str(self.database), "sqlite": sqlite, "scope": SCOPE, "writers": [
            {"writer": writer, "service": f"{SERVICE}_{writer}", "serviceFile": service_file}
            for writer in ("primary", "replica")
        ]}
        system_id = int(self.admin("primary", "SELECT system_identifier FROM pg_control_system()"))
        start = self.admin("primary", "SELECT pg_current_wal_flush_lsn()")
        self.request = {
            "scope": SCOPE, "operation": "native-gateway-handoff",
            "expected": {"writer": "primary", "epoch": 0}, "candidate": {"writer": "replica", "epoch": 1},
            "watermark": {"lineage": f"postgres:{system_id}", "offset": wal_offset(start)},
        }
        plan = {
            "request": self.request, "systemId": system_id, "sourceTimeline": 1,
            # The promotion client isolates ambient libpq services. Pin the data guests
            # explicitly; the route authority names the service file below.
            "old": f"host=primary dbname={SERVICE} user=postgres",
            "candidate": f"host=replica dbname={SERVICE} user=postgres",
        }
        grants = os.environ.get("HYDRA_FIXTURE_ROUTE_GRANTS")
        self.managed_route = external and grants is not None
        if external:
            self.reader = "hydra_route" if self.managed_route else f"{SERVICE}_route"
            owner = "hydra_route_admin" if self.managed_route else self.reader
            authority = {
                "service": self.reader, "serviceFile": service_file,
                "database": "hydra_route" if self.managed_route else SERVICE,
                "systemId": int(checked(sql_command(psql, owner,
                    "SELECT system_identifier FROM pg_control_system()"), env=self.env)),
                "dataSystemId": system_id,
            }
            assert authority["systemId"] != system_id, "route database shares the data cluster"
            del self.config["database"], self.config["sqlite"]
            self.config["postgres"] = authority
            plan["routeAuthority"] = authority | {"service": owner}
        self.plan = json_file(work / "promotion.json", plan)
        checked(self.cli("provision"), env=self.env)
        if self.managed_route:
            checked(sql_command(psql, owner, Path(grants).read_text()), env=self.env)
            self.check_reader()
        self.admin("primary", f"""GRANT USAGE ON SCHEMA hydra_authority_gate TO {SERVICE};
            GRANT EXECUTE ON FUNCTION hydra_authority_gate.admit(text, text, numeric) TO {SERVICE}""")
        if external:
            self.admin("primary", f"GRANT EXECUTE ON FUNCTION pg_catalog.pg_control_system() TO {SERVICE}")

    def cli(self, operation, plan=None):
        local = [] if self.external else [self.database]
        return [self.promotion, self.psql, self.sqlite, operation, *local, plan or self.plan]

    def host_cut(self, event):
        (self.work / f"{event}-ready").touch()
        until(lambda: (self.work / f"{event}-done").exists(), event, seconds=75)

    def admin(self, writer, sql):
        return checked(sql_command(self.psql, f"{SERVICE}_admin_{writer}", sql), env=self.env)

    def query(self, sql):
        return checked(sql_command(self.psql, self.service, sql), env=self.env)

    def old_admission(self):
        return subprocess.run(sql_command(self.psql, f"{SERVICE}_primary", f"""
            BEGIN;
            DO $$ BEGIN PERFORM hydra_authority_gate.admit('{SCOPE}', 'primary', 0); END $$;
            SELECT 1;
            COMMIT"""), env=self.env, capture_output=True, text=True, timeout=15)

    def check_reader(self):
        query = "SELECT current_user, pg_is_in_recovery(), count(*) FROM hydra_promotion_route.routes"
        assert checked(sql_command(self.psql, self.reader, query), env=self.env) == "hydra_route_reader|f|1"
        forbidden = "UPDATE hydra_promotion_route.routes SET pending_operation = NULL WHERE false"
        denied = subprocess.run(sql_command(self.psql, self.reader, forbidden), env=self.env,
                                capture_output=True, text=True, timeout=15)
        assert denied.returncode != 0 and "permission denied for table routes" in denied.stderr, denied

    def route_history(self):
        return json.loads(checked(sql_command(self.psql, self.reader, """
            SELECT json_build_array(
                (SELECT row_to_json(r) FROM hydra_promotion_route.routes r),
                (SELECT row_to_json(o) FROM hydra_promotion_route.operations o))
        """), env=self.env))

    def failover_route(self, history, check_held_build):
        self.host_cut("crash-old-route")
        refused = subprocess.run(self.cli("promote"), env=self.env, capture_output=True, text=True, timeout=35)
        assert refused.returncode != 0 and "session is read-only" in refused.stderr, refused
        check_held_build("replica" if EVIDENCED else "primary")
        self.host_cut("promote-route")
        assert self.route_history() == history, "route failover changed the committed history"

    def recover_reservation(self, check_held_build):
        pending = self.route_history()
        route, operation = pending
        assert route["pending_operation"] == operation["id"] and route["id"] == operation["route_id"]
        assert operation["receipt"] is None
        assert bytes.fromhex(route["scope"][2:]).decode() == self.request["scope"]
        assert bytes.fromhex(operation["operation"][2:]).decode() == self.request["operation"]
        assert json.loads(bytes.fromhex(operation["request"][2:])) == self.request
        assert json.loads(bytes.fromhex(route["current_route"][2:])) == self.request["expected"]
        assert json.loads(bytes.fromhex(route["protected_position"][2:])) == self.request["watermark"]
        self.failover_route(pending, check_held_build)

        # Same key with changed contents conflicts. A distinct operation
        # still cannot reserve this predecessor. The exact retry must pass
        # reservation but cannot publish before the data standby catches up.
        plan = json.loads(self.plan.read_text())
        for name, request, denial in [
            ("changed", self.request | {"candidate": {"writer": "other", "epoch": 1}}, "Result.conflict"),
            ("rival", self.request | {"operation": "rival"}, "Stage.reservation"),
            ("retry", self.request, "Stage.replay"),
        ]:
            config = json_file(self.work / f"{name}.json", plan | {"request": request})
            refused = subprocess.run(self.cli("promote", config), env=self.env,
                                     capture_output=True, text=True, timeout=35)
            assert refused.returncode != 0 and denial in refused.stderr, refused
            assert self.route_history() == pending
        return pending

    def check_candidate(self, gate, reserved, check_held_build):
        # Both before and after the crash, read the candidate directly.
        # A matching LSN alone does not establish cluster or gate identity.
        assert self.admin("replica", f"""
            SELECT pg_is_in_recovery()
               AND system_identifier = {self.config["postgres"]["dataSystemId"]}
               AND timeline_id = 1 AND current_setting('recovery_target_timeline') = 'current'
               AND pg_last_wal_replay_lsn() >= '{gate["cutoff"]}'::pg_lsn
            FROM pg_control_system(), pg_control_checkpoint()
        """) == "t"
        assert self.closed_gate("replica") == gate
        assert self.route_history() == reserved
        check_held_build("replica")

    def closed_gate(self, writer):
        return json.loads(self.admin(writer, "SELECT row_to_json(g) FROM hydra_authority_gate.routes g"))

    def promote(self, peer_port, peer, during_pending=None, check_held_build=None, trigger=TRIGGER):
        reserved = None
        initial = self.old_admission()
        assert initial.returncode == 0 and initial.stdout.strip() == "1", initial
        self.admin("replica", "SELECT pg_wal_replay_pause()")
        try:
            until(lambda: self.admin("replica", "SELECT pg_get_wal_replay_pause_state()") == "paused",
                  "standby replay to pause")
            if self.external and not EVIDENCED:
                self.host_cut("pause-route")
            refused = subprocess.run(self.cli("promote"), env=self.env, capture_output=True, text=True, timeout=35)
            assert refused.returncode != 0 and "Stage.replay" in refused.stderr, refused
            cutoff = self.admin("primary", f"SELECT cutoff::text FROM hydra_authority_gate.routes WHERE scope = '{SCOPE}'")
            until(lambda: self.admin("replica", f"SELECT pg_last_wal_receive_lsn() >= '{cutoff}'") == "t",
                  "the final protected PostgreSQL WAL to arrive")
            assert self.admin("replica", f"SELECT pg_last_wal_replay_lsn() < '{cutoff}'") == "t"
            assert self.admin("replica", "SELECT pg_is_in_recovery()") == "t"
            if self.external and not EVIDENCED:
                reserved = self.recover_reservation(check_held_build)
                assert self.admin("replica", f"SELECT pg_last_wal_replay_lsn() < '{cutoff}' AND pg_is_in_recovery()") == "t"
            stale = self.old_admission()
            assert stale.returncode != 0 and "closed or stale" in stale.stderr, stale
            try:
                accepted = http(peer_port, trigger=True, payload=trigger)
            except HTTPError as denied:
                assert 500 <= denied.code < 600, denied
            except (ConnectionError, TimeoutError):
                # A database error can terminate the request before its HTTP reply.
                assert peer.poll() is None, "the peer gateway exited during the pending route"
            else:
                raise AssertionError(f"pending route returned an authoritative trigger receipt: {accepted}")
            if during_pending:
                during_pending()
        finally:
            self.admin("replica", "SELECT pg_wal_replay_resume()")
        until(lambda: self.admin("replica", f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}'") == "t",
              "the final protected PostgreSQL WAL to apply")
        if self.external:
            until(lambda: self.admin("replica", f"SELECT cutoff::text FROM hydra_authority_gate.routes WHERE scope = '{SCOPE}'") == cutoff,
                  "the exact cutoff record to apply")
            if reserved is not None:
                gate = self.closed_gate("primary")
                assert gate["scope"] == SCOPE and gate["cutoff"] == cutoff
                assert {"writer": gate["writer"], "epoch": gate["epoch"]} == self.request["expected"]
                assert gate["accepting"] is False and gate["fenced_by"].encode() == bytes.fromhex(reserved[1]["request"][2:])
                assert gate["activated_by"] is None and gate["activated_cutoff"] is None
                self.check_candidate(gate, reserved, check_held_build)
            self.host_cut("crash-old-writer")
            offline = subprocess.run(sql_command(self.psql, f"{SERVICE}_admin_primary", "SELECT 1"),
                                     env=self.env, capture_output=True, text=True, timeout=15)
            assert offline.returncode != 0, "old data guest is reachable before promotion"
            if reserved is not None:
                self.host_cut("reboot-candidate")
                self.check_candidate(gate, reserved, check_held_build)
            # Lose the first successful CLI reply. Read the committed receipt
            # independently before a fresh process retries the same operation.
            subprocess.run(self.cli("promote"), env=self.env, check=True, stdout=subprocess.DEVNULL, timeout=35)
            publication = self.route_history()
            published = json.loads(bytes.fromhex(publication[1]["receipt"][2:]))
            final = self.request["watermark"] | {"offset": wal_offset(cutoff)}
            assert final["offset"] > self.request["watermark"]["offset"]
            assert published["fence"] == {"request": self.request, "watermark": final}
            if reserved is None:
                self.failover_route(publication, check_held_build)
            else:
                route, operation = publication
                assert operation == reserved[1] | {"receipt": operation["receipt"]}
                assert route == reserved[0] | {
                    "pending_operation": None, "current_route": route["current_route"],
                    "protected_position": route["protected_position"],
                }
                assert json.loads(bytes.fromhex(route["current_route"][2:])) == self.request["candidate"]
                assert json.loads(bytes.fromhex(route["protected_position"][2:])) == published["fence"]["watermark"]
            if self.managed_route:
                self.host_cut("restart-old-route")
                self.check_reader()
                assert self.route_history() == publication
        result = checked(self.cli("promote"), env=self.env)
        receipt = json.loads(result)
        assert receipt["request"] == self.request, receipt
        if self.external:
            assert receipt == published, "promotion replay changed the published receipt"
        assert checked(self.cli("promote"), env=self.env) == result
        if self.external:
            assert self.route_history() == publication, "promotion replay changed the committed history"
        assert self.admin("replica", "SELECT pg_is_in_recovery()") == "f"
        self.service = f"{SERVICE}_replica"

    def assert_old_writer_untouched(self):
        if self.external:
            self.host_cut("restart-old-writer")
        assert self.admin("primary", "SELECT pg_is_in_recovery()") == "f"
        assert self.admin("primary", f"SELECT held::text FROM {LAUNCH_SCHEMA}.slot_grants") == "true"
        assert self.admin("primary", f"SELECT state FROM {LAUNCH_SCHEMA}.launches") == "claimed"
        stale = self.old_admission()
        assert stale.returncode != 0 and "closed or stale" in stale.stderr, stale


def run(work, gateway, evaluator, worker, iets, psql, sqlite, nix, nix_store,
        bash, coreutils, systemd_run, systemctl, system, service_file, promotion=None, cut=None):
    assert cut is None or (cut in ("before-detached-read", "external-route-authority") and promotion), cut
    worker_port, evaluator_port, first_port, second_port = free_ports(4)
    browser = os.getenv("HYDRA_FIXTURE_BROWSER")
    if browser:
        assert cut == "external-route-authority" and not EVIDENCED
        from RoutedBrowser import Form
        first_port = 18093
    headless = os.getenv("HYDRA_FIXTURE_HEADLESS_HOST")
    routed_headless = os.getenv("HYDRA_FIXTURE_ROUTED_HEADLESS_HOST")
    if routed_headless:
        assert browser and not headless and promotion
    controller_loss = os.getenv("HYDRA_FIXTURE_CONTROLLER_LOSS")
    if controller_loss:
        assert routed_headless
    replacement_ip = os.getenv("HYDRA_FIXTURE_EXECUTION_IP")
    if replacement_ip:
        assert browser and not headless and not routed_headless
    execution_host = headless or routed_headless
    scheduler = os.getenv("HYDRA_FIXTURE_SCHEDULER")
    if scheduler:
        assert headless
    if headless:
        assert not promotion
    if execution_host or replacement_ip:
        worker_port, evaluator_port = 20070, 20060
    routed = RoutedPostgres(work, psql, sqlite, service_file, promotion, cut == "external-route-authority") if promotion else None
    detached = DetachedReadGate(work, bash, systemd_run, sqlite) if cut == "before-detached-read" else None
    evaluation_quota = bool(headless) or (routed is not None and detached is None)
    if detached:
        routed.config["sqlite"] = str(detached.sqlite)
        systemd_run = str(detached.manager)
    target = {"postgresRoute": routed.config} if routed else {"postgres": {
        "service": SERVICE, "serviceFile": service_file,
    }}
    query_env = {"PGSERVICEFILE": service_file, "PGCONNECT_TIMEOUT": "5"}
    environment = os.environ | {
        "TMPDIR": str(work), "IETS_CACHE": "false",
        "PGHOST": str(work / "wrong-pg-socket"), "PGDATABASE": "wrong_fixture_database",
        "PGSERVICEFILE": str(work / "wrong-pg-services"),
        "NIX_CONFIG": "experimental-features = nix-command\nplugin-files =\nsubstitute = false\n",
    }

    def query(sql):
        if routed:
            return routed.query(sql)
        return checked(sql_command(psql, SERVICE, sql), env=query_env)

    producer_log = work / "evaluation-launches.log"
    dispatch_log = work / "build-invocations.log"
    producer = instrument(work, bash, iets, "iets", producer_log)
    signing_key = None
    if EVIDENCED:
        import PostgresWorkerEvidence as evidence

        assert (not headless or scheduler) and not detached
        signing_key, public = work / "worker.key", work / "worker.pub"
        checked([nix_store, "--store", "local", "--generate-binary-cache-key", "fixture-worker-1",
                 signing_key, public], env=environment)
        environment["NIX_CONFIG"] += f"extra-trusted-public-keys = {public.read_text().strip()}\n"
    wrapped_nix = instrument(work, bash, nix, "nix", dispatch_log, signing_key)
    external = cut == "external-route-authority"
    compete = not headless and not EVIDENCED and (not routed or external)
    gate_timeout = 210 if external else 150 if compete else 100
    builder = (
        "set -eu\n"
        '"$coreutils/bin/mkfifo" "$PWD/release"\n'
        'exec 4<> "$PWD/release"\n'
        f"IFS= read -r -t {gate_timeout} release <&4\n"
        'test "$release" = release\n'
        "printf '%s\\n' 'managed build after gateway loss' > \"$out\"\n"
    )

    dependency = ""
    if EVIDENCED:
        dependency = 'dependency = builtins.toFile "fixture-input" "dependency bytes";'
        builder += 'printf "%s" "$dependency" >> "$out"\n'

    def prepare(source, key, name, script=builder):
        source.write_text(f"""
          {{ job = derivation {{
            name = {json.dumps(name)};
            system = {json.dumps(system)};
            builder = builtins.storePath {json.dumps(str(Path(bash).parent.parent))} + "/bin/bash";
            coreutils = builtins.storePath {json.dumps(coreutils)};
            {dependency}
            allowSubstitutes = false;
            args = [ "-c" {json.dumps(script)} ];
          }}; }}
        """)
        drv = checked([Path(nix).with_name("nix-instantiate"), "--store", "local", "--attr", "job", source],
                      env=environment)
        output = checked([nix_store, "--store", "local", "--query", "--outputs", drv], env=environment)
        assert not Path(output).exists(), "selected result already exists"
        return {"key": key, "originStore": "local", "targetStore": "local",
                "derivationPath": drv, "outputName": "out", "outputPath": output}

    source = work / "jobs.nix"
    profiles = [prepare(source, "exact-build", "hydra-fixed-writer-managed-output")]
    output = profiles[0]["outputPath"]
    if compete:
        import PostgresSharedCapacity as capacity

        other = work / "other.nix"
        profiles.append(prepare(other, "other-build", "hydra-fixed-writer-other-output"))
        other_output = profiles[1]["outputPath"]
        assert output != other_output

    if replacement_ip or controller_loss:
        # The gateway binds every authorized worker profile before first use.
        fresh = work / "fresh.nix"
        fresh_script = 'echo "built after replacement" > "$out"'
        if os.getenv("HYDRA_FIXTURE_ROLE_LOSS") == "builder":
            fresh_script = builder.replace("managed build after gateway loss", "built after replacement")
        profiles.append(prepare(fresh, "fresh-build", "hydra-replacement-output", fresh_script))

    roots = work / "evaluation-roots"
    roots.mkdir()
    # Iets delegates instantiation to the guest daemon. The managed worker
    # builds that prepared derivation with local Nix in its own cgroup.
    evaluation_args = ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon",
                       "--gc-roots-dir", str(roots)]
    boundary = work / "execution-boundary"
    checked([worker, "--init-managed-nix", boundary], env=environment)
    sources = [{"key": "source", "source": str(source), "evaluationArgs": evaluation_args}]
    if compete:
        sources.append({"key": "other", "source": str(other), "evaluationArgs": evaluation_args})
    if replacement_ip or controller_loss:
        sources.append({"key": "fresh", "source": str(fresh), "evaluationArgs": evaluation_args})
    evaluator_config = json_file(work / "evaluator.json", {
        "iets": producer, "sqlite": sqlite, "journal": str(work / "reports.sqlite"),
        "profiles": sources,
    })
    worker_settings = {
        "nix": wrapped_nix, "nixStore": nix_store,
        "ledger": {"backend": "postgres", "executable": psql, **target,
                   "pool": POOL, "slots": 1, "durableLaunches": True},
        "managedNix": {"directory": str(boundary), "systemdRun": systemd_run},
        "profiles": profiles,
    }
    web = {
        "tools": {"iets": producer, "nix": nix, "nixStore": nix_store, "store": "local", "storeDir": "/nix/store"},
        "jobsets": [{"project": PROJECT, "name": JOBSET, "source": str(source), "evaluationArgs": evaluation_args,
                     "selections": [{"name": ["job"], "output": "out"}]}],
        "remote": {
            "evaluator": {"authority": "fixed-writer-evaluator", "host": "127.0.0.1",
                          "port": evaluator_port, "iets": producer},
            "profiles": [{"project": PROJECT, "jobset": JOBSET, "profile": "source"}],
            "registry": {"backend": "postgres", "executable": psql, **target},
            "reservations": {"pool": POOL, "slots": 1},
            "realizationWorker": {"name": "managed", "host": "127.0.0.1", "port": worker_port,
                                  "profiles": profiles},
        },
    }
    if EVIDENCED:
        receiver = evidence.configure(work, system, worker_settings, web["remote"]["realizationWorker"])
    worker_config = json_file(work / "worker.json", worker_settings)
    if compete:
        other_route = f"/api/v1/jobsets/{PROJECT}/other"
        web["jobsets"].append(web["jobsets"][0] | {"name": "other", "source": str(other)})
        web["remote"]["profiles"].append({"project": PROJECT, "jobset": "other", "profile": "other"})
        web["remote"]["registry"]["executable"] = capacity.trace_client(work, bash, psql)
    if replacement_ip or controller_loss:
        web["jobsets"].append(web["jobsets"][0] | {"name": "fresh", "source": str(fresh)})
        web["remote"]["profiles"].append({"project": PROJECT, "jobset": "fresh", "profile": "fresh"})
    if replacement_ip:
        web["remote"]["evaluator"]["host"] = os.getenv("HYDRA_FIXTURE_EVALUATOR_IP", replacement_ip)
        web["remote"]["realizationWorker"]["host"] = replacement_ip
    if evaluation_quota:
        web["remote"]["evaluationAdmission"] = {"pool": "gateway-evaluation", "slots": 1}
    if execution_host:
        web["remote"]["headlessReconciliation"] = True
        web["remote"]["evaluator"]["host"] = execution_host
        web["remote"]["realizationWorker"]["host"] = execution_host
    if routed_headless:
        # Keep the route, policy and profiles identical. Only the local tracing
        # wrapper for capacity observations is absent from the remote guest.
        remote = json.loads(json.dumps(web))
        remote["remote"]["registry"]["executable"] = psql
        json_file(work / "remote-controller.json", remote)
    if scheduler:
        web["remote"]["plannedRealization"] = True
    gateway_config = json_file(work / "gateway.json", web)
    controller_config = gateway_config
    if scheduler:
        planner = {"host": headless, "port": 20081, "timeoutMs": 10000}
        controller_config = json_file(work / "controller.json", web | {"realizationPlanner": planner})

    def expect_config_rejection(executable, config, label, address, message):
        attempt = subprocess.run(
            [executable, json_file(work / f"{label}.json", config), str(address)],
            env=environment, capture_output=True, text=True, timeout=10,
        )
        assert attempt.returncode != 0 and message in attempt.stderr, attempt

    if routed:
        fixed = {"service": routed.service, "serviceFile": service_file}
        mixed_web = json.loads(json.dumps(web))
        mixed_web["remote"]["registry"]["postgres"] = fixed
        expect_config_rejection(gateway, mixed_web, "mixed-gateway-route", first_port,
                                "configure either remote.registry.postgres or remote.registry.postgresRoute")
        sqlite_web = json.loads(json.dumps(web))
        sqlite_web["remote"]["registry"] |= {"backend": "sqlite", "database": str(work / "not-routing.sqlite"),
                                                "executable": sqlite}
        expect_config_rejection(gateway, sqlite_web, "sqlite-gateway-route", first_port,
                                "remote.registry.postgres and remote.registry.postgresRoute require a PostgreSQL registry")
        mixed_worker = json.loads(worker_config.read_text())
        mixed_worker["ledger"]["postgres"] = fixed
        expect_config_rejection(worker, mixed_worker, "mixed-worker-route", f"127.0.0.1:{worker_port}",
                                "evidenced PostgreSQL requires exactly one of ledger.postgres and ledger.postgresRoute"
                                if EVIDENCED else
                                "ledger.postgresRoute requires durable managed PostgreSQL without ledger.postgres")

    with ExitStack() as cleanup:
        def start(executable, config, address, port, label):
            log = work / f"{label}.log"
            with log.open("w") as stream:
                args = [executable, str(address)] if config is None else [executable, config, str(address)]
                process = subprocess.Popen(args, env=environment, stdout=stream, stderr=subprocess.STDOUT)
            cleanup.callback(stop, process)

            def listening():
                if process.poll() is not None:
                    raise RuntimeError(f"{label} failed to start:\n{log.read_text()}")
                with socket.create_connection(("127.0.0.1", port), timeout=0.5):
                    return True

            until(listening, f"{label} listening")
            return process

        def gateway_at(port, label):
            return start(gateway, gateway_config, port, port, label)

        bind = "0.0.0.0" if (execution_host or replacement_ip) and not EVIDENCED else "127.0.0.1"
        evaluator_process = start(evaluator, evaluator_config, f"{bind}:{evaluator_port}", evaluator_port, "evaluator")
        managed_worker = start(worker, worker_config, f"{bind}:{worker_port}", worker_port, "worker")
        if EVIDENCED:
            evidence.check_inactive(worker_port)
        if scheduler:
            planner_process = start(scheduler, None, "127.0.0.1:20080", 20080, "planner")
            planner_gate = start(os.environ["HYDRA_FIXTURE_ORACLE"], work, f"{bind}:20081", 20081, "planner-gate")
        first = gateway_at(first_port, "gateway-first")
        peer_gateway = gateway_at(second_port, "gateway-peer")
        assert query("SELECT mode FROM hydra_web_gateway.completion_mode") == "native-worker"
        if EVIDENCED:
            evidence.observe_releases(query)

        def locate_build(occurrence=None):
            units = checked([systemctl, "list-units", "--plain", "--no-legend", "--state=running",
                             "hydra-build-*.service"])
            lines = units.splitlines()
            assert len(lines) <= 1, lines
            if lines:
                unit = lines[0].split()[0]
                assert occurrence is None or unit.endswith(f"-{occurrence}.service"), unit
                return build_gate(systemctl, unit)
            return None

        def await_builder(occurrence=None):
            def await_gated_build():
                if observed := locate_build(occurrence):
                    return observed
                latest = http(first_port)["jobset"]["latest"]
                if latest and latest["status"] in ("failed", "succeeded"):
                    raise AssertionError(f"run terminated before the managed build gate: {latest}")
                return None
            try:
                return until(await_gated_build, "the real managed Nix builder to open its FIFO")
            except RuntimeError:
                for port in (first_port, second_port):
                    print(f"gateway {port}: {http(port)}", file=sys.stderr)
                journalctl = Path(systemctl).with_name("journalctl")
                print(checked([journalctl, "--no-pager", "-n", "50", "-u", "hydra-executor-*",
                               "-u", "hydra-build-*"]), file=sys.stderr)
                raise

        def controller(label):
            log = work / f"{label}.log"
            with log.open("w") as stream:
                process = subprocess.Popen([gateway, "--reconcile", controller_config], env=environment,
                                           stdout=stream, stderr=subprocess.STDOUT)
            cleanup.callback(stop, process)
            until(lambda: "Hydra reconciliation started" in log.read_text(), "controller startup")
            return process

        # A winner must still refer to the exact same grant and physical occurrence.
        winner = f"""SELECT row_to_json(r)::text || ':' || encode(l.boundary, 'hex')
                || ':' || convert_from(l.occurrence, 'UTF8')
            FROM {LAUNCH_SCHEMA}.slot_grants AS g
            JOIN {LAUNCH_SCHEMA}.recoverable_grants AS r USING (request_id, generation, operation)
            JOIN {LAUNCH_SCHEMA}.launches AS l USING (request_id, generation, assignment)
            JOIN {LAUNCH_SCHEMA}.recoverable_requests AS q ON
                (q.request_id, q.generation, q.winning_operation) = (r.request_id, r.generation, r.operation)
            JOIN hydra_realization_registration.bindings AS b ON b.request_id = r.request_id"""
        claim_query = f"""SELECT encode(boundary, 'hex') || ':' || convert_from(occurrence, 'UTF8')
            FROM {LAUNCH_SCHEMA}.launches"""
        evaluation_query = f"SELECT request_id::text || ':' || held::text FROM {EVALUATION_SCHEMA}.slot_grants"
        form = Form(browser, PROJECT, JOBSET, until) if browser else None
        trigger = form.trigger if form else TRIGGER
        endpoint = form.endpoint if form else ("127.0.0.1", first_port)
        with socket.create_connection(endpoint, timeout=3) as disconnected:
            if form:
                disconnected.sendall(form.request)
            else:
                drop_trigger_reply(disconnected)
            invocation = until(lambda: query("SELECT invocation::text FROM hydra_jobset_run_registry.runs"),
                               "the first HTTP trigger committed without consuming its reply")
            if execution_host:
                # Read both listeners before starting the first controller.
                # The routed browser retains the first successful retry.
                if not routed_headless:
                    replay = http(second_port, trigger=True)
                    assert replay["replayed"] and str(replay["runId"]) == invocation
                for port in (first_port, second_port):
                    latest = http(port)["jobset"]["latest"]
                    assert str(latest["id"]) == invocation and latest["status"] not in ("failed", "succeeded")
                    time.sleep(1.5)
                assert not query(evaluation_query) and not query(claim_query)
                assert query(f"SELECT count(*) FROM {LAUNCH_SCHEMA}.slot_grants") == "0"
                assert not log_entries(producer_log) and not log_entries(dispatch_log)
                if routed_headless:
                    routed.host_cut("start-controller")
                else:
                    local = controller("controller-first")
                    if scheduler:
                        local, prepared = interrupt_issuance(work, query, controller, local)
            if detached:
                executor_pid, executor_unit = detached.observe_process()
                original_claim = query(claim_query)
                _, occurrence = original_claim.split(":")
                assert executor_unit.endswith(f"-{occurrence}.service"), executor_unit
                assert not log_entries(dispatch_log) and not Path(output).exists()
            else:
                pid, marker = await_builder()
            if evaluation_quota:
                until(lambda: query(evaluation_query) == f"{invocation}:false",
                      "the original PostgreSQL evaluation grant to settle")
            lease = query(f"SELECT state || ':' || (quiet_evidence IS NOT NULL)::text FROM {LAUNCH_SCHEMA}.launches")
            assert lease == "claimed:false", lease
            assert query(f"SELECT held::text FROM {LAUNCH_SCHEMA}.slot_grants") == "true"
            if EVIDENCED or (routed and routed.external):
                held = execution_snapshot(query)
                occurrence = check_held(held, invocation, profiles[0], trigger)
                assert locate_build(occurrence) == (pid, marker)
                if EVIDENCED and (external or scheduler):
                    evaluation = evidence.evaluation_snapshot(query, held, work)
                elif external:
                    original_claim = query(claim_query)
            if EVIDENCED:
                handoff = evidence.check_dispatch(query, worker_port, worker, environment, systemctl,
                                                  occurrence, held[3], checked)
                managed_worker.kill()
                managed_worker.wait(timeout=5)
            if headless or compete:
                original = query(winner)
                assert original and len(original.splitlines()) == 1
            if controller_loss:
                from ControllerLoss import exercise

                disconnected.close()
                return exercise(routed, controller, locate_build, (first_port, second_port),
                                (first, peer_gateway, evaluator_process, managed_worker),
                                browser, form, profiles, held, pid, marker)
            if routed_headless:
                routed.host_cut("crash-controller")
                assert execution_snapshot(query) == held
                assert locate_build(occurrence) == (pid, marker)
            elif headless:
                assert local.poll() is None
                local.kill()
                local.wait(timeout=5)
            first.kill()
            first.wait(timeout=5)

        root_identity = roots.stat().st_ino
        if routed:
            executor_replacement = None

            def during_pending():
                nonlocal executor_replacement
                executor_replacement = detached.await_restart(systemctl, executor_pid, executor_unit)
                assert routed.admin("primary", claim_query) == original_claim
                assert routed.admin("primary", f"SELECT held::text FROM {LAUNCH_SCHEMA}.slot_grants") == "true"
                assert not (boundary / f"{occurrence}.decision").exists(), "an unpublished route admitted work"
                assert not locate_build() and not log_entries(dispatch_log) and not Path(output).exists()

            def check_held_build(writer):
                assert execution_snapshot(lambda sql: routed.admin(writer, sql)) == held
                assert locate_build(occurrence) == (pid, marker)
                assert len(log_entries(dispatch_log)) == 1 and not Path(output).exists()

            routed.promote(second_port, peer_gateway, during_pending if detached else None,
                           check_held_build if external else None, trigger)
            if EVIDENCED or routed.external:
                assert execution_snapshot(query) == held, "promotion changed the held execution"
            assert query(f"SELECT held::text FROM {LAUNCH_SCHEMA}.slot_grants") == "true"
            if evaluation_quota:
                assert query(evaluation_query) == f"{invocation}:false"
            if external and EVIDENCED:
                assert evidence.evaluation_snapshot(query, held, work) == evaluation
        # Let the browser make the first successful retry through the reopened
        # gateway. A native POST must not repair a missing registration first.
        if form:
            form.unavailable()
            browser_gateway = gateway_at(first_port, "gateway-reopened")
            assert form.submit(replay=True) == int(invocation)
            assert execution_snapshot(query) == held, "browser replay changed the held execution"
        replay = http(second_port, trigger=True, payload=trigger)
        assert replay["durable"] and replay["replayed"] and str(replay["runId"]) == invocation, replay

        def reopen_gateway():
            replacement = browser_gateway if form else gateway_at(first_port, "gateway-reopened")
            same = http(first_port, trigger=True, payload=trigger)
            assert same == replay, (same, replay)
            if EVIDENCED or external:
                assert execution_snapshot(query) == held, "gateway replay changed the held execution"
            return replacement

        if external:
            # Use the original HTTP address again while the old writer is still offline.
            reopened = reopen_gateway()
        if compete:
            capacity.observe_reuse(query, LAUNCH_SCHEMA)
            submit_port, replay_port = (first_port, second_port) if external else (second_port, first_port)
            if form:
                other_form = Form(browser, PROJECT, "other", until)
                other_trigger = other_form.trigger
                assert other_trigger != trigger
                next_run = other_form.submit(replay=False)
            else:
                other_trigger = TRIGGER | {"triggerId": "competing"}
                receipt = http(submit_port, True, other_trigger, route=other_route)
                next_run = int(receipt["runId"])
                assert receipt["durable"] and not receipt["replayed"]
            assert next_run != int(invocation)
            if routed_headless:
                # Both gateways can serve the second receipt, but the first
                # controller host is gone and its replacement has not started.
                for port in (first_port, second_port):
                    latest = http(port, route=other_route)["jobset"]["latest"]
                    assert latest["id"] == next_run and latest["status"] not in ("failed", "succeeded")
                    time.sleep(1.5)
                assert query(evaluation_query) == f"{invocation}:false"
                assert query(claim_query) == original_claim and query(winner) == original
                assert query(f"SELECT count(*) FROM {LAUNCH_SCHEMA}.recoverable_requests") == "1"
                assert query(f"SELECT held::text FROM {LAUNCH_SCHEMA}.slot_grants") == "true"
                assert locate_build(occurrence) == (pid, marker)
                assert log_entries(producer_log) == ["launched"] and len(log_entries(dispatch_log)) == 1
                replacement = controller("controller-after-promotion")
            request = capacity.wait_for_refusal(work, query, LAUNCH_SCHEMA, next_run, until)
            assert query(winner) == original
            assert locate_build() == (pid, marker) and len(log_entries(dispatch_log)) == 1
            assert not Path(output).exists() and not Path(other_output).exists()

        if not external:
            reopened = reopen_gateway()
        if compete:
            repeated = http(replay_port, True, other_trigger, route=other_route)
            assert repeated["durable"] and repeated["replayed"] and int(repeated["runId"]) == next_run
        if detached:
            pid, marker = await_builder(occurrence)
            detached.assert_continued(systemctl, executor_pid, executor_replacement, executor_unit)
            assert query(claim_query) == original_claim, "the successor changed the original claim"
        assert locate_build() == (pid, marker), "recovery changed the physical builder"
        assert roots.stat().st_ino == root_identity, "recovery recreated the evaluator root directory"
        count = 2 if compete else 1
        assert len(log_entries(dispatch_log)) == 1 and log_entries(producer_log) == ["launched"] * count
        assert not Path(output).exists()

        def expect_mode_conflict(label, config, mode):
            expect_config_rejection(gateway, config, label, free_ports(1)[0],
                                    f"cannot use completion mode {mode}: different")

        altered = json.loads(json.dumps(web))
        altered["remote"]["realizationWorker"]["name"] = "different-worker"
        expect_mode_conflict("changed-worker", altered, "native-worker")
        if execution_host:
            incompatible = json.loads(json.dumps(web))
            del incompatible["remote"]["plannedRealization" if scheduler else "headlessReconciliation"]
            expect_mode_conflict("changed-reconciliation", incompatible, "native-worker")
        elif evaluation_quota:
            ordinary_evaluation = json.loads(json.dumps(web))
            del ordinary_evaluation["remote"]["evaluationAdmission"]
            expect_mode_conflict("ordinary-evaluation", ordinary_evaluation, "native-worker")
        if routed:
            fixed = json.loads(json.dumps(web))
            del fixed["remote"]["registry"]["postgresRoute"]
            fixed["remote"]["registry"]["postgres"] = {"service": routed.service, "serviceFile": service_file}
            expect_config_rejection(gateway, fixed, "fixed-connection", free_ports(1)[0],
                                    "PostgreSQL evidenced pool has a different pool or routing authority"
                                    if EVIDENCED else
                                    "PostgreSQL launch pool uses a different authority mode")
        elif not headless:
            ordinary = json.loads(json.dumps(web))
            del ordinary["remote"]["reservations"]
            del ordinary["remote"]["realizationWorker"]
            expect_mode_conflict("ordinary-mode", ordinary, "ordinary")

        if external and compete:
            grants = [f"{invocation}:false", f"{next_run}:false"]
            until(lambda: sorted(query(evaluation_query).splitlines()) == sorted(grants),
                  "both promoted evaluation grants to settle")
            assert query(claim_query) == original_claim, "competing jobset launched before the original joined"
            assert locate_build(occurrence) == (pid, marker) and len(log_entries(dispatch_log)) == 1
            assert not Path(other_output).exists()
        until(lambda: release_builder(marker), "the original Nix builder to accept release")
        expected_content = "managed build after gateway loss\n"

        if EVIDENCED:
            expected_content += evidence.await_join(boundary, occurrence, handoff, output, until)
            assert execution_snapshot(query) == held and not query(f"SELECT 1 FROM {LAUNCH_SCHEMA}.publications")
            assert not evidence.releases(query)
            assert not (work / "receiver" / output.lstrip("/")).exists()
            managed_worker = start(worker, worker_config, f"{bind}:{worker_port}", worker_port, "worker-reopened")

        def settled_state():
            return query(f"""SELECT g.held::text || ':' || l.state || ':' || convert_from(l.quiet_evidence, 'UTF8')
                FROM {LAUNCH_SCHEMA}.slot_grants AS g
                JOIN {LAUNCH_SCHEMA}.recoverable_grants AS r USING (request_id, generation, operation)
                JOIN {LAUNCH_SCHEMA}.launches AS l USING (request_id, generation, assignment)""")

        if headless:
            # The worker can finish the build while the exact decision remains outstanding.
            until(lambda: Path(output).exists(), "physical output with both controllers stopped")
            assert Path(output).read_text() == expected_content
            time.sleep(3)
            assert query(winner) == original
            assert query(f"SELECT state FROM {LAUNCH_SCHEMA}.recoverable_requests") == "pending"
            assert query(f"SELECT held::text FROM {LAUNCH_SCHEMA}.slot_grants") == "true"
            if EVIDENCED:
                # The receiver and dynamic preflight refer to this host's
                # store. Reopen the controller here without planner access.
                stop(planner_gate)
                stop(planner_process)
                local = controller("controller-after-worker-loss")
            else:
                (work / "start-peer").touch()

        if compete:
            claimed = f"""SELECT convert_from(occurrence, 'UTF8') FROM {LAUNCH_SCHEMA}.launches
                WHERE request_id = {request} AND state = 'claimed' AND quiet_evidence IS NULL"""
            occurrence = until(lambda: query(claimed), "the second request to claim a launch")
            other_pid, other_marker = until(lambda: locate_build(occurrence), "second jobset's own builder")
            assert other_pid != pid and not Path(other_output).exists()
            capacity.check_reuse(query, LAUNCH_SCHEMA, invocation, request)
            assert query(winner + f" WHERE b.invocation = {invocation}") == original
            if external:
                prior, competing = capacity.paired_executions(query, LAUNCH_SCHEMA, held)
                assert prior == settled_execution(held)
                assert check_held(competing, next_run, profiles[1], other_trigger) == occurrence
            until(lambda: release_builder(other_marker), "the second builder to accept release")

        until(lambda: settled_state().splitlines() == ["false:retired-claimed:whole-action-joined"] * count,
              "actual quiescence to retire every held grant")

        if headless:
            assert query(winner) == original
            assert query(f"SELECT state FROM {LAUNCH_SCHEMA}.recoverable_requests") == "succeeded"
            assert query(evaluation_query) == f"{invocation}:false"

        if EVIDENCED:
            publication = until(lambda: evidence.publication(query), "exact PostgreSQL publication")
            completed = execution_snapshot(query)
            evidence.check_settlement(held, completed, publication, output, work, receiver,
                                      nix, nix_store, environment, checked)
            evidence.reject_execution(worker, environment, handoff, "launch permission missing or ineligible")
            for process in (reopened, peer_gateway):
                stop(process)
            gateway_at(first_port, "gateway-after-publication")
            gateway_at(second_port, "peer-after-publication")
            assert http(first_port, trigger=True) == replay

        def success(port, *, route=ROUTE, run=None, path=output):
            latest = http(port, route=route)["jobset"]["latest"]
            if latest["status"] != "succeeded":
                return None
            build, = latest["builds"]
            assert str(latest["id"]) == (invocation if run is None else str(run)), latest
            assert build["status"] == "succeeded" and build["worker"] == "managed", build
            if EVIDENCED:
                assert build["publication"]["destination"] == "verified-receiver" and build["publication"]["retained"], build
            assert build["outputPath"] == path, build
            return (latest["id"], build["status"], build["outputPath"], build["worker"])

        recovered = until(lambda: success(first_port), "terminal status from reopened gateway")
        peer = until(lambda: success(second_port), "terminal status from peer")
        assert recovered == peer
        assert Path(output).read_text() == expected_content
        if compete:
            assert query(winner + f" WHERE b.invocation = {invocation}") == original
            assert len(query(winner + " WHERE q.state = 'succeeded'").splitlines()) == 2
            assert query(f"SELECT count(DISTINCT occurrence) FROM {LAUNCH_SCHEMA}.launches") == "2"
            for port in (first_port, second_port):
                until(lambda: success(port, route=other_route, run=next_run, path=other_output),
                      "second jobset visible on both gateways")
            assert Path(other_output).read_text() == expected_content
        assert query("SELECT count(*) FROM hydra_jobset_run_registry.runs") == str(count)
        assert query(f"SELECT count(*) FROM {LAUNCH_SCHEMA}.launches") == str(count)
        assert query(f"SELECT count(*) FROM {LAUNCH_SCHEMA}.slot_grants") == str(count)
        assert len(log_entries(dispatch_log)) == count and log_entries(producer_log) == ["launched"] * count
        assert managed_worker.poll() is None, "the managed worker exited"
        if EVIDENCED:
            assert evidence.publication(query) == publication
            assert execution_snapshot(query) == completed
            assert evidence.releases(query) == [held[4]]
            for suffix in ("decision", "quiescence"):
                assert list(boundary.glob(f"*.{suffix}")) == [boundary / f"{occurrence}.{suffix}"]
        if EVIDENCED and scheduler:
            assert local.poll() is None and query(SETTLED_PROPOSAL) == prepared
            assert query("SELECT count(*) FROM hydra_grant_proposals.calls") == "1"
            assert query("SELECT convert_from(name, 'UTF8') FROM hydra_grant_proposals.scopes") == (
                "native-realization/" + POOL)
            key = f"{held[3]['request_id']}/{held[3]['generation']}"
            assert log_entries(work / "submitted") == log_entries(work / "selected") == [key]
            assert {line.split()[0] for line in log_entries(work / "empty-plans")} == {key}
            assert evidence.evaluation_snapshot(query, held, work) == evaluation
            run = json.loads(bytes.fromhex(held[0]["binding"][2:]))
            epoch = run["producer"]["historyEpoch"]
            route = f"{ROUTE}/runs/{epoch}/{invocation}"

            def historical(port):
                detail = http(port, route=route)
                assert detail["epoch"] == epoch and str(detail["run"]["id"]) == invocation
                build, = detail["run"]["builds"]
                assert build["selection"] == {"name": ["job"], "output": "out"}
                assert build["derivationPath"] == profiles[0]["derivationPath"]
                assert build["status"] == "succeeded" and build["worker"] == "managed"
                assert build["publication"]["destination"] == "verified-receiver"
                return build

            reference = json.loads(bytes.fromhex(publication["retention_reference"][2:]))
            assert reference["destination"] == "verified-receiver"
            assert reference["directory"] == str(work / "publication-roots")
            assert reference["key"] == f"native-publication-81-{held[3]['request_id']}-0-0"
            manifest = work / "publication-roots" / (reference["key"] + ".json")
            retained = json.loads(manifest.read_bytes())
            assert retained["identity"] == reference["identity"] and retained["rootPaths"] == [output]
            current = historical(first_port)
            assert current["publication"]["retained"] and current["outputPath"] == output
            stop(local)
            manifest.with_suffix(".root-0").unlink()
            for port in (first_port, second_port):
                assert http(port, trigger=True) == replay
                missing = historical(port)
                assert not missing["publication"]["retained"] and missing.get("outputPath") is None
            assert (work / "receiver" / output.lstrip("/")).read_text() == expected_content
            assert execution_snapshot(query) == completed and evidence.publication(query) == publication
            assert evidence.releases(query) == [held[4]]
        elif headless:
            local = controller("controller-reopened")
            next_run = contend(psql, query_env, query, first_port)
            if scheduler:
                binding = ("SELECT request_id || '/0' FROM hydra_realization_registration.bindings "
                           f"WHERE invocation = {next_run}")
                key, = until(lambda: query(binding), "second registration to commit").splitlines()

                def peers():
                    return {row.split()[1] for row in log_entries(work / "empty-plans") if row.startswith(key + " ")}

                until(lambda: len(peers()) == 2, "both hosts offering the second registered generation")
                assert query("SELECT count(*) FROM hydra_grant_proposals.calls") == "1"
                assert query(f"SELECT count(*) FROM {LAUNCH_SCHEMA}.slot_grants") == "1"
                (work / "allow-plan").touch()
            until(lambda: settled_state().splitlines() == ["false:retired-claimed:whole-action-joined"] * 2,
                  "both requests to settle")
            assert query(winner + f" WHERE b.invocation = {invocation}") == original
            assert len(query(winner + " WHERE q.state = 'succeeded'").splitlines()) == 2
            assert query(f"SELECT count(DISTINCT occurrence) FROM {LAUNCH_SCHEMA}.launches") == "2"
            assert query(f"SELECT count(*) FROM {LAUNCH_SCHEMA}.launches") == "2"
            assert query(f"SELECT count(*) FROM {LAUNCH_SCHEMA}.slot_grants") == "2"
            assert query("SELECT count(*) FROM hydra_jobset_run_registry.runs") == "2"
            grants = [f"{invocation}:false", f"{next_run}:false"]
            until(lambda: sorted(query(evaluation_query).splitlines()) == sorted(grants),
                  "both evaluation grants to settle")
            if scheduler:
                assert query("SELECT count(*) FROM hydra_grant_proposals.calls") == "2"
                until(lambda: len(query(SETTLED_PROPOSAL).splitlines()) == 2, "both proposals settled")
                assert prepared in query(SETTLED_PROPOSAL).splitlines()
                actual = query("SELECT request_id || '/' || generation FROM hydra_grant_proposals.calls")
                assert set(actual.splitlines()) == set(log_entries(work / "selected"))
            invocation = str(next_run)
            for port in (first_port, second_port):
                result = until(lambda: success(port), "second invocation to become visible")
                assert result == (next_run, "succeeded", output, "managed"), result
            # The second command can reuse the cached output.
            assert len(log_entries(dispatch_log)) == 2 and log_entries(producer_log) == ["launched"] * 2
            assert local.poll() is None and managed_worker.poll() is None
        if external and compete:
            completed = settled_execution(held), settled_execution(competing)
            assert capacity.paired_executions(query, LAUNCH_SCHEMA, held) == completed
        if routed:
            routed.assert_old_writer_untouched()
            if external and EVIDENCED:
                # The former primary can answer SQL again. A replay alone could
                # succeed on its stale copy, which still lacks the publication.
                for port in (first_port, second_port):
                    assert http(port, trigger=True) == replay
                    assert success(port) == recovered
                assert evidence.publication(query) == publication
                assert evidence.releases(query) == [held[4]]
                assert evidence.evaluation_snapshot(query, held, work) == evaluation
                evidence.check_settlement(held, completed, publication, output, work, receiver,
                                          nix, nix_store, environment, checked)
            elif external:
                # The old writer is reachable again but never saw the second jobset.
                assert http(second_port, trigger=True, payload=trigger) == replay
                assert http(first_port, True, other_trigger, route=other_route) == repeated
                if form:
                    form.completed(invocation, profiles[0])
                    other_form.completed(next_run, profiles[1])
                    assert other_form.submit(replay=True) == next_run
                    (work / "browser-replayed").touch()
            if EVIDENCED or routed.external:
                def old_query(sql):
                    return routed.admin("primary", sql)

                assert execution_snapshot(old_query) == held
                if external and EVIDENCED:
                    assert evidence.evaluation_snapshot(old_query, held, work) == evaluation
                if EVIDENCED:
                    assert not evidence.releases(old_query) and not evidence.publication(old_query)
                    assert execution_snapshot(query) == completed, "writer restart changed the successor settlement"
                else:
                    assert capacity.paired_executions(query, LAUNCH_SCHEMA, held) == completed
                    if routed_headless:
                        assert replacement.poll() is None
                        (work / "replacement-settled").touch()
        if replacement_ip:
            from Replacement import save
            save(work, query, routed.route_history(), completed, (form, other_form), (replay, repeated))
        if detached:
            assert query(claim_query) == original_claim, "settlement changed the original claim"


if __name__ == "__main__":
    directory = Path(os.environ["TMPDIR"]).resolve(strict=True)
    try:
        run(directory, *sys.argv[1:])
    except BaseException:
        for logfile in sorted(directory.glob("*.log")):
            print(f"{logfile.name}:\n{logfile.read_text()[-6500:]}", file=sys.stderr)
        raise
    if EVIDENCED:
        print("Replacement recovered one detached Nix result, settled the grant and retained the exact publication")
    elif os.getenv("HYDRA_FIXTURE_HEADLESS_HOST"):
        print("Recovery and concurrent registration passed with two headless reconcilers")
    else:
        print("Two native gateways recovered a held PostgreSQL grant and its managed Nix occurrence")
