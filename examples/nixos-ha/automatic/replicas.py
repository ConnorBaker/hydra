# The listeners and reconcilers have no shared filesystem. Both use the
# same worker, evaluator and PostgreSQL authority through their local proxies.
import re

state = tools["state"]
nix, nix_store = tools["nix"], tools["nixStore"]
jobs = tools["jobs"]
boundary = f"{state}/execution"
journal = f"{state}/reports.sqlite"
inputs = "http://evaluator:5000"
selection = dict(name=["ci", "job"], output="out")
curl = [tools["curl"], "-sS", "--max-time", "15"]
build_schema = "hydra_reserved_evidenced"
apps = (first, second)
competing = lose_grantor != ""
victim, survivor = (second, first) if lose_grantor == "second" else (first, second)
gateway_service = "hydra-managed-gateway" if managed_journal else "listener"
worker_service = "hydra-managed-worker" if managed_journal else "worker"
evaluator_service = "hydra-managed-evaluator" if managed_journal else "evaluator"
evaluator_stack = (evaluator_service, "nix-serve", "haproxy") if managed_journal else (evaluator_service, "nix-serve")


def save(node, name, data):
    node.succeed("umask 077; " + shlex.join(["printf", "%s", json.dumps(data)]) + f" > {state}/{name}.json")


def invalid(node, paths):
    command = [nix_store, "--store", "local", "--check-validity", "--print-invalid", "--", *paths]
    return set(node.succeed(shlex.join(command)).splitlines())


def check_proxy(node, address):
    cmd = shlex.join(["env", "PGSERVICEFILE=" + tools["services"], tools["psql"], "-XAtqw", "service=writer",
                      "-c", "SELECT host(inet_server_addr()), host(inet_client_addr())"])
    node.wait_until_succeeds(f'test "$({cmd})" = "{addresses[leader]}|{address}"', timeout=timeout)


def detail(name):
    return shlex.join(curl + ["-f", "-H", "Accept: application/json", f"{browser}/jobset/demo/{name}"])


with subtest("Independently stage the two signed derivations on both application hosts"):
    for node, label in ((first, "first"), (second, "second"), (worker, "worker"), (evaluator, "evaluator")):
        node.wait_for_unit("multi-user.target", timeout=timeout)
        node.wait_for_unit("nix-daemon.socket", timeout=timeout)
        if managed_journal or label != "evaluator":
            check_proxy(node, addresses[label])
    key = cache_signer(evaluator, nix, tools.get("cacheSecretKeyFile", f"{state}/cache.key"))
    evaluator.succeed("systemctl start nix-serve")
    keys = cache_keys(worker, nix, state, "worker-base", key)
    worker.succeed(shlex.join(["printf", "%s\\n", "extra-trusted-public-keys = " + " ".join(keys)])
                   + " > /run/retained-trust.conf")
    artifacts = {}
    for name, source in jobs.items():
        drv = evaluator.succeed(f"{nix}-instantiate --store daemon {source} -A ci.job").strip()
        output = evaluator.succeed(f"{nix_store} --store local -q --outputs {drv}").strip()
        refs = evaluator.succeed(f"{nix_store} --store local -q --references {drv}").splitlines()
        dependency, = [path for path in refs if path.endswith("-patroni-input")]
        paths = (drv, dependency, output)
        assert invalid(evaluator, paths) == {output} and invalid(worker, paths) == set(paths)
        for app in apps:
            app.wait_until_succeeds(shlex.join(curl + ["-f", inputs + "/nix-cache-info"]), timeout=timeout)
            assert invalid(app, paths) == set(paths)
            app.succeed(shlex.join([nix, "copy", "--derivation", "--from", inputs, "--to", "local",
                                    "--option", "extra-trusted-public-keys", key, drv]), timeout=timeout)
            assert invalid(app, paths) == {output}
        artifacts[name] = paths
    assert set(artifacts["original"]).isdisjoint(artifacts["fresh"])
    worker.succeed(f"echo {artifacts['original'][2]} > /run/original-output && systemctl start hold-output")
    worker.wait_until_succeeds("test -e /run/holding-output", timeout=timeout)


with subtest("Two live browser and gateway stacks share the worker and admission histories"):
    journal_id = "journal"
    if managed_journal:
        provision = ["hydra-lean-evaluator", "--provision-journal", "/etc/hydra-managed/provision.json"]
        journal_id = evaluator.succeed(shlex.join(provision), timeout=timeout).strip()
        assert re.fullmatch("hydra-journal-v1:[0-9a-f]{64}", journal_id)
        status, message = evaluator.execute(shlex.join(provision) + " 2>&1", timeout=timeout)
        assert status and "existing PostgreSQL evaluator history" in message, message
        journal_file = tools.get("journalAuthorityFile", f"{state}/journal-authority")
        # A legacy alias cannot substitute for a provisioned marker, even on the reconciler.
        for host, service in ((evaluator, evaluator_service), (first, gateway_service), (second, "hydra-reconciler")):
            if "journalAuthorityFile" in tools:
                # Even a valid previous local copy cannot replace a missing credential.
                host.succeed(f"umask 077; echo {journal_id} > {state}/journal-authority")
                host.fail(f"systemctl start {service}")
                host.succeed(f"systemctl stop {service} && rm {state}/journal-authority")
            host.succeed(f"umask 077; echo journal > {journal_file}")
            host.fail(f"systemctl start {service}")
            host.succeed(f"systemctl stop {service} && journalctl -u {service} | grep -F 'invalid journal identity'")
            host.succeed(f"umask 077; echo {journal_id} > {journal_file}")
        if "journalAuthorityFile" in tools:
            for app in apps:
                app.succeed(f'test -d {state} && test -z "$(ls -A {state})"')
            worker.succeed(f"test ! -e {journal_file} && test ! -e {tools['cacheSecretKeyFile']}")
        worker.succeed(shlex.join([tools["worker"], "--init-managed-nix", boundary]))
        for app in apps:
            app.fail("systemctl is-active --quiet hydra-reconciler")
    else:
        args = ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"]
        save(evaluator, "evaluator", dict(
            iets=tools["iets"], sqlite=tools["sqlite"], journal=journal,
            profiles=[dict(key=k, source=v, evaluationArgs=args) for k, v in jobs.items()]))
        registry = dict(backend="postgres", executable=tools["psql"],
                        postgres=dict(service="writer", serviceFile=tools["services"]))
        quota = dict(pool="builds", slots=1)
        dynamic = dict(key="dynamic", originStore="local", targetStore="local", systems=[tools["system"]])
        save(worker, "worker", dict(
            nix=nix, nixStore=nix_store,
            ledger=registry | quota | dict(durableLaunches=True, evidencedResults=True),
            managedNix=dict(directory=boundary, systemdRun=tools["systemdRun"]),
            launchScopes=[dynamic | dict(derivationCache=inputs, storeDir="/nix/store")]))
        worker.succeed(shlex.join([tools["worker"], "--init-managed-nix", boundary]))
        remote = dict(
            headlessReconciliation=True, registry=registry,
            evaluator=dict(authority=journal_id, host=addresses["evaluator"], port=20060, iets=tools["iets"]),
            profiles=[dict(project="demo", jobset=k, profile=k) for k in jobs],
            evaluationAdmission=dict(pool="evaluations", slots=1), reservations=quota,
            realizationWorker=dict(name="managed", host=addresses["worker"], port=20070, dynamicScope=dynamic))
        gateway = dict(
            tools=dict(iets=tools["iets"], nix=nix, nixStore=nix_store, store="local", storeDir="/nix/store"),
            jobsets=[dict(project="demo", name=k, source=v, evaluationArgs=args, selections=[selection])
                     for k, v in jobs.items()], remote=remote)
        for app in apps:
            save(app, "gateway", gateway)
            save(app, "reconciler", gateway | {"remote": remote | {"registry": registry | {"executable": tools["trace"]}}})
            app.fail("systemctl is-active --quiet hydra-reconciler")
    for node, service, port in ((evaluator, evaluator_service, 20060), (worker, worker_service, 20070),
                                (first, gateway_service, 18090), (second, gateway_service, 18090)):
        node.succeed(f"systemctl start {service}")
        node.wait_for_open_port(port, timeout=timeout)
    if managed_journal:
        config = json.loads(evaluator.succeed(f"cat {state}/evaluator.json"))
        assert config["prelaunchAuthority"] == journal_id and "sqlite" not in config and "journal" not in config
        assert config["postgresJournal"] == dict(service="writer", serviceFile=tools["services"], epoch=0)
        assert all(p["bindingDescriptor"] == {"managedExecution": "systemd-cgroup-v2"} for p in config["profiles"])
        commands = ["hydra-lean-evaluator", "--serve-postgres", f"{state}/crossed.json", "127.0.0.1:20061"]
        save(evaluator, "crossed", config | {"postgresJournal": config["postgresJournal"] | {"epoch": 1}})
        status, message = evaluator.execute(shlex.join(commands) + " 2>&1", timeout=timeout)
        assert status and "wrong or stale PostgreSQL evaluator history" in message, message
        local = [json.loads(app.succeed(f"cat {state}/gateway.json")) for app in apps]
        assert local[0] == local[1]
        remote_config = local[0]["remote"]
        assert remote_config["evaluator"]["authority"] == journal_id
        assert remote_config["registry"]["backend"] == "postgres" and remote_config["headlessReconciliation"]
        assert all(p["managedExecution"] for p in remote_config["profiles"])
    for app in apps:
        app.wait_until_succeeds(shlex.join(curl + ["-f", "-H", "Host: " + browser.split("//")[1],
                                                  "http://127.0.0.1:3004/jobset/demo/original"]), timeout=timeout)
    first.wait_until_succeeds(owns, timeout=timeout)
    second.fail(owns)
    evaluator.wait_until_succeeds(detail("original"), timeout=timeout)


def signal(event):
    evaluator.succeed(f"touch /run/{event}")


def response(event, limit=timeout):
    try:
        # The final response can outlive the process that renamed it.
        evaluator.wait_until_succeeds(
            f"test -s /run/{event} || ! systemctl is-active --quiet forms", timeout=limit)
        return json.loads(evaluator.succeed(f"cat /run/{event}"))
    except Exception:
        print(evaluator.succeed("journalctl -u forms --no-pager"))
        raise


def receipt(name, trigger, conflict=False):
    url = f"http://127.0.0.1:18090/api/v1/jobsets/demo/{name}/trigger"
    result = survivor.succeed(shlex.join(curl + ["--json", json.dumps(trigger), "-w", "\\n%{http_code}", url]))
    body, code = result.strip().rsplit("\n", 1)
    parsed = json.loads(body)
    if conflict:
        assert code == "409" and parsed["code"] == "trigger_conflict"
    else:
        assert code == "202" and parsed["accepted"] and parsed["durable"] and parsed["replayed"]
    return parsed


def blob(value):
    assert value.startswith("\\x")
    return bytes.fromhex(value[2:])


# Read all nine relations in one statement, including any unmatched rows.
tables = [
    "hydra_jobset_run_registry.runs", "hydra_realization_registration.bindings",
    "hydra_reserved_evaluation.recoverable_requests", "hydra_reserved_evaluation.recoverable_grants",
    "hydra_reserved_evaluation.slot_grants", "hydra_reserved_evidenced.recoverable_grants",
    "hydra_reserved_evidenced.slot_grants", "hydra_reserved_evidenced.launches",
    "hydra_reserved_evidenced.recoverable_requests",
]
inventory = "SELECT json_build_array(" + ", ".join(
    f"(SELECT json_agg(t ORDER BY {'invocation' if i < 2 else 'request_id'}) FROM {table} t)"
    for i, table in enumerate(tables)
) + ")"


def snapshot(count):
    records = json.loads(query(leader, inventory))
    assert all(len(group) == count for group in records)
    return records


def reports(member=None):
    if managed_journal:
        # Use a read-only projection even on replicas. The protected application port requires a writer.
        pin, entries = json.loads(query(leader if member is None else member, """
            SELECT json_build_array(
              (SELECT json_build_array(convert_from(identity, 'UTF8'), convert_from(target, 'UTF8')::json,
                                       epoch, cap) FROM hydra_evaluation_journal.authority WHERE singleton),
              (SELECT json_agg(e ORDER BY invocation, number, ordinal) FROM (
                SELECT invocation, number, ordinal, next_ordinal, prelaunch, encode(source, 'hex') AS source,
                       encode(report, 'hex') AS report, encode(outcome, 'hex') AS outcome
                  FROM hydra_evaluation_journal.attempts FULL JOIN hydra_evaluation_journal.reports
                  USING (invocation, number)
              ) e))
        """))
        assert pin == [journal_id, ["writer", tools["services"]], 0, None], pin
        assert entries and all(row["prelaunch"] is False and row["outcome"] for row in entries)
        return entries
    assert member is None
    return json.loads(evaluator.succeed(shlex.join([tools["sqlite"], "-readonly", "-json", "-cmd", ".timeout 5000",
        journal, """SELECT invocation, number, ordinal, next_ordinal, hex(source) AS source, hex(report) AS report,
                    hex(outcome) AS outcome FROM hydra_eval_attempts LEFT JOIN hydra_eval_reports USING (invocation, number)
                    ORDER BY invocation, number, ordinal"""])))


def active(node, *units):
    ids = [node.succeed("cat /proc/sys/kernel/random/boot_id")]
    for unit in units:
        uid = node.succeed(f"systemctl is-active --quiet {unit} && systemctl show -P InvocationID {unit}").strip()
        assert len(uid) == 32
        ids.append(uid)
    return ids


frontend = ("keepalived", "haproxy", "hydra-browser", gateway_service)
stack = (*frontend, "hydra-reconciler")


def cohort():
    # A reboot or early promotion invalidates this run. Never let a probe
    # boot a missing machine or rediscover a different original primary.
    for node in (*dbs.values(), *apps, evaluator):
        assert node.is_up() and node.process is not None and node.process.poll() is None
    databases = []
    for name, node in dbs.items():
        databases.append((active(node, "etcd", "patroni"), query(name,
            "SELECT system_identifier, pg_postmaster_start_time(), pg_is_in_recovery() FROM pg_control_system()")))
    assert one(dbs, "primary") == leader and one(dbs, "sync") == synced
    assert query(leader, f"SELECT {sync_sql} AND (SELECT count(*){streaming}) = 2") == "t"
    lease = None
    if writer_loss or worker_reboot or competing:
        cluster, record = leader_key(leader)
        lease = (cluster, record["lease"], record["create_revision"])
    first.succeed(owns)
    second.fail(owns)
    return (databases, lease, active(first, *frontend), active(second, *frontend),
            active(evaluator, *evaluator_stack))


def ready_to_submit():
    assert worker.is_up() and worker.process is not None and worker.process.poll() is None
    return cohort(), active(worker, worker_service, "haproxy")


def surviving():
    assert one(dbs, "primary") == leader and query(leader, "SELECT " + sync_sql) == "t"
    # A hot standby can retain a checkpoint from the previous timeline.
    timeline = ("CASE WHEN pg_is_in_recovery() THEN (SELECT received_tli FROM pg_stat_wal_receiver) "
                "ELSE timeline_id END" if writer_loss else "timeline_id")
    return (active(survivor, *stack), active(evaluator, *evaluator_stack),
            active(worker, worker_service, "haproxy"),
            [query(name, f"SELECT system_identifier, {timeline}, pg_postmaster_start_time(), pg_is_in_recovery() "
                         "FROM pg_control_system(), pg_control_checkpoint()") for name in dbs])


def observed_pending(app, grant, directory=state):
    # Successful psql transcripts belong exclusively to the reconciler.
    # Require a pending, charged dispatch and its exact key in one transcript.
    request_id = grant["request_id"]
    answer = f"{grant['operation']}:{grant['claimant']}:{grant['assignment']}:{blob(grant['descriptor']).hex()}"
    app.wait_until_succeeds(
        f"for f in {directory}/poll-*.done; do "
        f"grep -Eqx '[[:space:]]*{answer}[[:space:]]*' \"$f\" && "
        f"grep -Fq 'FROM {build_schema}.recoverable_requests AS r' \"$f\" && "
        f"grep -Fq '(r.request_id, r.generation) = ({request_id}, 0)' \"$f\" && exit 0; done; exit 1",
        timeout=timeout)


def joined_history(entries):
    nonces = set()
    for row in entries:
        unit = json.loads(bytes.fromhex(row["outcome"]))["unit"]
        match = re.fullmatch(r"hydra-iets-([0-9a-f]{32})[.]service", unit)
        assert match is not None and match[1] not in nonces, unit
        nonces.add(match[1])
    files = evaluator.succeed(f"cd {state}/capture && sha256sum *.joined.json")
    digests = {path: digest for digest, path in (line.split() for line in files.splitlines())}
    assert set(digests) == {f"{nonce}.joined.json" for nonce in nonces}
    return digests


def held():
    assert query(leader, "SELECT count(*) FROM public.releases") == "0"
    worker.succeed(f"test ! -e {artifacts['original'][2]} && test ! -e {boundary}/{occurrence}.quiescence")
    return (snapshot(1), reports(), active(worker, *units), worker.succeed(f"cat {boundary}/{occurrence}.decision"))


redirect = "journalctl -u haproxy -o cat | grep -F 'status=303 method=POST path=/jobset/demo/original'"


def audit_releases():
    query(leader, f"""
        CREATE TABLE public.releases (prior json);
        GRANT INSERT ON public.releases TO hydra_registry;
        CREATE FUNCTION public.record_release() RETURNS trigger LANGUAGE plpgsql AS $$
        BEGIN
          INSERT INTO public.releases VALUES (row_to_json(OLD));
          RETURN NULL;
        END;
        $$;
        CREATE TRIGGER release_history AFTER UPDATE OF held ON {build_schema}.slot_grants
          FOR EACH ROW WHEN (OLD.held AND NOT NEW.held) EXECUTE FUNCTION public.record_release();
    """)


if competing:
    with subtest("Start both reconcilers before accepting any trigger"):
        audit_releases()
        coordinators = start_coordinators()


with subtest("Render the original form and verify both application hosts and the original database roles"):
    baseline = ready_to_submit()
    evaluator.succeed(f"systemd-run --unit=forms {tools['client']} {browser} --preflight")
    rendered = response("rendered", timedelta(seconds=35))
    assert ready_to_submit() == baseline, "original cohort changed while rendering the form"


with subtest("Lose the committed redirect and wait for the original claim"):
    signal("submit-original")
    token = response("submitted")
    assert token == rendered
    first.wait_until_succeeds(redirect, timeout=timeout)
    second.fail(redirect)
    registered = json.loads(query(leader, rows))
    assert blob(registered["trigger_id"]).decode() == token["triggerId"]
    signal("discard")
    assert response("discarded")
    if competing:
        split_progress()
    else:
        audit_releases()
        first.succeed("systemctl start hydra-reconciler")
    until(leader, f"EXISTS (SELECT FROM {build_schema}.launches WHERE state='claimed')")
    until(leader, "EXISTS (SELECT FROM hydra_reserved_evaluation.slot_grants WHERE NOT held)")
    initial = snapshot(1)
    assert initial[0] == [registered]
    grant, charge, launch, request = [group[0] for group in initial[5:]]
    rid = grant["request_id"]
    assert rid == charge["request_id"] == launch["request_id"] == request["request_id"]
    assert grant["assignment"] == launch["assignment"] == 0 and launch["state"] == "claimed"
    assert request["winning_operation"] == grant["operation"] == charge["operation"] == 0
    assert charge["held"] and request["state"] == "pending" and launch["quiet_evidence"] is None
    occurrence = f"{rid}-0-0"
    scope = worker.succeed(f"cat {boundary}/boundary.json").strip()
    lineage = query(leader, f"SELECT encode(uuid_send(lineage), 'hex') FROM {build_schema}.slot_pool")
    assert json.loads(worker.succeed(f"cat {boundary}/ledger.json")) == [scope, [build_schema, lineage]]
    assert blob(launch["boundary"]).decode() == scope and blob(launch["occurrence"]).decode() == occurrence
    suffix = "-".join(map(str, json.loads(scope))) + "-" + occurrence + ".service"
    units = ["hydra-" + role + "-" + suffix for role in ("executor", "build")]
    for unit in units:
        worker.wait_until_succeeds(f"systemctl is-active --quiet {unit}", timeout=timeout)
    if competing:
        verify_writes(leader, initial)
        survivor.succeed(f"unlink {state}/barrier")
    observed_pending(first, grant)
    original = held()
    assert original[0] == initial and len(original[1]) == 1
    first_join = joined_history(original[1]) if managed_journal else {}
    assert json.loads(original[3]) == dict(
        request=str(rid), generation="0", assignment="0", operation="0", claimant=str(grant["claimant"]),
        descriptor=blob(grant["descriptor"]).decode(), decision="admitted-bound-join")


with subtest("Both reconcilers observe the same held assignment on the original writer"):
    if not competing:
        second.succeed("systemctl start hydra-reconciler")
    observed_pending(second, grant)
    prior = capture_writer() if writer_loss else None
    cut = query(leader, "SELECT pg_current_wal_flush_lsn()")
    for name in (synced, other):
        until(name, f"pg_is_in_recovery() AND pg_last_wal_replay_lsn() >= '{cut}'")
        assert json.loads(query(name, inventory)) == initial
        if managed_journal:
            assert reports(name) == original[1]
        if competing:
            verify_writes(name, initial)
    lifetime = surviving()
    form_client = active(evaluator, "forms")
    assert held() == original
    active(first, *stack)
    first.succeed(owns)
    second.fail(owns)
    first.succeed(redirect)
    second.fail(redirect)
    if worker_reboot:
        retained_worker, unchanged, registration = reboot_joined_worker()
        lifetime = surviving()
    else:
        started = time.monotonic()
        if competing:
            before_cut()
        if gateway_stall:
            with subtest("Stop the active gateway process while its browser still serves static assets"):
                original_processes = stall_gateway()
        else:
            victim.crash()
            assert not victim.booted and victim.process is not None and victim.process.poll() is not None
        if competing:
            after_cut()
        if prior is not None:
            leader, sync_sql = promote(prior, cut)
            lifetime = recovered(lifetime, prior)
        survivor.wait_until_succeeds(owns, timeout=timeout)
        evaluator.wait_until_succeeds(detail("original"), timeout=timeout)
        signal("retry")
        assert response("retried") == registered["invocation"]
        replay_trace = redirect + (" | wc -l | grep -x 2" if survivor is first else "")
        survivor.wait_until_succeeds(replay_trace, timeout=timeout)
        registration = receipt("original", token)
        assert registration["runId"] == registered["invocation"]
        receipt("original", token | {"force": True}, conflict=True)
        assert held() == original and surviving() == lifetime
        if gateway_stall:
            stalled_gateway(original_processes)
        print(f"Original registration replayed via {browser} after {time.monotonic() - started:.2f}s")


def settled(name, count):
    evaluator.wait_until_succeeds(detail(name) + " | " + shlex.join([
        tools["jq"], "-e", '.latest.status == "succeeded"',
    ]), timeout=timeout)
    for schema in ("hydra_reserved_evaluation", build_schema):
        until(leader, f"(SELECT count(*) FROM {schema}.slot_grants WHERE NOT held) = {count}")
    assert query(leader, "SELECT count(*) FROM public.releases") == str(count)
    assert query(leader, f"SELECT count(*) FROM {build_schema}.publications") == "0"
    assert len(reports()) == count
    return snapshot(count)


def verify(records, name, trigger, registration):
    drv, dependency, output = artifacts[name]
    invocation = registration["runId"]
    run, intent, attempt, evaluation, evaluation_slot = [
        next(row for row in group if row[column] == invocation)
        for group, column in zip(records[:5], ["invocation"] * 2 + ["request_id"] * 3, strict=True)
    ]
    request_id = intent["request_id"]
    grant, slot, launch, request = [
        next(row for row in group if row["request_id"] == request_id) for group in records[5:]
    ]
    assert blob(run["trigger_id"]).decode() == trigger["triggerId"]
    assert int(intent["attempt"]) == int(intent["ordinal"]) == 0
    assert json.loads(blob(intent["name"])) == selection["name"] and blob(intent["selection"]) == b"out"
    producer = json.loads(blob(run["binding"]))["producer"]
    source = bytes(producer["journalSource"])
    assert json.loads(blob(evaluation["descriptor"])) == dict(
        invocation=str(invocation), attempt="0", authority=journal_id,
        profile=name, profileBinding=source.decode(), operation=producer["operation"])
    entry, = [row for row in reports() if int(row["invocation"]) == invocation]
    assert int(entry["next_ordinal"]) == 1 and int(entry["number"]) == int(entry["ordinal"]) == 0
    assert bytes.fromhex(entry["source"]) == b"\0hydra.jobset-operation.v1" + bytes(producer["operation"]) + source
    outcome = json.loads(bytes.fromhex(entry["outcome"]))
    if managed_journal:
        assert producer["authority"] == journal_id
        assert outcome["managedIets"] == 1 and outcome["outcome"] == "completed"
        assert outcome["invocation"] == str(invocation) and outcome["attempt"] == "0"
        assert bytes(outcome["source"]) == bytes.fromhex(entry["source"])
        match = re.fullmatch(r"hydra-iets-([0-9a-f]{32})[.]service", outcome["unit"])
        assert match is not None
        joined = json.loads(evaluator.succeed(f"cat {state}/capture/{match[1]}.joined.json"))
        assert joined == dict(version=1, authority=journal_id, invocation=str(invocation), attempt="0",
                              source=outcome["source"], provider="iets", unit=outcome["unit"], reportCount=1, exitCode=0)
    else:
        assert outcome == "completed"
    job = json.loads(bytes.fromhex(entry["report"]))
    assert job["attrPath"] == selection["name"] and job["drvPath"] == drv and job["outputs"]["out"] == output
    assert json.loads(blob(intent["evidence"])) == {"derivationPath": drv, "outputs": [["out", output]]}

    for item in (attempt, evaluation, evaluation_slot, grant, slot, launch, request):
        assert item["generation"] == 0
    assert not evaluation_slot["held"] and not slot["held"]
    assert attempt["state"] == "succeeded"
    assert attempt["winning_operation"] == evaluation_slot["operation"] == evaluation["operation"]
    assert request["state"] == "succeeded" and request["winning_operation"] == grant["operation"] == slot["operation"] == 0
    assert launch["assignment"] == grant["assignment"] == 0 and launch["state"] == "retired-claimed"
    assert blob(launch["quiet_evidence"]) == b"whole-action-joined"
    assert blob(launch["boundary"]).decode() == scope and blob(launch["occurrence"]).decode() == f"{request_id}-0-0"
    native = json.loads(blob(request["success_reference"]))
    descriptor = blob(grant["descriptor"]).decode()
    assert native["binding"] == dict(
        request=str(request_id), generation="0", operation="0", claimant=str(grant["claimant"]),
        assignment=0, descriptor=descriptor)
    assert json.loads(descriptor.removeprefix("hydra-realization:1:")) == dict(
        profile="dynamic", originStore="local", targetStore="local", storeDir="/nix/store",
        derivationPath=drv, outputName="out", outputPath=output)
    result = native["result"]
    assert (result["derivationPath"], result["outputName"], result["path"]) == (drv, "out", output)
    paths = json.loads(worker.succeed(shlex.join([
        nix, "--store", "local", "path-info", "--recursive", "--json", "--json-format", "1", output,
    ])))
    assert set(paths) == {output, dependency} and paths[output]["references"] == [dependency]
    assert all(paths[output][field] == result[field] for field in ("narHash", "narSize"))
    worker.succeed(f"{nix_store} --store local --verify-path {output} {dependency}")
    assert worker.succeed(f"cat {output}") == f"{name} with {dependency}\n"
    assert worker.succeed(f"cat {dependency}") == name
    assert invalid(survivor, [output]) == invalid(evaluator, [output]) == {output}
    latest = json.loads(evaluator.succeed(detail(name)))["latest"]
    assert latest["id"] == invocation and latest["source"] == jobs[name] and latest["status"] == "succeeded"
    assert latest["evaluation"]["status"] == "succeeded"
    build, = latest["builds"]
    assert build["worker"] == "managed" and build["status"] == "succeeded" and build["selection"] == selection
    assert build["derivationPath"] == drv and build["outputPath"] == output and build.get("publication") is None
    assert receipt(name, trigger) == registration
    return request_id, entry, build


with subtest("Settle the original work without issuing a second launch"):
    if not worker_reboot:
        worker.succeed("touch /run/release-output")
    saved = settled("original", 1)
    assert saved[:6] == initial[:6] and saved[6] == [charge | {"held": False}]
    assert saved[7] == [launch | {"state": "retired-claimed", "quiet_evidence": "\\x" + b"whole-action-joined".hex()}]
    joined = json.loads(worker.succeed(f"cat {boundary}/{occurrence}.quiescence"))
    assert joined["scope"] == scope and joined["admission"] == original[3].strip()
    assert json.loads(query(leader, "SELECT prior FROM public.releases")) == charge
    assert reports() == original[1]
    if managed_journal:
        assert joined_history(original[1]) == first_join
    original_result = verify(saved, "original", token, registration)
    assert original_result[0] == rid and surviving() == lifetime
    if competing:
        check_survivor(saved)
    if worker_reboot:
        assert recovered_worker() == retained_worker and unaffected() == unchanged
        execution_starts(units, [])


with subtest("Serve a distinct cold build and replay both submissions through the same address"):
    assert invalid(worker, artifacts["fresh"]) == set(artifacts["fresh"])
    signal("submit-fresh")
    new_token, invocation = response("accepted")
    assert new_token != token and invocation != registration["runId"]
    fresh = receipt("fresh", new_token)
    assert fresh["runId"] == invocation
    complete = settled("fresh", 2)
    assert all(old[0] in group for old, group in zip(saved, complete, strict=True))
    fresh_result = verify(complete, "fresh", new_token, fresh)
    assert fresh_result[0] != rid
    if managed_journal:
        entries = reports()
        assert len(entries) == 2 and first_join.items() <= joined_history(entries).items()
    assert active(evaluator, "forms") == form_client
    signal("rejoined")
    assert response("replayed") == [registration["runId"], invocation]
    assert verify(complete, "original", token, registration) == original_result
    assert verify(complete, "fresh", new_token, fresh) == fresh_result
    assert snapshot(2) == complete and surviving() == lifetime
    if worker_reboot:
        assert recovered_worker() == retained_worker and unaffected() == unchanged
        fresh_units = [unit.removesuffix(occurrence + ".service") + f"{fresh_result[0]}-0-0.service" for unit in units]
        execution_starts(units + fresh_units, fresh_units)
    elif gateway_stall:
        with subtest("Resume the same preferred gateway only after the peer serves both builds"):
            resume_gateway(original_processes)
            assert snapshot(2) == complete and surviving() == lifetime
    else:
        survivor.succeed(owns)
        assert not victim.booted
        if competing:
            check_survivor(complete)
    print(f"Settled requests {rid} and {fresh_result[0]} on the same worker")


if prior is not None:
    rejoin(prior)
