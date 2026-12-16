state = tools["state"]
nix, nix_store = tools["nix"], tools["nixStore"]
psql = tools["psql"]
destination = f"local?root={state}/receiver&store=/nix/store"
roots = f"{state}/roots"
origin, inputs = "http://worker:5000", "http://evaluator:5000"
journal = f"{state}/reports.sqlite"
curl = [tools["curl"], "-fsS", "--max-time", "15"]
selection = dict(name=["ci", "job"], output="out")


def save(node, name, data):
    node.succeed("umask 077; " + shlex.join(["printf", "%s", json.dumps(data)]) + f" > {state}/{name}.json")


def invalid(node, *paths, store="local"):
    return set(node.succeed(shlex.join([
        nix_store, "--store", store, "--check-validity", "--print-invalid", "--", *paths,
    ])).splitlines())


def serve(node, label, endpoint):
    key = f"{state}/cache.key"
    node.succeed(f"umask 077; {nix} key generate-secret --key-name {label} > {key}")
    public = node.succeed(f"{nix} key convert-secret-to-public < {key}").strip()
    node.succeed("systemctl start nix-serve")
    controller.wait_until_succeeds(shlex.join(curl + [endpoint + "/nix-cache-info"]), timeout=timeout)
    return public


def trust(node, keys):
    text = "extra-trusted-public-keys = " + " ".join(keys)
    node.succeed(shlex.join(["printf", "%s\\n", text]) + " > /run/retained-trust.conf")


def address(host):
    return controller.succeed(f"getent ahostsv4 {host}").split()[0]


def cold(name):
    drv, dependency, output = artifacts[name]
    assert invalid(evaluator, drv, dependency, output) == {output}
    assert invalid(controller, drv, dependency, output) == {output}
    assert invalid(worker, drv, dependency, output) == {drv, dependency, output}
    assert invalid(controller, dependency, output, store=destination) == {dependency, output}


with subtest("Two disjoint signed input closures and an empty worker and receiver"):
    for node in (controller, evaluator, worker):
        node.wait_for_unit("multi-user.target", timeout=timeout)
        node.wait_for_unit("nix-daemon.socket", timeout=timeout)
    input_key = serve(evaluator, "input-1", inputs)
    output_key = serve(worker, "output-1", origin)
    trust(worker, cache_keys(worker, nix, state, "worker-base", input_key))
    trust(controller, [output_key])
    artifacts = {}
    for label, source in tools["jobs"].items():
        drv = evaluator.succeed(f"{nix}-instantiate --store daemon {source} -A ci.job").strip()
        output = evaluator.succeed(f"{nix_store} --store local -q --outputs {drv}").strip()
        refs = evaluator.succeed(f"{nix_store} --store local -q --references {drv}").splitlines()
        dependency, = [p for p in refs if p.endswith("-patroni-input")]
        assert invalid(controller, drv, dependency, output) == {drv, dependency, output}
        controller.succeed(shlex.join([nix, "copy", "--derivation", "--from", inputs, "--to", "local",
                                       "--option", "extra-trusted-public-keys", input_key, drv]), timeout=timeout)
        artifacts[label] = (drv, dependency, output)
        cold(label)
    assert set(artifacts["original"]).isdisjoint(artifacts["fresh"])


def clients(writer):
    for node in (controller, worker):
        cmd = shlex.join([psql, "-XAtqw", "service=writer", "-c", "SELECT inet_server_addr()"])
        node.wait_until_succeeds(
            f'test "$(PGSERVICEFILE={tools["services"]} {cmd})" = {addresses[writer]}', timeout=timeout)


with subtest("Both local proxies lead to the original writer, with the deployed reconciler stopped"):
    clients(leader)
    args = ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"]
    jobs = tools["jobs"]
    save(evaluator, "evaluator", dict(
        iets=tools["iets"], sqlite=tools["sqlite"], journal=journal,
        profiles=[dict(key=k, source=v, evaluationArgs=args) for k, v in jobs.items()]))
    registry = dict(backend="postgres", executable=psql, postgres=dict(service="writer", serviceFile=tools["services"]))
    quota = dict(pool="builds", slots=1)
    dynamic = dict(key="dynamic", originStore="local", targetStore="local", systems=[tools["system"]])
    boundary = f"{state}/execution"
    save(worker, "worker", dict(
        nix=nix, nixStore=nix_store,
        ledger=registry | quota | dict(durableLaunches=True, evidencedResults=True),
        managedNix=dict(directory=boundary, systemdRun=tools["systemdRun"]),
        launchScopes=[dynamic | dict(derivationCache=inputs, storeDir="/nix/store")],
    ))
    worker.succeed(shlex.join([tools["worker"], "--init-managed-nix", boundary]))
    publication = dict(sourceStore=origin, destination="verified", store=destination,
                       rootDirectory=roots, authority=81)
    save(controller, "gateway", dict(
        tools=dict(iets=tools["iets"], nix=nix, nixStore=nix_store, store="local", storeDir="/nix/store"),
        jobsets=[dict(project="demo", name=k, source=v, evaluationArgs=args, selections=[selection])
                 for k, v in jobs.items()],
        remote=dict(
            headlessReconciliation=True, registry=registry,
            evaluator=dict(authority="journal", host=address("evaluator"), port=20060, iets=tools["iets"]),
            profiles=[dict(project="demo", jobset=k, profile=k) for k in jobs],
            evaluationAdmission=dict(pool="evaluations", slots=1), reservations=quota,
            realizationWorker=dict(name="managed", host=address("worker"), port=20070,
                                   dynamicScope=dynamic, publication=publication),
        ),
    ))
    for node, service, port in ((evaluator, "evaluator", 20060), (worker, "worker", 20070),
                                (controller, "listener", 18090)):
        node.succeed(f"systemctl start {service}")
        node.wait_for_open_port(port, timeout=timeout)


def signal(event):
    evaluator.succeed(f"touch /run/{event}")


def response(event):
    try:
        evaluator.wait_until_succeeds(f"test -s /run/{event}", timeout=timeout)
    except Exception:
        print(evaluator.succeed("journalctl -u forms --no-pager"))
        raise
    return json.loads(evaluator.succeed(f"cat /run/{event}"))


def receipt(name, trigger):
    url = f"http://127.0.0.1:18090/api/v1/jobsets/demo/{name}/trigger"
    result = json.loads(controller.succeed(shlex.join(curl + [
        "-H", "Content-Type: application/json", "--data-binary", json.dumps(trigger), url])))
    assert result["durable"] and result["replayed"]
    return result


def detail(name):
    return shlex.join(curl + ["-H", "Accept: application/json", f"{browser}/jobset/demo/{name}"])


def live():
    result = []
    for node, units in [
        (controller, ["haproxy", "hydra-browser", "listener", "hydra-reconciler"]),
        (worker, ["haproxy", "worker", "nix-serve"]), (evaluator, ["evaluator", "nix-serve"]),
    ]:
        result.append(node.succeed("cat /proc/sys/kernel/random/boot_id"))
        for unit in units:
            value = node.succeed(f"systemctl is-active --quiet {unit} && systemctl show -P InvocationID {unit}").strip()
            assert len(value) == 32
            result.append(value)
    return result


# One statement covers all runs, both admissions and the original receiving
# references. Each grant has exactly one matching, released slot on this path.
tables = [
    "hydra_jobset_run_registry.runs", "hydra_realization_registration.bindings",
    "hydra_reserved_evaluation.recoverable_requests",
    "hydra_reserved_evaluation.recoverable_grants", "hydra_reserved_evaluation.slot_grants",
    "hydra_reserved_evidenced.recoverable_grants", "hydra_reserved_evidenced.slot_grants",
    "hydra_reserved_evidenced.launches", "hydra_reserved_evidenced.recoverable_requests",
    "hydra_reserved_evidenced.publications",
]
inventory = "SELECT json_build_array(" + ", ".join(
    f"(SELECT json_agg(t ORDER BY {'invocation' if i < 2 else 'request_id'}) FROM {table} t)"
    for i, table in enumerate(tables)
) + ")"


def snapshot(writer, count):
    records = json.loads(query(writer, inventory))
    assert all(len(table) == count for table in records)
    return records


def blob(value):
    assert value.startswith("\\x")
    return bytes.fromhex(value[2:])


def closure(node, store, output):
    paths = json.loads(node.succeed(shlex.join([
        nix, "--store", store, "path-info", "--recursive", "--json", "--json-format", "1", output,
    ])))
    return {path: (data["narHash"], data["narSize"], data["references"]) for path, data in paths.items()}


def settled(writer, name, count):
    evaluator.wait_until_succeeds(detail(name) + " | " + shlex.join([
        tools["jq"], "-e", '.latest.status == "succeeded" and .latest.builds[0].publication.retained == true',
    ]), timeout=timeout)
    for schema in ("hydra_reserved_evaluation", "hydra_reserved_evidenced"):
        until(writer, f"(SELECT count(*) FROM {schema}.slot_grants WHERE NOT held) = {count}")
    return snapshot(writer, count)


def check(records, name, trigger, registration):
    drv, dependency, output = artifacts[name]
    invocation = registration["runId"]
    run, intent, attempt, evaluation, evaluation_slot = [
        next(row for row in group if row[column] == invocation)
        for group, column in zip(records[:5], ["invocation"] * 2 + ["request_id"] * 3, strict=True)
    ]
    request_id = intent["request_id"]
    grant, slot, launch, request, link = [
        next(row for row in group if row["request_id"] == request_id) for group in records[5:]
    ]
    assert blob(run["trigger_id"]).decode() == trigger["triggerId"]
    assert int(intent["attempt"]) == int(intent["ordinal"]) == 0
    assert json.loads(blob(intent["name"])) == selection["name"] and blob(intent["selection"]) == b"out"
    producer = json.loads(blob(run["binding"]))["producer"]
    source = bytes(producer["journalSource"])
    assert json.loads(blob(evaluation["descriptor"])) == dict(
        invocation=str(invocation), attempt="0", authority="journal",
        profile=name, profileBinding=source.decode(), operation=producer["operation"])
    row, = json.loads(evaluator.succeed(shlex.join([tools["sqlite"], "-readonly", "-json", journal, f"""
        SELECT invocation, number, ordinal, next_ordinal, hex(source) AS source, hex(report) AS report, hex(outcome) AS outcome
        FROM hydra_eval_attempts LEFT JOIN hydra_eval_reports USING (invocation, number)
        WHERE invocation = '{invocation}'
    """])))
    assert int(row["next_ordinal"]) == 1
    assert int(row["number"]) == int(row["ordinal"]) == 0
    assert bytes.fromhex(row["source"]) == b"\0hydra.jobset-operation.v1" + bytes(producer["operation"]) + source
    assert json.loads(bytes.fromhex(row["outcome"])) == "completed"
    job = json.loads(bytes.fromhex(row["report"]))
    assert job["attrPath"] == selection["name"] and job["drvPath"] == drv and job["outputs"]["out"] == output
    assert json.loads(blob(intent["evidence"])) == {"derivationPath": drv, "outputs": [["out", output]]}

    for entry in (attempt, evaluation, evaluation_slot, grant, slot, launch, request, link):
        assert entry["generation"] == 0
    assert not evaluation_slot["held"] and not slot["held"]
    assert attempt["state"] == "succeeded"
    assert attempt["winning_operation"] == evaluation_slot["operation"] == evaluation["operation"]
    assert request["state"] == "succeeded" and request["winning_operation"] == grant["operation"] == slot["operation"] == 0
    assert launch["assignment"] == grant["assignment"] == 0 and launch["state"] == "retired-claimed"
    assert blob(launch["quiet_evidence"]) == b"whole-action-joined"
    assert request["success_reference"] == link["native_result"]
    native = json.loads(blob(link["native_result"]))
    descriptor = blob(grant["descriptor"]).decode()
    assert native["binding"] == dict(
        request=str(request_id), generation="0", operation="0", claimant=str(grant["claimant"]),
        assignment=0, descriptor=descriptor)
    assert json.loads(descriptor.removeprefix("hydra-realization:1:")) == dict(
        profile="dynamic", originStore="local", targetStore="local", storeDir="/nix/store",
        derivationPath=drv, outputName="out", outputPath=output)
    result = native["result"]
    assert (result["derivationPath"], result["outputName"], result["path"]) == (drv, "out", output)
    expected = closure(worker, "local", output)
    assert set(expected) == {dependency, output} and expected[output][2] == [dependency]
    assert expected[output][:2] == (result["narHash"], result["narSize"])
    assert closure(controller, destination, output) == expected
    assert invalid(controller, output) == invalid(evaluator, output) == {output}
    assert not invalid(worker, drv, dependency, output)
    for path, content in [(output, f"{name} with {dependency}\n"), (dependency, name)]:
        assert controller.succeed(f"cat {state}/receiver{path}") == worker.succeed(f"cat {path}") == content
        assert "Sig: output-1:" in controller.succeed(shlex.join(curl + [f"{origin}/{narinfo(path)}"]))
    verify = shlex.join([nix, "--store", origin, "store", "verify", "--no-contents", "--", output])
    assert "untrusted" in evaluator.fail(verify + " 2>&1")
    controller.succeed(verify)

    reference = json.loads(blob(link["retention_reference"]))
    key = f"native-publication-81-{request_id}-0-0"
    assert reference["directory"] == roots and reference["destination"] == "verified" and reference["key"] == key
    manifest = json.loads(controller.succeed(f"cat {roots}/{key}.json"))
    assert reference["identity"] == manifest["identity"] and manifest["rootPaths"] == [output]
    pin = controller.succeed(f"stat -c %i {roots}/{key}.root-0")
    latest = json.loads(evaluator.succeed(detail(name)))["latest"]
    assert latest["id"] == invocation and latest["source"] == jobs[name] and latest["status"] == "succeeded"
    assert latest["evaluation"]["status"] == "succeeded"
    build, = latest["builds"]
    assert build["worker"] == "managed" and build["status"] == "succeeded" and build["selection"] == selection
    assert build["derivationPath"] == drv and build["outputPath"] == output
    assert build["publication"]["destination"] == "verified" and build["publication"]["retained"]
    assert receipt(name, trigger) == registration
    return request_id, row, expected, manifest, pin, build


with subtest("Discard a committed redirect, then settle the first retained execution"):
    evaluator.wait_until_succeeds(detail("original") + " >/dev/null", timeout=timeout)
    evaluator.succeed(f"systemd-run --unit=forms {tools['client']} {browser}")
    token = response("submitted")
    controller.wait_until_succeeds(
        "journalctl -u haproxy -o cat | grep -F 'status=303 method=POST path=/jobset/demo/original'", timeout=timeout)
    registered = json.loads(query(leader, rows))
    assert blob(registered["trigger_id"]).decode() == token["triggerId"]
    signal("discard")
    assert response("discarded")
    registration = receipt("original", token)
    assert registration["runId"] == registered["invocation"]
    controller.succeed("test $(systemctl show -P ActiveState hydra-reconciler) = inactive")
    for schema in ("hydra_reserved_evaluation", "hydra_reserved_evidenced"):
        assert query(leader, f"SELECT count(*) FROM {schema}.slot_grants") == "0"
    controller.succeed("systemctl start hydra-reconciler")
    saved = settled(leader, "original", 1)
    assert saved[0] == [registered]
    first = check(saved, "original", token, registration)
    cold("fresh")
    lifetimes = live()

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
