args = ["--impure", "--workers", "1", "--max-memory-size", "1024",
        "--option", "extra-experimental-features", "ca-derivations"]
names = {"one": ("early.job",), "two": ("early", "job")}
selections = [{"name": list(names[label]), "output": "dev"} for label in names]
revisions = ("one", "two")
workers = [{"host": "127.0.0.1", "port": builder["port"], "claimant": placement["claimant"], "timeoutMs": 60000}]
result_route = not shared_slot
worker_message = "Worker-observed result. Current availability and retention are unverified."


def read(machine, database, sql):
    return machine.succeed(query(database, sql), timeout=timeout).strip()


def descriptor(provider, revision):
    nej = {} if provider == "iets" else {"nixEvalJobs": tools["alternate"]}
    return {"managedExecution": "systemd-cgroup-v2"} | nej | staging.artifact(revision)


def inventory(host, path):
    host.succeed(f"{nix} --store local path-info --all > {path} && "
                 f'grep -Fx "$(readlink -f /run/current-system)" {path}', timeout=timeout)
    if tools["outputCache"] == "niks3":
        # Include unregistered files and dangling links. Check the snapshot
        # itself before interpreting a missing name as evidence of absence.
        host.succeed(f"find /nix/store -mindepth 1 -maxdepth 1 -print0 > {path}.entries && "
                     f'grep -zFxq "$(readlink -f /run/current-system)" {path}.entries', timeout=timeout)


def prepare(machine, producer, provider, address):
    machine.start()
    producer.start()
    setup_cache(machine, producer, delayed=False)
    machine.succeed(f"install -d -m 0700 {boundary} && touch {state}/builds")
    producer.succeed(f"touch {state}/producers")
    if not live:
        producer.succeed(f"mkfifo {state}/start")
    for rev in revisions:
        staging.cold(machine, rev)
        staging.cold(producer, rev)
    inventory(producer, f"{state}/baseline")
    inputs = {rev: {"source": snapshots[rev], "evaluationArgs": args} for rev in revisions}
    config = {
        "journal": journal, "iets": tools["iets"], "sqlite": sqlite,
        "managedIets": {"directory": f"{state}/managed", "systemdRun": builder["systemdRun"]},
        "profiles": [inputs[rev] | {"key": rev, "bindingDescriptor": descriptor(provider, rev)} for rev in revisions],
        **staging.config,
    }
    configure(producer, evaluator_config, config)
    authority = producer.succeed(shlex.join([tools["evaluator"], "--provision-journal", evaluator_config])).strip()
    assert re.fullmatch("hydra-journal-v1:[0-9a-f]{64}", authority), authority
    route = {"host": address, "port": tools["evaluatorPort"], "authority": authority}
    planner = {}
    if compare_planners:
        planner["reportAuthority"] = pool["pool"]
        if machine is alternatecontroller:
            machine.succeed("systemctl start scheduled-highs")
            machine.wait_for_open_port(tools["plannerPort"], addr="127.0.0.1", timeout=timeout)
            planner["remotePlanner"] = {"host": "127.0.0.1", "port": tools["plannerPort"]}
    configure(machine, f"{state}/queue.json", pool | planner | {
        "sqlite": tools["sqlite"], "ledger": ledger, "registrations": registry,
        "evaluationScopes": ['["demo","main"]'],
        "evaluators": [route | {"claimant": evaluation["claimant"], "enablePrelaunch": True}],
        "materialization": {"reportPage": 1, "selections": [selection | {
            "authority": route["authority"], "profile": rev, "originStore": "local",
            "storeDir": "/nix/store", "placements": [placement],
        } for rev in revisions for selection in selections]},
        "realizationWorkers": workers,
        **({"interval": interval} if live else {}),
        **({"wakeOnRegistrationChange": machine is alternatecontroller} if compare_wake else {}),
    })
    configure_worker(machine, f"http://{address}:{tools['cachePort']}", tools["buildNix"], protect_output=True)
    return config | {"prelaunchAuthority": authority}, route


def argv(provider, revision):
    prefix = ["eval-jobs"] if provider == "iets" else []
    return [*prefix, *args, "--eval-store", "daemon", "--option", "allow-import-from-derivation", "false",
            "--max-jobs", "0", snapshots[revision]]


def launches(producer):
    return producer.succeed(f"cat {state}/producers").splitlines()


def expected_launch(provider, revision):
    return " ".join([provider, *argv(provider, revision)])


def check_exit(producer, provider, revision, invocation, source, attempt, service):
    terminal = read(producer, journal, f"SELECT CAST(outcome AS TEXT) FROM hydra_eval_attempts WHERE {attempt}")
    assert json.loads(terminal)["unit"] == service
    nonce = service.removeprefix("hydra-iets-").removesuffix(".service")
    receipt = json.loads(producer.succeed(f"cat {state}/managed/{nonce}.exit.json"))
    assert receipt["exitCode"] == 0 and receipt["reports"] == 2, receipt
    command = receipt["command"]
    assert command["nonce"] == nonce and bytes(command["source"]).hex() == source
    assert command["invocation"] == str(invocation) and command["attempt"] == "0"
    assert command["provider"] == ("iets" if provider == "iets" else "nixEvalJobs")
    assert command["executable"] == (tools["iets"] if provider == "iets" else tools["alternate"])
    assert command["argv"] == argv(provider, revision)


def result_page(machine, command, count=2):
    # A busy route can exhaust the optional read budget. Require a complete
    # worker observation in one response, never merge across replies.
    deadline = time.monotonic() + timeout.total_seconds()
    page = machine.succeed(command)
    while result_route and page.count(worker_message) < count and time.monotonic() < deadline:
        time.sleep(0.2)
        page = machine.succeed(command)
    return page


def check_builds(latest, invocation, facts, realized, status="succeeded", online=True):
    assert latest["id"] == invocation, latest
    builds = latest["builds"]
    assert len(builds) == len(facts)
    for name, (drv, outputs) in facts.items():
        (build,) = [b for b in builds if b["selection"] == {"name": list(name), "output": "dev"}]
        assert build["derivationPath"] == drv and build["status"] == status, build
        assert build["reportedPath"] == (outputs["dev"] if status == "succeeded" else None), build
        assert build["publication"] is None, build
        if result_route and online and status == "succeeded":
            assert build["outputPath"] == realized[name]["dev"], build
            assert build["worker"] == "claimant " + str(placement["claimant"]) and build["message"] == worker_message
        else:
            assert build["outputPath"] is None, build
            if status == "succeeded":
                assert build["worker"] is None and build["message"] is None, build


def check_html(page, facts, realized, worker_results):
    assert "Current retention verified" not in page
    if worker_results:
        assert page.count(worker_message) == 2 and "Evaluator-reported path" not in page
        for name, (drv, _) in facts.items():
            assert realized[name]["dev"] in page and drv not in page
            assert realized[name]["out"] not in page
        return
    assert page.count("Evaluator-reported path") == 1
    for name, (drv, outputs) in facts.items():
        assert drv in page and realized[name]["out"] not in page
        assert (realized[name]["dev"] in page) == (outputs["dev"] is not None)


def check_unavailable(machine, producer, replay, result):
    # Historical web success is independent of a live result route.
    _, url, detail, before, history = replay
    machine.succeed(f"systemctl stop {builder['unit']}", timeout=timeout)
    machine.fail(f"systemctl is-active --quiet {builder['unit']}")
    latest = json.loads(machine.succeed(detail))["latest"]
    assert latest["status"] == "succeeded" and latest["source"] == before["source"]
    check_builds(latest, before["id"], result["reports"], result["realized"], online=False)
    page = machine.succeed(shlex.join([tools["curl"], "-fsS", "-H", "Accept: text/html", url]))
    assert f"<h3>Run {before['id']}</h3>" in page
    check_html(page, result["reports"], result["realized"], False)
    assert replay_snapshot(machine, producer) == history


def charge(machine, request, operation):
    return read(machine, ledger, "SELECT CAST(resource AS TEXT), units FROM hydra_resource_reserved_charges "
                f"WHERE request_id='{request}' AND operation='{operation}'")


def cache_requests(client, path):
    request_log = shlex.quote("GET /" + narinfo(path) + " ")
    return f"journalctl -u scheduled-cache --no-pager | grep -F '{client} ' | grep -F {request_log}"


def inspect_report(machine, producer, authority, invocation, source, ordinal, raw):
    report = json.loads(raw)
    selection = {"name": report["attrPath"], "output": "dev"}
    assert selection in selections
    drv, outputs = report["drvPath"], report["outputs"]
    assert set(outputs) == {"out", "dev"}
    output = outputs["dev"]
    row = read(machine, registry, "SELECT request_id, CAST(evidence AS TEXT) FROM hydra_realization_intents "
               f"WHERE invocation='{invocation}' AND attempt_number='0' AND ordinal='{ordinal}'")
    encoded_id, evidence = row.split("|", 1)
    # The SQLite registration table biases unsigned request IDs into the signed range.
    request = str(2**63 + int(encoded_id))
    intent = json.loads(evidence)
    citation = intent["headlessReport"]
    assert citation == selection | {
        "authority": authority, "invocation": str(invocation), "attempt": "0", "binding": source,
        "operation": "17", "assignment": "0", "ordinal": str(ordinal), "derivation": drv,
        "outputs": [list(pair) for pair in sorted(outputs.items())], "originStore": "local",
    }, citation
    (offer,) = intent["placements"]
    assert all(offer[key] == placement[key] for key in ("id", "worker", "operation", "claimant", "demand")), offer
    assert offer["descriptor"].startswith("hydra-realization:1:")
    expected_work = json.loads(offer["descriptor"].removeprefix("hydra-realization:1:"))
    assert expected_work == {
        "derivationPath": drv, "outputName": "dev", "outputPath": output, "profile": placement["profile"],
        "originStore": "local", "targetStore": placement["targetStore"], "storeDir": "/nix/store",
    }, expected_work

    capture = "journalctl -u 'hydra-iets-capture-*.service' --no-pager -o cat"
    message = f"verified derivation publication for {invocation}/0 report {ordinal}"
    producer.wait_until_succeeds(capture + " | grep -Fx " + shlex.quote(message), timeout=timeout)
    refs_command = shlex.join([nix_store, "--store", "local", "-qR", drv])
    refs = set(producer.succeed(refs_command).splitlines())
    (dependency,) = [path for path in refs if path.endswith("-hydra-scheduled-input")]
    assert drv in refs
    for path in refs:
        info = shlex.quote(f"{published}/{narinfo(path)}")
        producer.succeed(f"grep -Fx {shlex.quote('StorePath: ' + path)} {info} && grep -q '^Sig: scheduled:' {info}")
    for path in known_paths(outputs):
        producer.fail(f"test -e {shlex.quote(published + '/' + narinfo(path))}")
    if not live:
        check_absent(machine, drv, dependency, *known_paths(outputs))
    if known_paths(outputs):
        check_absent(producer, *known_paths(outputs))
    return request, row, (ordinal, report, offer["descriptor"], refs, dependency)


def check_input_separation(machine, producer, revision):
    # The worker imports signed derivations, never the evaluator's source.
    staging.cold(machine, revision)
    assert producer.execute(staging.cache_probe)[0] == 7
    for path in staging.inputs[revision][:2]:
        info = shlex.quote(f"{published}/{narinfo(path)}")
        producer.succeed(f"test ! -e {info} && test ! -L {info}")


def check_blocked(machine, producer, client, invocation, request, fact):
    drv, outputs = fact
    machine.succeed(scheduler("reconcile"), timeout=timeout)
    machine.succeed(scheduler("execute-realizations"), timeout=timeout)
    assert placement["demand"] == evaluation["demand"] == [{"name": "eval", "units": 1}]
    assert charge(machine, invocation, "17") == "eval|1"
    for table in ("reserved_grants", "worker_launches", "worker_executions"):
        assert read(machine, ledger, f"SELECT count(*) FROM hydra_resource_{table} WHERE request_id='{request}'") == "0"
    assert len(machine.succeed(f"cat {state}/builds").splitlines()) == 2 * (invocation - 1)
    check_absent(machine, drv, *known_paths(outputs))
    producer.fail(cache_requests(client, drv))


def reconcile_selection(machine, kind, offer, expected):
    if not compare_planners:
        machine.succeed(scheduler("reconcile"), timeout=timeout)
        return

    def decisions():
        return [json.loads(line) for line in machine.succeed(f"cat {state}/highs.log").splitlines()
                if line.startswith("{")]

    # Snapshot IDs can repeat across --once processes. Only count a fresh
    # solver response from this pass, paired with its actual submission.
    remote = machine is alternatecontroller
    previous = len(decisions()) if remote else 0
    output = machine.succeed(scheduler("reconcile"), timeout=timeout)
    rows = [json.loads(line) for line in output.splitlines() if line.startswith("{")]
    (plan,) = [row for row in rows if row["event"] == "planning"]
    assert plan["mode"] == ("remote" if remote else "inline"), plan
    assert plan["status"] == "proposed" and plan["readyRequests"] == 1, plan
    if remote:
        (decision,) = decisions()[previous:]
        assert decision["snapshot"] == plan["snapshot"] + "/remote-window", decision
        assert type(decision["selected"]) is int and decision["selected"] == 1, decision
    check_selection(rows, plan, kind, offer, expected)


def check_selection(rows, plan, kind, offer, expected):
    (choice,) = plan["selections"]
    assert choice["kind"] == kind and choice["request"] in expected, choice
    assert choice["operation"] == offer["operation"] and choice["machine"] == offer["worker"], choice
    assert choice["alternative"] == offer.get("id", offer["worker"]), choice
    (receipt,) = [row for row in rows if row["event"] == "admission" and row["stage"] == "submission"
                  and row["status"] == "grantReceipt"]
    assert receipt["source"] == "authority" and receipt["assignment"] == choice["generation"] == "0"
    assert all(receipt[k] == plan[k] for k in ("authority", "pool", "session", "sweep")), receipt
    assert all(receipt[k] == choice[k] for k in ("request", "generation", "operation")), receipt


def check_build_events(raw, drv, common, floating, first):
    # Pinned Nix internal-json. Type 105 is also used for progress results.
    # Require a complete local build activity for the selected job even when
    # the prerequisite is already valid and must have no activity of its own.
    starts = {}
    stopped = set()
    progress = {}
    for line in raw.splitlines():
        if not line.startswith("@nix "):
            continue
        event = json.loads(line[5:])
        if event["action"] == "start":
            assert event["id"] not in starts, event
            starts[event["id"]] = event
        elif event["action"] == "stop":
            assert event["id"] in starts and event["id"] not in stopped, event
            stopped.add(event["id"])
        elif event["action"] == "result" and event["type"] == 105:
            progress[event["id"]] = event["fields"]
    assert stopped == starts.keys()
    resolutions = [e["fields"] for e in starts.values() if e["type"] == 111]
    if floating:
        ((original, resolved),) = resolutions
        assert original == drv and resolved != drv and resolved.endswith(".drv")
    else:
        assert not resolutions
        resolved = drv
    assert resolved != common
    builds = [e["fields"] for e in starts.values() if e["type"] == 105]
    # A missing start and stop together would look like a warm cache.
    # This Nix counts resolution and build activities as completed goals.
    (group,) = [e["id"] for e in starts.values() if e["type"] == 104]
    assert group in progress
    completed, _, running, failed = progress[group]
    assert (completed, running, failed) == (len(builds) + len(resolutions), 0, 0)
    expected = [common, resolved] if first else [resolved]
    assert builds == [[path, "", 1, 1] for path in expected], (drv, expected, builds)
    print(f"Nix local build starts for {drv}: {expected}", flush=True)


def build_next(machine, producer, client, provider, revision, waiting, count, prerequisite):
    # With one shared slot both intents can be eligible after release. Accept
    # either order, removing only the exact request selected by the planner.
    reconcile_selection(machine, "realization", placement, waiting)
    request = read(machine, ledger, "SELECT request_id FROM hydra_resource_reserved_grants "
                   "WHERE operation='29' AND slot_held=1")
    assert request in waiting, (request, list(waiting))
    inspected = waiting.pop(request)
    _, report, descriptor, refs, dependency = inspected
    drv, outputs = report["drvPath"], report["outputs"]
    cold = {drv, dependency, *known_paths(outputs)}
    grant = checked_grant(machine, request, descriptor, 1)
    check_absent(machine, *cold)
    # Check the first actual grant, independent of report order. The
    # second selected job must find the shared result already available.
    common, shared = prerequisite
    assert common in refs and shared not in refs
    check_absent(producer, shared)
    if count % 2:
        check_absent(machine, common, shared)
    else:
        assert not _worker_invalid(machine, builder, common, shared)
    # The floating result is still unknown. Record the worker's valid paths
    # now so we can test for a pre-existing result once its name is known.
    floating = outputs["dev"] is None
    if floating:
        inventory(machine, f"{state}/before")
    trace = f"{state}/current-build"
    if tools["outputCache"] == "niks3":
        machine.succeed(f"test ! -e {trace}.done && (set -C && : > {trace})")
    result = query(ledger, f"SELECT state FROM hydra_resource_reserved_requests WHERE request_id='{request}'")
    machine.wait_until_succeeds(scheduler("execute-realizations") + " && " + result + " | grep -Fx succeeded",
                                timeout=timeout)
    if tools["outputCache"] == "niks3":
        log = f"{state}/build-{request}.events"
        raw = machine.succeed(f"mv {trace}.done {log} && cat {log}")
        check_build_events(raw, drv, common, floating, count % 2 == 1)
    return check_join(machine, producer, client, provider, revision, request, grant, inspected, prerequisite, count)


def checked_grant(machine, request, descriptor, held):
    assert charge(machine, request, "29") == f"{build_resource}|1"
    grant = read(machine, ledger, "SELECT CAST(descriptor AS TEXT) FROM hydra_resource_reserved_grants "
                 f"WHERE request_id='{request}' AND operation='29' AND assignment='0' "
                 f"AND generation='0' AND claimant='19' AND slot_held={held}")
    assert json.loads(grant) == {"work": descriptor, "demand": placement["demand"]}
    return grant


def check_join(machine, producer, client, provider, revision, request, grant, inspected, prerequisite, count=None):
    ordinal, report, _, refs, dependency = inspected
    drv, outputs = report["drvPath"], report["outputs"]
    floating = outputs["dev"] is None
    common, shared = prerequisite
    refs_command = shlex.join([nix_store, "--store", "local", "-qR", drv])
    admission, transcript = builder_join(machine, builder, f"{request}-0-0")
    assert admission["descriptor"] == grant and admission["operation"] == "29" and admission["claimant"] == "19"
    result_record = json.loads(transcript)
    assert result_record["protectedOutput"] is True
    (built,) = json.loads(result_record["report"])
    assert built["drvPath"] == drv and set(built["outputs"]) == {"dev"}, built
    output = built["outputs"]["dev"]
    if floating:
        # The selected result comes from the joined command. Separately
        # recover both outputs from Nix without changing the report citation.
        outputs = floating_outputs(machine, drv)
        for path in outputs.values():
            assert machine.execute(shlex.join(["grep", "-Fx", path, f"{state}/before"]))[0] == 1, path
            assert producer.execute(shlex.join(["grep", "-Fx", path, f"{state}/baseline"]))[0] == 1, path
            if tools["outputCache"] == "niks3":
                for host, snapshot in ((machine, "before"), (producer, "baseline")):
                    command = ["grep", "-zFxq", path, f"{state}/{snapshot}.entries"]
                    assert host.execute(shlex.join(command))[0] == 1, path
            producer.fail(f"test -e {shlex.quote(published + '/' + narinfo(path))}")
    assert outputs["dev"] == output and output != outputs["out"], built
    assert not _worker_invalid(machine, builder, drv, dependency, *outputs.values())
    check_absent(producer, *outputs.values())
    assert set(machine.succeed(refs_command).splitlines()) == refs
    machine.succeed(shlex.join([nix_store, "--store", "local", "--verify-path", *refs, *outputs.values()]))
    check_common(machine, prerequisite)
    for path in (drv, dependency, common):
        producer.succeed(cache_requests(client, path) + " | grep -F ' 200 '")
    early = tuple(report["attrPath"]) == names["one"]
    value = revision if early else "sibling-" + revision
    expected = "scheduled-" + ("early-" if early else "sibling-") + revision
    assert machine.succeed(shlex.join(["cat", dependency])) == expected + "\n"
    log = machine.succeed(shlex.join([nix_store, "--store", "local", "-l", output]))
    assert "built " + expected in log.splitlines(), log
    calls = machine.succeed(f"cat {state}/builds").splitlines()
    (call,) = [line for line in calls if line.endswith(f" -- {drv}^dev")]
    if count is not None:
        assert len(calls) == count and calls[-1] == call
    assert f"--out-link {boundary}/execution/output-{request}-0-0/result " in call, call
    assert "--no-link" not in call.split()
    if tools["outputCache"] == "niks3":
        assert "--option substitute false " in call, call
    features = "nix-command ca-derivations" if floating else "nix-command"
    assert f"--option experimental-features {features} --option" in call, call
    assert machine.succeed(shlex.join(["cat", outputs["out"]])) == "out\n"
    contents = machine.succeed(shlex.join(["cat", output]))
    assert contents == f"{value}\n{dependency}\n{shared}\n"
    released = query(ledger, f"SELECT slot_held FROM hydra_resource_reserved_grants WHERE request_id='{request}'")
    machine.wait_until_succeeds(released + " | grep -Fx 0", timeout=timeout)
    print(f"{provider} {revision} report {ordinal} built {drv} dev {output} containing {contents!r}", flush=True)
    return tuple(report["attrPath"]), drv, outputs, request


def controlled_jobs(machine, producer, provider, client, revision, invocation, authority,
                    source, attempt, expected_calls, detail, post, url):
    assert launches(producer) == expected_calls[:-1]
    gate = arm(producer, revision)
    # With the original cache gone, only the replica can supply the pinned
    # source. Stop it again at the wrapper before either provider reads it.
    staging.cold(machine, revision)
    staging.after_grant(producer, revision, withhold=False)
    machine.succeed(scheduler("execute-evaluations"), timeout=timeout)
    staging.before_exec(producer, revision, invocation)

    directory = gate[0]
    producer.wait_until_succeeds(f"test -s {directory}/blocked", timeout=timeout)
    first = producer.succeed(f"cat {directory}/first").strip()
    second = producer.succeed(f"cat {directory}/blocked").strip()
    assert {first, second} == set(names)
    reader = check_gate(producer, gate)
    prefix = reports_at(producer, attempt, source, sealed=False)
    early = facts_of(producer, prefix, revision)
    assert set(early) == {names[first]}
    assert launches(producer) == expected_calls
    machine.succeed(scheduler("execute-evaluations"), timeout=timeout)
    request, first_intent, inspected = inspect_report(machine, producer, authority, invocation, source, 0, prefix[0])
    prerequisite = shared_input(producer, early[names[first]][0], revision)
    common, shared = prerequisite
    check_absent(producer, shared)
    producer.fail(f"test -e {shlex.quote(published + '/' + narinfo(shared))}")
    waiting = {request: inspected}
    realized = {}
    retained = {}

    def build():
        count = 2 * (invocation - 1) + len(realized) + 1
        name, drv, paths, key = build_next(machine, producer, client, provider, revision, waiting, count, prerequisite)
        assert name not in realized
        realized[name] = paths
        retained[name] = retain_build(machine, key, drv, paths, shared, not retained)

    if shared_slot:
        check_blocked(machine, producer, client, invocation, request, early[names[first]])
        check_absent(machine, common, shared)
        producer.fail(cache_requests(client, common))
    else:
        build()
    pending = json.loads(result_page(machine, detail, 1))["latest"]
    assert pending["status"] == pending["evaluation"]["status"] == "pending", pending
    check_builds(pending, invocation, early, realized, "pending" if shared_slot else "succeeded")
    assert read(machine, ledger, "SELECT slot_held FROM hydra_resource_reserved_grants "
                f"WHERE request_id='{invocation}'") == "1"
    assert read(machine, registry, f"SELECT count(*) FROM hydra_realization_intents WHERE invocation='{invocation}'") == "1"
    assert read(machine, ledger, "SELECT count(*) FROM hydra_resource_worker_launches") == str(2 * invocation - 1 - len(waiting))
    assert reports_at(producer, attempt, source, sealed=False) == prefix
    assert check_gate(producer, gate) == reader
    status = "blocked on shared slot" if shared_slot else "succeeded"
    print(f"{provider} {revision} request {request} {status} while reader {reader} waited on {second}", flush=True)
    release_gate(producer, gate)
    reports = reports_at(producer, attempt, source, sealed=True)
    facts = facts_of(producer, reports, revision)
    assert set(facts) == set(names.values()) and launches(producer) == expected_calls
    if producer_recovery and invocation == 1:
        with subtest(f"{provider} loses the producer after managed exit and before grant release"):
            check_exit(producer, provider, revision, invocation, source, attempt, reader[1])
            recover_producer(machine, producer, authority, invocation, post, url, retained[names[first]])
    machine.succeed(scheduler("execute-evaluations"), timeout=timeout)
    check_exit(producer, provider, revision, invocation, source, attempt, reader[1])
    assert reports[0] == prefix[0] and tuple(json.loads(reports[1])["attrPath"]) == names[second]
    assert read(machine, registry, "SELECT request_id, CAST(evidence AS TEXT) FROM hydra_realization_intents "
                f"WHERE invocation='{invocation}' AND attempt_number='0' AND ordinal='0'") == first_intent
    if shared_slot or producer_recovery:
        assert read(machine, ledger, "SELECT slot_held FROM hydra_resource_reserved_grants "
                    f"WHERE request_id='{invocation}' AND operation='17'") == "0"
    sibling, _, inspected = inspect_report(machine, producer, authority, invocation, source, 1, reports[1])
    assert request != sibling
    assert shared_input(producer, facts[names[second]][0], revision) == prerequisite
    producer.fail(f"test -e {shlex.quote(published + '/' + narinfo(shared))}")
    waiting[sibling] = inspected
    while waiting:
        build()
    return reports, facts, realized, retained, prerequisite


def run_revision(machine, producer, provider, client, revision, invocation, settings, previous):
    config, route = settings
    # Publication authorizes one deployed profile at a time. Rotate it
    # between completed revisions, retaining the queue, journal and stores.
    configure(producer, evaluator_config, config | {"derivationPublication": publication(revision, selections)})
    producer.succeed("systemctl restart scheduled-evaluator")
    producer.wait_for_open_port(tools["evaluatorPort"], timeout=timeout)
    instance = "systemctl show scheduled-web -p InvocationID --value"
    old = None
    if previous:
        old = machine.succeed(instance).strip()
        machine.succeed("systemctl stop scheduled-web", timeout=timeout)
    inputs = {"source": snapshots[revision], "evaluationArgs": args}
    override = descriptor(provider, revision) | {"managedExecution": True}
    configure(machine, f"{state}/gateway.json", {
        "tools": {"store": "local"},
        "jobsets": [inputs | {"project": "demo", "name": "main", "selections": selections}],
        "remote": {
            "evaluator": route | {"iets": tools["iets"]},
            "profiles": [{"project": "demo", "jobset": "main", "profile": revision} | override],
            "registry": {"backend": "sqlite", "database": registry, "executable": tools["sqlite"]},
            "namedQueue": pool | {"ledger": ledger, "evaluationPlacement": evaluation,
                                  **({"resultWorkers": workers} if result_route else {})},
        },
    })
    machine.succeed("systemctl start scheduled-web")
    machine.wait_for_open_port(3000, addr="127.0.0.1", timeout=timeout)
    if previous:
        current = machine.succeed(instance).strip()
        assert old and current and old != current
    else:
        machine.succeed(f"systemctl start {builder['unit']}")
        machine.wait_for_open_port(builder["port"], addr="127.0.0.1", timeout=timeout)
    authority = config["prelaunchAuthority"]
    url = f"{origin}/jobset/demo/main"
    curl = [tools["curl"], "-fsS", "--max-time", "10", url]
    detail = shlex.join(curl + ["-H", "Accept: application/json"])
    machine.wait_until_succeeds(detail, timeout=timeout)
    observed = json.loads(result_page(machine, detail) if previous else machine.succeed(detail))
    assert observed["source"] == snapshots[revision], observed
    if previous:
        old_post, old_url, _, prior, retained_rows = previous
        deadline = time.monotonic() + timeout.total_seconds()
        while observed["latest"]["status"] == "pending" and time.monotonic() < deadline:
            time.sleep(0.2)
            observed = json.loads(result_page(machine, detail))
        assert observed["latest"] == prior and prior["source"] == snapshots["one"], observed
        page = check_replay(machine, old_post, old_url, prior["id"])
        assert "<dt>Run source</dt>" in page and snapshots["one"] in page and snapshots["two"] in page
        assert replay_snapshot(machine, producer) == retained_rows
    else:
        assert observed["latest"] is None
    page = machine.succeed(shlex.join(curl + ["-H", "Accept: text/html"]))
    form = re.search(r'<form method="post"\s+action="([^"]+)">', page)
    field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', page)
    assert form and form[1] == url and field and "Evaluate jobset" in page, page
    post = shlex.join(curl + [
        "-H", "Accept: text/html", "-H", f"Origin: {origin}", "--referer", url,
        "--data-urlencode", f"triggerId={field[1]}", "-o", "/dev/null", "-w", "%{http_code} %{redirect_url}",
    ])
    start = None
    if live:
        start = submit_live(machine, producer, post, url, revision, invocation, detail, field[1])
    else:
        if tools["outputCache"] == "niks3":
            machine.succeed(f": > {gateway_log}")
        submit_and_restart(machine, producer, post, url, detail, invocation, field[1])
        if tools["outputCache"] == "niks3":
            check_submissions(machine, invocation, field[1])
    enrolled = read(machine, registry, "SELECT CAST(binding AS TEXT) FROM hydra_jobset_runs "
                    f"WHERE invocation={invocation} AND CAST(trigger AS TEXT)='{field[1]}'")
    assert read(machine, registry, "SELECT DISTINCT CAST(scope AS TEXT) FROM hydra_jobset_runs") == '["demo","main"]'
    binding = json.loads(enrolled)
    assert binding["arguments"] == [*args, snapshots[revision]] and binding["selections"] == selections
    retained = binding["producer"]
    assert retained["authority"] == authority and len(retained["operation"]) == 32
    profile = bytes(retained["journalSource"])
    executable = tools["iets"] if provider == "iets" else tools["alternate"]
    expected = {"profile": revision, "source": snapshots[revision],
                "evaluationArgs": args, "executable": executable}
    expected["bindingDescriptor"] = descriptor(provider, revision)
    assert json.loads(profile) == expected
    source = (b"\0hydra.jobset-operation.v1" + bytes(retained["operation"]) + profile).hex()
    expected_calls = [expected_launch(provider, rev) for rev in revisions[:invocation]]
    attempt = f"invocation='{invocation}' AND number='0'"
    if start is not None:
        data = live_jobs(machine, producer, provider, client, revision, invocation, authority, source, attempt, start)
    else:
        assert read(producer, journal, "SELECT count(*) FROM hydra_eval_attempts") == str(invocation - 1)
        assert read(machine, ledger, "SELECT count(*) FROM hydra_resource_reserved_grants") == str((1 + len(selections)) * (invocation - 1))
        reconcile_selection(machine, "evaluation", evaluation, {str(invocation)})
    held = 0 if live else 1
    assert read(machine, ledger, "SELECT operation,generation,assignment,claimant,slot_held "
                f"FROM hydra_resource_reserved_grants WHERE request_id='{invocation}'") == f"17|0|0|7|{held}"
    grant = read(machine, ledger, "SELECT CAST(descriptor AS TEXT) FROM hydra_resource_reserved_grants "
                 f"WHERE request_id='{invocation}'")
    envelope = json.loads(grant)
    assert envelope["demand"] == evaluation["demand"]
    assert json.loads(envelope["work"]) == {
        "invocation": str(invocation), "attempt": "0", "authority": authority, "requiresAuthority": True,
        "profile": revision, "profileBinding": profile.decode(), "operation": retained["operation"],
    }
    if start is None:
        data = controlled_jobs(machine, producer, provider, client, revision, invocation, authority,
                               source, attempt, expected_calls, detail, post, url)
    reports, facts, realized, retained, prerequisite = data
    assert set(realized) == set(facts)
    check_input_separation(machine, producer, revision)
    # The gateway accounts for retained reports asynchronously on read.
    deadline = time.monotonic() + timeout.total_seconds()
    final = json.loads(result_page(machine, detail))["latest"]
    while final["status"] == "pending" and time.monotonic() < deadline:
        time.sleep(0.2)
        final = json.loads(result_page(machine, detail))["latest"]
    assert final["id"] == invocation and final["status"] == final["evaluation"]["status"] == "succeeded", final
    assert final["source"] == snapshots[revision]
    check_builds(final, invocation, facts, realized)
    page = result_page(machine, shlex.join(curl + ["-H", "Accept: text/html"]))
    assert f"<h3>Run {invocation}</h3>" in page
    check_html(page, facts, realized, result_route)
    if compare_wake:
        assert f'href="{run_url(machine, url, final)}"' in page, page
    stored = replay_snapshot(machine, producer)
    assert machine.succeed(post) == f"303 {url}"
    for command in ("reconcile", "execute-evaluations", "execute-realizations"):
        machine.succeed(scheduler(command), timeout=timeout)
    assert json.loads(result_page(machine, detail))["latest"] == final
    assert launches(producer) == expected_calls
    builds = invocation * len(selections)
    assert read(machine, registry, "SELECT count(*) FROM hydra_jobset_runs") == str(invocation)
    assert read(machine, registry, "SELECT count(*) FROM hydra_realization_intents") == str(builds)
    launches_sql = "SELECT state FROM hydra_resource_worker_launches"
    assert read(machine, ledger, launches_sql).splitlines() == ["retired-claimed"] * builds
    grants = "SELECT operation, slot_held FROM hydra_resource_reserved_grants ORDER BY operation"
    assert read(machine, ledger, grants).splitlines() == ["17|0"] * invocation + ["29|0"] * builds
    assert replay_snapshot(machine, producer) == stored
    assert reports_at(producer, attempt, source, sealed=True) == reports
    assert read(producer, journal, "SELECT count(*) FROM hydra_eval_attempts") == str(invocation)
    closures = check_direct_outputs(machine, producer, facts, prerequisite, realized)
    result = {"reports": facts, "realized": realized, "closures": closures, "prerequisite": prerequisite}
    assert all(retained[name].closure == closure for name, closure in closures.items())
    # Keep the original trigger and job segments even after the next revision.
    run = {"registrations": registry, "project": "demo", "jobset": "main", "trigger": field[1],
           "invocation": str(invocation), "output": "dev"}
    batch = [row._replace(selection=run | {"job": list(job)}) for job, row in retained.items()]
    return result, (post, url, detail, final, stored), batch


def check_delivered_run(transfer, runs, phase):
    # The fixture restores a pending sender before exercising timer recovery.
    # Both selected names have the same dotted spelling and different orders.
    host = transfer.host
    first, second = runs
    _, url, _, original, _ = first
    latest = second[3]
    selected = transfer.row.selection
    assert result_route and selected and selected["invocation"] == str(original["id"]) == "1"
    assert latest["id"] == 2
    if phase == "pending":
        config = f"{state}/gateway.json"
        gateway = json.loads(host.succeed(f"cat {config}"))
        route = {key: transfer.sender[key] for key in ("receiver", "host", "port", "maxBytes")}
        entries = []
        for row, path in ((transfer.row, transfer.ack), (transfer.sibling, transfer.sibling_ack)):
            assert row.selection
            entry = {key: row.selection[key] for key in ("project", "jobset", "invocation", "job", "output")}
            entries.append(entry | {"path": path})
            host.succeed(f"test -s {path}.publication")
        # Both ACKs are mapped to the original listener. The sibling's live
        # reference at a different listener must not count on this route.
        gateway["remote"]["namedPublication"] = route | {"deadlineMs": 2500, "acknowledgements": entries}
        configure(host, config, gateway)
        host.succeed("systemctl restart scheduled-web", timeout=timeout)
        host.wait_for_open_port(3000, addr="127.0.0.1", timeout=timeout)
        host.wait_until_succeeds(second[2], timeout=timeout)

    retained = phase in ("confirmed", "receiver-reopened")
    selection = {"name": selected["job"], "output": selected["output"]}
    destination = transfer.order["receiver"]
    expected = original | {"builds": [build.copy() for build in original["builds"]]}
    (row,) = [build for build in expected["builds"] if build["selection"] == selection]
    assert row["outputPath"] == transfer.row.output and row["message"] == worker_message
    if retained:
        row["message"] = None
        row["publication"] = {"destination": destination, "retained": True, "message": None}

    # The optional worker budget and a busy ACK lock can hide a read.
    # Require a complete response without merging rows across attempts.
    run = run_url(host, url, original)
    for mime in ("application/json", "text/html"):
        command = shlex.join([tools["curl"], "-fsS", "--max-time", "10", "-H", f"Accept: {mime}", run])
        deadline = time.monotonic() + timeout.total_seconds()
        while True:
            page = host.succeed(command)
            if mime == "application/json":
                actual = json.loads(page)
                assert actual["id"] == original["id"]
                published = [build for build in actual["builds"] if build["publication"] is not None]
                if published:
                    assert retained and published == [row], actual
                if actual == expected:
                    break
            else:
                cells = re.findall(r'<td class="gateway-path">(.*?)</td>', page, re.S)
                verified = [cell for cell in cells if "Current retention verified for this read" in cell]
                if verified:
                    assert retained and len(verified) == 1, page
                    assert f"Publication destination <strong>{destination}</strong>" in verified[0]
                    assert f"<code>{transfer.row.output}</code>" in verified[0]
                assert page.count("Publication destination") == len(verified), page
                if len(cells) == 2 and len(verified) == int(retained) and page.count(worker_message) == 2 - int(retained):
                    assert all(f"<code>{build['outputPath']}</code>" in page for build in original["builds"])
                    break
            assert time.monotonic() < deadline, (phase, expected, page)
            time.sleep(0.2)
    assert json.loads(result_page(host, second[2]))["latest"] == latest
    print(f"Historical run {original['id']} selected receiver {destination}, phase {phase}", flush=True)


def finish_receiver(machine, destination, client, deliveries, provider, transfer=None):
    if transfer is not None:
        transfer.provision_family()
    machine.shutdown()
    with subtest(f"{provider} receiver verifies retained closures after worker shutdown and collection"):
        check_received(destination, client, deliveries)
    if transfer is not None:
        with subtest("Reopen the authorized scheduled dev family after sender shutdown and member loss"):
            transfer.retain_family(deliveries[1])
    destination.shutdown()


alternate_case = "iets-highs" if compare_planners else "nix-eval-jobs"
if compare_wake:
    alternate_case = "iets-wake"
results = {}
pending_delivery = None
foreign = {}
for host, remote, destination, name, address, client in (
    (controller, producer, receiver, "iets", tools["producer"], tools["controller"]),
    (alternatecontroller, alternateproducer, alternatereceiver, alternate_case,
     tools["alternateProducer"], tools["alternateController"]),
):
    provider = "iets" if compare_planners or compare_wake else name
    with subtest(f"Provision separate {name} evaluator and controller stores"):
        settings = prepare(host, remote, provider, address)
    first = None
    targets = []
    for index, revision in enumerate(revisions, 1):
        mode = "live scheduling" if live else ("one shared slot" if shared_slot else "spare build capacity")
        with subtest(f"{name} exports revision {revision} and builds both selections with {mode}"):
            results[name, revision], replay, batch = run_revision(
                host, remote, provider, client, revision, index, settings, first)
            targets.extend(batch)
            if index == 1:
                first = replay
    if live:
        host.succeed("systemctl stop " + " ".join(f"live-{driver}" for driver in drivers))
    replay_original(host, remote, first, replay)
    # Check the original process before testing a replacement on the browser leg.
    browser = (first, replay) if pending_delivery is not None else None
    if browser is not None:
        instance = f"systemctl show {builder['unit']} -p InvocationID --value"
        original_worker = host.succeed(instance).strip()
    elif result_route:
        check_unavailable(host, remote, replay, results[name, revisions[-1]])
    for revision in revisions:
        check_input_separation(host, remote, revision)
    with subtest(f"{name} retains selected closures across real worker garbage collection"):
        check_retention(host, targets)
        assert replay_snapshot(host, remote) == replay[-1]
        for revision in revisions:
            staging.cold(host, revision)
    # Each provider has its own empty destination. The two evaluator
    # guests also built these paths independently for the direct comparison.
    # Historical GET rechecks the original evaluator grant. Keep the
    # alternate evaluator guest ready to reopen its existing journal.
    if browser is None:
        remote.shutdown()
    else:
        remote.succeed("systemctl stop scheduled-evaluator scheduled-cache", timeout=timeout)
    if pending_delivery is not None:
        first_transfer, prior_deliveries = pending_delivery
        with subtest("Recover the Iets order after another controller retains the same output"):
            first_transfer.challenge(host, targets)
            first_transfer.replay(prior_deliveries[0])
            # The two evaluators may report the jobs in different orders.
            foreign = {tuple(row.selection["job"]): (row.selection, json.loads(controller.succeed(f"cat {ack}")))
                       for row, ack in ((first_transfer.row, first_transfer.ack),
                                        (first_transfer.sibling, first_transfer.sibling_ack))}
        finish_receiver(controller, receiver, tools["controller"], prior_deliveries, "iets")
        if direct_trial is not None:
            direct_trial.offline()
        pending_delivery = None
    with subtest(f"{name} delivers selected closures to a cold receiver"):
        deliveries, transfer = receive_outputs(host, destination, client, targets)
        if tools["outputCache"] == "niks3":
            assert transfer is not None
            assert transfer.first == (host is controller)
            if transfer.first:
                # Keep the original pending sender and live receiver until
                # the second provider finishes. Leave the cache offline.
                transfer.stop_cache()
                if direct_trial is not None:
                    direct_trial.compare(transfer, deliveries)
                pending_delivery = transfer, deliveries
                continue
            assert browser is not None
            remote.succeed("systemctl start scheduled-evaluator", timeout=timeout)
            remote.wait_for_open_port(tools["evaluatorPort"], timeout=timeout)
            transfer.replay(deliveries[0], browser)
            assert original_worker and host.succeed(instance).strip() == original_worker
            check_unavailable(host, remote, replay, results[name, revisions[-1]])
            # The acknowledged first run keeps its history after worker loss.
            assert first is not None
            link = run_url(host, first[1], first[3])
            detail = shlex.join([tools["curl"], "-fsS", "--max-time", "10", "-H", "Accept: application/json", link])
            deadline = time.monotonic() + timeout.total_seconds()
            while True:
                historical = json.loads(host.succeed(detail))
                assert historical["id"] == 1 and historical["source"] == snapshots["one"]
                assert all(row["publication"] is None and row["outputPath"] is None and row["worker"] is None
                           for row in historical["builds"]), historical
                if historical["status"] != "pending":
                    break
                assert time.monotonic() < deadline, historical
                time.sleep(0.2)
            assert historical["status"] == historical["evaluation"]["status"] == "succeeded", historical
            result = results[name, "one"]
            check_builds(historical, 1, result["reports"], result["realized"], online=False)
            assert replay_snapshot(host, remote) == replay[-1]
            with subtest("Trace both historic Perl rows after replacement and reject a crossed confirmation"):
                transfer.recover_worker(browser, instance, original_worker, deliveries, foreign)
            assert replay_snapshot(host, remote) == replay[-1]
            with subtest("Submit a cold approved build and replay its direct delivery with the worker offline"):
                deliveries.append(direct_delivery(host, remote, destination, client, transfer))
            with subtest("Recover a managed remote submission and verify its selected receiving closure"):
                deliveries.append(approved_build(host, remote, destination, tools["executor"], inputreplica, transfer))
            with subtest("Run an approved build on a cold foreground worker and refuse managed publication"):
                approved_build(host, remote, destination, tools["executor"], inputreplica)
            remote.shutdown()
    finish_receiver(host, destination, client, deliveries, name, transfer)

assert pending_delivery is None
compare(results, alternate_case)
