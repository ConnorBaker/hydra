"""Observe independent scheduler sweeps without holding a report or dispatch."""

import hashlib


drivers = ("reconcile", "execute-evaluations", "execute-realizations")
interval = 50  # milliseconds between completed sweeps


def start_live_driver(machine, driver):
    machine.succeed(shlex.join(["systemd-run", "--unit", f"live-{driver}", tools["scheduler"],
                                driver, f"{state}/queue.json"]))
    machine.wait_for_unit(f"live-{driver}.service", timeout=timeout)


def recover_controller(machine, producer, detail):
    # Permit admission but no execution. The producer and input replica stay up.
    start_live_driver(machine, "reconcile")
    held = ("SELECT g.request_id,g.generation,g.operation,g.claimant,g.assignment,g.slot_held,r.state,"
            "CAST(c.resource AS TEXT),c.units "
            "FROM hydra_resource_reserved_grants g JOIN hydra_resource_reserved_requests r "
            "USING(request_id,generation) JOIN hydra_resource_reserved_charges c "
            "USING(request_id,generation,operation) WHERE r.winning_operation=g.operation")
    expected = "1|0|17|7|0|1|pending|eval|1"
    machine.wait_until_succeeds(query(ledger, held) + " | grep -Fx " + shlex.quote(expected), timeout=timeout)
    boot = "cat /proc/sys/kernel/random/boot_id"
    previous = machine.succeed(boot).strip()
    lineage = "SELECT hex(identity) FROM hydra_resource_reserved_lineage WHERE singleton=1"
    settings = (f"sha256sum {state}/queue.json {state}/gateway.json {state}/cache.env "
                f"{boundary}/worker.json {boundary}/execution/boundary.json")

    def snapshot():
        assert read(machine, ledger, held) == expected
        history = replay_snapshot(machine, producer)
        assert {key: len(rows) for key, rows in history.items() if rows} == {"runs": 1, "requests": 1, "grants": 1}
        identity = read(machine, ledger, lineage)
        assert len(identity) == 64
        return history, identity, machine.succeed(settings)

    before = snapshot()
    cache_env = machine.succeed(f"cat {state}/cache.env").strip()
    assert cache_env.startswith("NIX_CONFIG=extra-trusted-public-keys = ")
    verify = shlex.join(["env", cache_env, nix, "--store", "local", "store", "verify",
                         "--recursive", "--sigs-needed", "1", tools["bash"]])
    machine.succeed(verify, timeout=timeout)
    machine.succeed(f"systemctl is-active --quiet live-reconcile && touch {state}/verified-base && sync",
                    timeout=timeout)
    machine.crash()
    machine.start()
    machine.wait_for_unit("multi-user.target", timeout=timeout)
    current = machine.succeed(boot).strip()
    assert previous and current and previous != current
    machine.succeed(verify, timeout=timeout)
    # Allow SQLite to recover a hot journal without creating a replacement database.
    for database in (registry, ledger):
        machine.succeed(shlex.join([sqlite, f"file:{database}?mode=rw", "SELECT count(*) FROM sqlite_master"]))
    assert snapshot() == before
    machine.succeed(f"systemctl start scheduled-web {builder['unit']}", timeout=timeout)
    for port in (3000, builder["port"]):
        machine.wait_for_open_port(port, addr="127.0.0.1", timeout=timeout)
    machine.wait_until_succeeds(detail, timeout=timeout)
    latest = json.loads(machine.succeed(detail))["latest"]
    assert latest["id"] == 1 and latest["status"] == "pending" and not latest["builds"], latest
    assert snapshot() == before
    print(f"Controller reboot {previous} -> {current} retained evaluation grant {expected}", flush=True)


def submit_live(machine, producer, post, url, revision, invocation, detail, token):
    # The replica is online before submission. No wrapper waits for the driver.
    staging.cold(machine, revision)
    staging.after_grant(producer, revision)
    inventory(machine, f"{state}/before")
    cut = compare_wake and invocation == 1
    if invocation == 1:
        # Bootstrap the empty ledger. Only the continuous drivers may recover the pending run.
        machine.succeed(scheduler("reconcile"), timeout=timeout)
        if cut:
            start = time.monotonic_ns()
            submit_and_restart(machine, producer, post, url, detail, invocation, token, replay=False)
            recover_controller(machine, producer, detail)
            staging.cold(machine, revision)
            # Require cold paths in both the pre-submission and post-boot inventories.
            inventory(machine, f"{state}/after-boot")
            machine.succeed(f"cat {state}/after-boot >> {state}/before")
        for driver in drivers:
            start_live_driver(machine, driver)
    if not cut:
        start = time.monotonic_ns()
        assert machine.succeed(post) == f"303 {url}"
    return start


def journal_sample(producer, invocation, source):
    # One fresh statement, issued AFTER the controller observations. A second
    # report between this and an earlier query is a legitimate extension.
    rows = read(producer, journal, "SELECT lower(hex(a.source)),a.outcome IS NULL,a.next_ordinal,"
                "r.ordinal,hex(r.report) FROM hydra_eval_attempts a LEFT JOIN hydra_eval_reports r "
                f"USING(invocation,number) WHERE a.invocation='{invocation}' AND a.number='0'")
    if not rows:
        return {}, "not-seen"
    reports = {}
    for row in rows.splitlines():
        binding, opened, count, ordinal, raw = row.split("|")
        assert binding == source
        if ordinal:
            assert int(ordinal) not in reports
            reports[int(ordinal)] = bytes.fromhex(raw)
    assert set(reports) == set(range(int(count))) and len(reports) <= len(selections)
    if opened == "0":
        return reports, "sealed"
    if not reports:
        return reports, "empty-open"
    return reports, "both-open" if len(reports) == len(selections) else "prefix-open"


def builder_order(events):
    # The selected job ran between the wrapper append and quiescence.
    # Use program order even when driver observations share a millisecond.
    absent = events["lastAbsentScan"]
    after = absent is not None and absent["afterSeal"]
    if events["joined"]["laterJournal"] in ("prefix-open", "both-open"):
        assert not after
        return "before-seal"
    return "after-seal" if after else "unknown"


def observe_live(machine, producer, provider, revision, invocation, source, start):
    # Driver completion samples include observation overhead. Never compare
    # clocks between guests. Resource units describe reservations only.
    def elapsed():
        return (time.monotonic_ns() - start) // 1000000

    stage = {}
    first_grant = {}
    released = {}
    evidence = {}
    stages = {}
    baseline = (invocation - 1) * len(selections)
    calls = []
    previous_scan = None
    charges = {"eval": 0, "build": 0}
    sql = ("SELECT g.request_id,g.generation,g.operation,g.slot_held,r.state,CAST(c.resource AS TEXT),c.units "
           "FROM hydra_resource_reserved_grants g JOIN hydra_resource_reserved_requests r "
           "USING(request_id,generation) JOIN hydra_resource_reserved_charges c "
           "USING(request_id,generation,operation)")
    # Include the outage in elapsed samples but bound post-boot sweeps separately.
    deadline = 1000 * timeout.total_seconds()
    if compare_wake and invocation == 1:
        deadline += elapsed()
    while elapsed() < deadline:
        grant_rows = read(machine, ledger, sql).splitlines()
        grants = {}
        usage = {"eval": 0, "build": 0}
        for line in grant_rows:
            request, generation, operation, held, status, resource, units = line.split("|")
            assert generation == "0" and request not in grants and units == "1"
            assert (operation, resource) in (("17", "eval"), ("29", "build"))
            grants[request] = (status, held)
            first_grant.setdefault(request, elapsed())
            if held == "0":
                released.setdefault(request, elapsed())
            usage[resource] += int(held)
        for resource, count in usage.items():
            assert count <= 1
            charges[resource] = max(charges[resource], count)
        if all(usage.values()):
            stage.setdefault("chargedTogether", elapsed())

        # Only a later scan can establish absence after an observed seal.
        scan = {"startedMs": elapsed(), "afterSeal": "seal" in stage}
        raw_calls = machine.succeed(f"cat {state}/builds")
        assert not raw_calls or raw_calls.endswith("\n")
        observed_calls = raw_calls.splitlines()
        assert len(observed_calls) >= baseline
        assert observed_calls[:len(calls)] == calls
        calls = observed_calls
        observed = []
        seen = set()
        for call in calls[baseline:]:
            match = re.search(r"/execution/output-([0-9]+)-0-0/result ", call)
            assert match, call
            request = match[1]
            assert request not in seen
            seen.add(request)
            events = stages.setdefault(request, {})
            if "wrapper" not in events:
                events["lastAbsentScan"] = previous_scan
                observed.append((events, "wrapper", elapsed(), hashlib.sha256(call.encode()).hexdigest()))
            joined = f"{boundary}/execution/{request}-0-0.quiescence"
            if "joined" not in events:
                code, digest = machine.execute(f"test -s {joined} && sha256sum {joined}")
                if code == 0:
                    observed.append((events, "joined", elapsed(), digest.split()[0]))
        previous_scan = scan
        rows, status = journal_sample(producer, invocation, source)
        at = elapsed()
        assert "seal" not in stage or status == "sealed"
        assert evidence.items() <= rows.items()
        evidence = rows
        for ordinal in rows:
            stage.setdefault(f"report{ordinal}", at)
        for events, label, stamp, digest in observed:
            assert rows
            events[label] = {"observedMs": stamp, "laterJournal": status, "checkedMs": at,
                             "ordinals": sorted(rows), "sha256": digest}
        if status == "sealed":
            stage.setdefault("seal", at)
            if (len(stages) == len(selections) and all("joined" in event for event in stages.values())
                    and len(grants) == invocation * 3 and all(g == ("succeeded", "0") for g in grants.values())):
                break
        time.sleep(0.05)
    else:
        raise AssertionError((stage, stages, grants, calls))
    for driver in drivers:
        machine.succeed(f"systemctl is-active --quiet live-{driver}")
    for request in stages:
        stages[request].update(grantMs=first_grant[request], releasedMs=released[request])
    stage.setdefault("chargedTogether", None)
    record = {"bindingSha256": hashlib.sha256(bytes.fromhex(source)).hexdigest(),
              "evaluatorGrantMs": first_grant[str(invocation)], "evaluatorReleasedMs": released[str(invocation)],
              "provider": provider, "revision": revision, "invocation": invocation, "attempt": 0,
              "source": snapshots[revision], "intervalMs": interval, "driverObservedMs": stage,
              "sampledPeakHeldUnits": charges, "cpuUsec": None, "memoryBytes": None,
              "sha256": {i: hashlib.sha256(raw).hexdigest() for i, raw in evidence.items()},
              "requests": stages}
    return evidence, record


def live_jobs(machine, producer, provider, client, revision, invocation, authority, source, attempt, start):
    observed, sample = observe_live(machine, producer, provider, revision, invocation, source, start)
    reports = reports_at(producer, attempt, source, sealed=True)
    assert reports == observed
    terminal = read(producer, journal, f"SELECT CAST(outcome AS TEXT) FROM hydra_eval_attempts WHERE {attempt}")
    check_exit(producer, provider, revision, invocation, source, attempt, json.loads(terminal)["unit"])
    root, payload, expected = staging.inputs[revision]
    for path in (root, payload):
        input_access(staging.cache, path, 200)
    staging.offline(producer)
    verify_input(producer, "daemon", root, expected)
    facts = facts_of(producer, reports, revision)
    assert set(facts) == set(names.values())
    (prerequisite,) = {shared_input(producer, drv, revision) for drv, _ in facts.values()}
    common, shared = prerequisite
    check_absent(producer, shared)
    producer.fail(f"test -e {shlex.quote(published + '/' + narinfo(shared))}")
    waiting = {}
    for ordinal, raw in reports.items():
        request, _, inspected = inspect_report(machine, producer, authority, invocation, source, ordinal, raw)
        assert request not in waiting
        waiting[request] = inspected
        events = sample["requests"][request]
        assert all(ordinal in events[k]["ordinals"] for k in ("wrapper", "joined"))
        events["ordinal"] = ordinal
    assert set(waiting) == set(sample["requests"])
    realized = {}
    retained = {}
    for request, (ordinal, report, descriptor, refs, dependency) in waiting.items():
        drv, outputs = report["drvPath"], report["outputs"]
        for path in (drv, dependency, common, shared, *known_paths(outputs)):
            assert machine.execute(shlex.join(["grep", "-Fx", path, f"{state}/before"]))[0] == 1, path
        assert common in refs and shared not in refs
        grant = checked_grant(machine, request, descriptor, 0)
        name, _, paths, _ = check_join(machine, producer, client, provider, revision, request, grant,
                                       waiting[request], prerequisite)
        events = sample["requests"][request]
        joined = f"{boundary}/execution/{request}-0-0.quiescence"
        assert machine.succeed(f"sha256sum {joined}").split()[0] == events["joined"]["sha256"]
        (call,) = [line for line in machine.succeed(f"cat {state}/builds").splitlines()
                   if line.endswith(f" -- {drv}^dev")]
        assert hashlib.sha256(call.encode()).hexdigest() == events["wrapper"]["sha256"]
        # check_join verified the cold selected output and its in-builder log.
        events["builderOrder"] = builder_order(events)
        assert name not in realized
        realized[name] = paths
        retained[name] = retain_build(machine, request, drv, paths, shared, not retained)
        sample["requests"][request].update(dev=paths["dev"], drv=drv)
    assert len(machine.succeed(f"cat {state}/builds").splitlines()) == invocation * len(selections)
    sample.update(authority=authority, controller=client)
    print("HYDRA_PAIRED_LIVE " + json.dumps(sample, sort_keys=True), flush=True)
    return reports, facts, realized, retained, prerequisite
