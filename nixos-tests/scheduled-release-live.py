"""Observe the ordered release projection without blocking evaluation or launch."""

import hashlib


def sha(data):
    return hashlib.sha256(data).hexdigest()


def classify(observed):
    # The wrapper append precedes exec. It alone cannot establish a build.
    for key in ("joined", "validOutput"):
        if key in observed and observed[key]["journal"]["open"]:
            assert "absentAfterSeal" not in observed
            return "before-seal"
    if "absentAfterSeal" in observed:
        return "after-seal"
    return "unknown"


def observe_release(start, occurrence, output):
    def now():
        return (time.monotonic_ns() - start) // 1000

    observed = {}
    identity = None
    previous = 0
    joined = f"{boundary}/execution/{occurrence}.quiescence"
    # A single statement fixes the binding, first report and producer frontier.
    # Keep the cost independent of the number of later reports.
    sample = query(journal, "SELECT hex(a.source),a.outcome IS NULL,a.next_ordinal,hex(r.report) "
                   "FROM hydra_eval_attempts a LEFT JOIN hydra_eval_reports r "
                   "ON a.invocation=r.invocation AND a.number=r.number AND r.ordinal='0' "
                   "WHERE a.invocation='1' AND a.number='0'")
    while now() < 360_000_000:
        progress = {}
        if "wrapper" not in observed:
            lo = now()
            wrapper_lines = controller.succeed(f"cat {state}/builds")
            hi = now()
            if wrapper_lines:
                assert wrapper_lines.endswith("\n") and len(wrapper_lines.splitlines()) == 1, wrapper_lines
                progress["wrapper"] = (lo, hi, sha(wrapper_lines.encode()))
            elif "seal" in observed:
                observed.setdefault("absentAfterSeal", [lo, hi])
        if "wrapper" in progress or "wrapper" in observed:
            if "validOutput" not in observed:
                lo = now()
                if not _worker_invalid(controller, builder, output):
                    progress["validOutput"] = (lo, now(), output)
            if "joined" not in observed:
                lo = now()
                digest = controller.succeed(f"if test -s {joined}; then sha256sum {joined}; fi")
                if digest:
                    progress["joined"] = (lo, now(), digest.split()[0])

        lo = now()
        row = producer.succeed(sample).strip()
        hi = now()
        if row:
            source, opened, count, head = row.split("|")
            assert int(count) >= previous and ("seal" not in observed or opened == "0")
            previous = int(count)
            if head:
                if identity is None:
                    identity = (source.lower(), bytes.fromhex(head))
                    observed["firstReport"] = [lo, hi]
                assert identity == (source.lower(), bytes.fromhex(head))
            assert bool(head) == (previous > 0)
            cut = {"open": opened == "1", "count": previous, "windowUsec": [lo, hi]}
            for key, (begin, end, value) in progress.items():
                assert head
                observed[key] = {"windowUsec": [begin, end], "value": value, "journal": cut}
            if not cut["open"]:
                observed.setdefault("seal", cut)
                if identity and "joined" in observed and "validOutput" in observed:
                    return identity, observed
        else:
            assert identity is None and not progress
        time.sleep(0.2)
    raise AssertionError(("missing functional milestone", previous, observed))


def reports_digest(host, db, table):
    ordered = query(db, f"SELECT ordinal,hex(report) FROM {table} ORDER BY CAST(ordinal AS INTEGER)")
    return host.succeed(f"set -o pipefail; {ordered} | sha256sum", timeout=timeout).split()[0]


with subtest("Start all three recurring drivers before submitting the release"):
    assert latest() is None
    drv, output = release_oracle()
    assert _worker_invalid(controller, builder, drv, output) == {drv, output}
    assert _worker_invalid(producer, builder, output) == {output}
    page = controller.succeed(shlex.join(curl + ["-H", "Accept: text/html"]))
    field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', page)
    assert field is not None
    token = field[1]
    for driver in drivers:
        start_live_driver(controller, driver)
    start = time.monotonic_ns()
    submit(token)

with subtest("Check the open-loop observations against the completed release"):
    request = str(2**63)
    occurrence = f"{request}-0-0"
    (source, raw), events = observe_release(start, occurrence, output)
    first = json.loads(raw)
    assert first["attrPath"] == selection["name"] and first["system"] == tools["system"]
    assert first["drvPath"] == drv and first["outputs"] == {"out": output}
    count = events["seal"]["count"]
    assert count == 8204, events
    terminal = json.loads(producer.succeed(query(journal, "SELECT CAST(outcome AS TEXT) FROM hydra_eval_attempts")))
    nonce = terminal["unit"].removeprefix("hydra-iets-").removesuffix(".service")
    assert re.fullmatch("[0-9a-f]{32}", nonce)
    exit_record = json.loads(producer.succeed(f"cat {state}/managed/{nonce}.exit.json"))
    command = exit_record["command"]
    assert command["nonce"] == nonce and bytes(command["source"]).hex() == source
    assert command["invocation"] == "1" and command["attempt"] == "0" and command["provider"] == "iets"
    assert exit_record["exitCode"] == 0 and exit_record["reports"] == count
    # Wait separately for the controller copy and both settled charges.
    cursor = query(ledger, "SELECT request_id,generation,operation,next_ordinal,report_count "
                   "FROM hydra_queue_report_cursor")
    controller.wait_until_succeeds(cursor + f" | grep -Fx '1|0|17|{count}|{count}'", timeout=timeout)
    assert read(ledger, "SELECT count(*) FROM hydra_queue_report_rows") == str(count)
    reports = reports_digest(producer, journal, "hydra_eval_reports")
    assert reports == reports_digest(controller, ledger, "hydra_queue_report_rows")
    grants = ("SELECT g.request_id,g.generation,g.operation,g.claimant,g.assignment,g.slot_held,r.state "
              "FROM hydra_resource_reserved_grants g JOIN hydra_resource_reserved_requests r "
              "USING(request_id,generation) ORDER BY g.operation")
    expected = f"1|0|17|7|0|0|succeeded\n{request}|0|29|19|0|0|succeeded"
    controller.wait_until_succeeds(f"test \"$({query(ledger, grants)})\" = {shlex.quote(expected)}", timeout=timeout)
    for driver in drivers:
        controller.succeed(f"systemctl is-active --quiet live-{driver}")
    controller.succeed("systemctl stop " + " ".join(f"live-{driver}" for driver in drivers))

    intent = json.loads(read(registry, "SELECT CAST(evidence AS TEXT) FROM hydra_realization_intents"))
    citation = intent["headlessReport"]
    assert (citation["authority"], citation["binding"]) == (route["authority"], source)
    assert [citation[k] for k in ("invocation", "attempt", "ordinal", "operation", "assignment")] == [
        "1", "0", "0", "17", "0"]
    assert citation["name"] == first["attrPath"] and citation["output"] == "out"
    assert citation["derivation"] == drv and citation["outputs"] == [["out", output]]
    (offer,) = intent["placements"]
    descriptor = json.loads(offer["descriptor"].removeprefix("hydra-realization:1:"))
    assert descriptor["derivationPath"] == drv and descriptor["outputPath"] == output
    grant = read(ledger, "SELECT CAST(descriptor AS TEXT) FROM hydra_resource_reserved_grants WHERE operation='29'")
    assert json.loads(grant) == {"work": offer["descriptor"], "demand": placement["demand"]}
    admission, transcript = builder_join(controller, builder, occurrence)
    assert admission["descriptor"] == grant and admission["operation"] == "29" and admission["claimant"] == "19"
    result = json.loads(transcript)
    assert result["protectedOutput"] is True
    (built,) = json.loads(result["report"])
    assert built["drvPath"] == drv and built["outputs"] == {"out": output}
    assert read(ledger, "SELECT state FROM hydra_resource_worker_launches") == "retired-claimed"
    joined = f"{boundary}/execution/{occurrence}.quiescence"
    assert controller.succeed(f"sha256sum {joined}").split()[0] == events["joined"]["value"]
    wrapper_lines = controller.succeed(f"cat {state}/builds")
    assert sha(wrapper_lines.encode()) == events["wrapper"]["value"]
    (call,) = wrapper_lines.splitlines()
    assert f"--out-link {boundary}/execution/output-{occurrence}/result " in call
    assert call.endswith(f" -- {drv}^out")
    assert _worker_invalid(producer, builder, output) == {output}
    producer.fail(f"test -e {shlex.quote(published + '/' + narinfo(output))}")
    refs = shlex.join([nix_store, "--store", "local", "-qR", drv])
    paths = producer.succeed(refs).splitlines()
    assert len(paths) == 778 and set(paths) == set(controller.succeed(refs).splitlines())
    controller.succeed(f"set -o pipefail; {refs} | xargs {nix_store} --store local --verify-path", timeout=timeout)
    controller.succeed(shlex.join([nix_store, "--store", "local", "--verify-path", output]))
    assert controller.succeed(shlex.quote(output + "/bin/hello")) == "Hello, world!\n"
    submit(token)
    deadline = time.monotonic() + timeout.total_seconds()
    final = latest()
    while final["status"] == "pending" and time.monotonic() < deadline:
        time.sleep(0.2)
        final = latest()
    assert final["id"] == 1 and final["status"] == "succeeded", final
    (build,) = final["builds"]
    # No worker result route is configured. Check the reported path here.
    # The joined worker report and verified output above supply independent evidence.
    assert build["status"] == "succeeded" and build["selection"] == selection
    assert build["derivationPath"] == drv and build["reportedPath"] == output
    assert build["outputPath"] is None and build["worker"] is None and build["publication"] is None
    print("HYDRA_RELEASE_LIVE " + json.dumps({
        "revision": release_pin["rev"], "derivation": drv, "output": output,
        "occurrence": occurrence, "intervalMs": interval, "reportsSha256": reports,
        "sourceSha256": sha(bytes.fromhex(source)), "firstSha256": sha(raw),
        "events": events, "builderOrder": classify(events),
    }, sort_keys=True), flush=True)
