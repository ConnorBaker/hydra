with subtest("Submit both public forms and hold each physical attempt after the Nix process exits"):
    for lane in lanes:
        submit_lane(lane)
    assert lanes[0]["early"][0]["invocation"] != lanes[1]["early"][0]["invocation"]
    if split_evaluation:
        assert lanes[0]["early"][3]["operation"] != lanes[1]["early"][3]["operation"]
        for lane in lanes:
            evaluator = evaluator_hosts[lane["name"]]
            output = lane["realization"]["outputPath"]
            assert _worker_invalid(evaluator, settings, output) == {output}
            attempts = evaluator.succeed(join([
                settings["sqlite"], "-readonly", "-cmd", ".timeout 5000", settings["evaluatorJournal"],
                "SELECT invocation FROM hydra_eval_attempts",
            ]))
            assert attempts.splitlines() == [lane["early"][3]["invocation"]]
            assert active_producers(lane)


with subtest("Replace the frontend and recover both original held attempts"):
    web.replace()
    for lane in lanes:
        replay(lane)
        assert check_early(lane) == lane["early"]

# The other lane finishes before the cut, since its builder may host the writer.
live, finished = sorted(lanes, key=lambda lane: lane["node"] != active_node)
assert live["node"] != before[1]


def held_slot(lane):
    slot = web.query(lane, "SELECT xmin, ctid FROM hydra_reserved_launch_completion.slot_grants WHERE held")
    assert slot and len(slot.splitlines()) == 1
    return slot


def check_retained_records():
    for lane in lanes:
        receipt, grant, _, _, intent = lane["early"]
        assert (web.receipt(lane), web.grant(lane), web.registration(lane)) == (receipt, grant, intent)
        assert web.execution(lane) == (live["early"][2] if lane is live else settled)


def held_identity(lane):
    guest = servers[lane["node"]]
    state = settings["state"]
    # Compare the same process (boot, PID, start tick), single Nix launch and
    # physical slot row across the outage, before the PostgreSQL writer changes.
    process = guest.succeed(
        f'cat /proc/sys/kernel/random/boot_id {state}/descendant && '
        f'cut -d " " -f 22 /proc/$(cat {state}/descendant)/stat'
    )
    (launch,) = guest.succeed(f"cat {state}/build-invocations").splitlines()
    return process, launch, held_slot(lane)


with subtest("Lose the worker daemon while its independent build unit stays charged"):
    host = servers[live["node"]]
    unit = settings["unit"]
    main = f"systemctl show --property=MainPID --value {unit}"
    original = int(host.succeed(main))
    assert original > 1
    identity = held_identity(live)
    host.succeed(f"kill -KILL {original}")
    host.wait_until_succeeds(f"systemctl is-failed --quiet {unit}", timeout=timeout)
    host.wait_for_closed_port(settings["port"], timeout=timeout)
    assert host.succeed(f"systemctl show --property=ExecMainStatus --value {unit}").strip() == "9"
    assert check_early(live) == live["early"]
    replay(live)
    assert check_early(live) == live["early"] and held_identity(live) == identity
    host.succeed(f"systemctl is-failed --quiet {unit} && systemctl start {unit}")
    host.wait_for_open_port(settings["port"], timeout=timeout)
    restarted = int(host.succeed(main))
    assert restarted > 1 and restarted != original
    assert check_early(live) == live["early"] and held_identity(live) == identity

with subtest("Complete one selection with its evaluator open and then close that evaluation"):
    settled = settle(finished)


def check_fresh_report(run, binding, *, terminal):
    producer = json.loads(bytes.fromhex(run["binding"][2:]))["producer"]
    assert producer["profile"] == live["evaluator"]["key"] and producer["authority"] == AUTHORITY
    assert bytes(producer["operation"]).hex() != live["early"][3]["operation"]
    source = b"\0hydra.jobset-operation.v1" + bytes(producer["operation"]) + bytes(producer["journalSource"])
    statement = f"""
        SELECT hex(a.source) AS source, CAST(a.outcome AS TEXT) AS outcome, CAST(r.report AS TEXT) AS report
        FROM hydra_eval_attempts a JOIN hydra_eval_reports r USING (invocation, number)
        WHERE invocation='{run["invocation"]}' AND number='{binding["attempt"]}'
          AND ordinal='{int(binding["ordinal"])}'
    """
    (row,) = json.loads(kube4.succeed(join([
        settings["sqlite"], "-readonly", "-json", "-cmd", ".timeout 5000", settings["evaluatorJournal"], statement,
    ])))
    assert bytes.fromhex(row["source"]) == source
    assert row["outcome"] == ('"completed"' if terminal else None)
    report = json.loads(row["report"])
    assert report["attrPath"] == live["output"]
    assert json.loads(bytes.fromhex(binding["evidence"][2:])) == {
        "derivationPath": report["drvPath"], "outputs": [["out", report["outputs"]["out"]]],
    }


def replay_admission(browser, token, invocation):
    # A redirect alone cannot distinguish a fresh admission from a replay.
    browser.submit(token, replay=True)
    page = kube4.succeed(join(browser.curl + [
        "--cookie", "", "--location", "--max-redirs", "1", "--header", "Accept: text/html",
        "--retry", "3", "--retry-max-time", "30",
        "--header", f"Origin: {browser.origin}", "--referer", browser.url,
        "--data-urlencode", f"triggerId={token}", browser.action,
    ]))
    assert f"This request was already registered as run {invocation}." in page, page
