

def journal_snapshot(exclude=None):
    # Compare both complete report sequences, including attribution and order.
    retained = "" if exclude is None else f"WHERE invocation != '{int(exclude)}'"
    statement = f"""
        SELECT invocation, number, hex(source), next_ordinal, quote(outcome), ordinal, hex(report)
        FROM hydra_eval_attempts LEFT JOIN hydra_eval_reports USING (invocation, number)
        {retained}
        ORDER BY invocation, number, length(ordinal), ordinal
    """
    return kube4.succeed(join([
        settings["sqlite"], "-readonly", "-cmd", ".timeout 5000", settings["evaluatorJournal"], statement,
    ]))


def check_retained():
    check_retained_records()
    assert held_identity(live) == identity
    wait_builder_gate(host, settings, live["early"][2]["occurrence"], timeout)


with subtest("Crash the evaluator host with one sealed and one open journal"):
    assert check_early(live) == live["early"]
    complete = check_evaluator_journal(kube4, seeded["profiles"], finished["name"], terminal=True)
    check_retained()
    journal = journal_snapshot()
    assert len(journal.splitlines()) == 5
    boot = "cat /proc/sys/kernel/random/boot_id"
    old_boot = kube4.succeed(boot).strip()
    assert active_producers(live) and not active_producers(finished)
    kube4.crash()
    web.kubectl("wait", "--for=condition=Ready=Unknown", "node/kube4", "--timeout=120s")
    check_retained()

with subtest("Read both retained prefixes on the rebooted evaluator without inventing a terminal"):
    kube4.start()
    kube4.wait_for_unit("k3s.service", timeout=timeout)
    new_boot = kube4.succeed(boot).strip()
    assert new_boot and new_boot != old_boot
    assert journal_snapshot() == journal
    web.kubectl("wait", "--for=jsonpath={.status.nodeInfo.bootID}=" + new_boot, "node/kube4", "--timeout=120s")
    web.kubectl("wait", "--for=condition=Ready", "node/kube4", "--timeout=120s")
    web.kubectl("rollout", "status", "deploy/hydra-evaluator", "--timeout=120s")
    check_retained()
    # Force both gateways to reconstruct from their authorities in fresh pods.
    web.replace()
    check_retained()
    for lane in lanes:
        replay(lane)
    assert check_early(live) == live["early"]
    finished["browser"].wait_for_result(finished["early"][0]["invocation"], evaluation="succeeded")
    assert check_evaluator_journal(kube4, seeded["profiles"], finished["name"], terminal=True) == complete
    check_retained()
    # Replaying an existing Start does not relaunch the unmanaged capture.
    # A real whole-action join still permits the original build to finish.
    joined = join_build(live)
    assert web.execution(live) == joined
    receipt, grant, _, _, intent = live["early"]
    run = live["browser"].wait_for_result(receipt["invocation"], evaluation="pending")
    assert run["evaluation"]["message"] == "The evaluator journal remains open", run
    assert (web.receipt(live), web.grant(live), web.registration(live)) == (receipt, grant, intent)
    assert host.succeed(f"cat {settings['state']}/build-invocations").splitlines() == [identity[1]]
    assert journal_snapshot() == journal
    assert not active_producers(live) and not active_producers(finished)


def evaluator_recovery_history():
    # Read each table independently so an extra registration or an unpaired
    # launch cannot disappear in a join. Each lane has its own database.
    return json.loads(web.query(live, """
        SELECT json_build_array(
          (SELECT json_agg(r ORDER BY invocation) FROM hydra_jobset_run_registry.runs r),
          (SELECT json_agg(b ORDER BY invocation) FROM hydra_realization_registration.bindings b),
          (SELECT json_agg(r ORDER BY request_id) FROM hydra_reserved_launch_completion.recoverable_requests r),
          (SELECT json_agg(g ORDER BY request_id) FROM hydra_reserved_launch_completion.recoverable_grants g),
          (SELECT json_agg(s ORDER BY request_id) FROM hydra_reserved_launch_completion.slot_grants s),
          (SELECT json_agg(l ORDER BY request_id) FROM hydra_reserved_launch_completion.launches l))
    """))


def fresh_records():
    # Neither request numbering nor assignment order identifies the winner.
    records = []
    for (original,), rows in zip(retained_history, evaluator_recovery_history(), strict=True):
        assert len(rows) == 2 and original in rows, rows
        (extra,) = [row for row in rows if row != original]
        records.append(extra)
    return records


with subtest("Admit a new evaluation beside the open attempt on the recovered journal"):
    retained_history = evaluator_recovery_history()
    (original_run,), (original_binding,) = retained_history[:2]
    browser = live["browser"]
    fresh = browser.form()
    assert fresh != live["token"]
    # The first build joined before this deletion. Keep its derivation and
    # inputs, but require another local build with substitution disabled.
    state = settings["state"]
    derivation = live["realization"]["derivationPath"]
    output = live["realization"]["outputPath"]
    host.succeed(join([settings["nixStore"], "--store", "local", "--delete", output]))
    assert _worker_invalid(host, settings, derivation, output) == {output}
    host.succeed(f"mv {state}/descendant {state}/first-descendant && "
                 f"mv {state}/descendant-joined {state}/first-descendant-joined && "
                 f"test ! -e {quote(output)} && test ! -L {quote(output)}")
    browser.submit(fresh)
    host.wait_until_succeeds(f"test -s {state}/descendant && test -f {quote(output)}", timeout=timeout)
    second, binding, request, assignment, slot, launch = fresh_records()
    invocation = second["invocation"]
    assert bytes.fromhex(second["trigger_id"][2:]).decode() == fresh
    assert receipt["invocation"] < invocation == binding["invocation"]
    assert binding["request_id"] != grant["request"]
    assert all(binding[key] == original_binding[key] for key in ("name", "selection", "evidence"))
    check_fresh_report(second, binding, terminal=False)
    assert journal_snapshot(exclude=invocation) == journal
    assert active_producers(live) and not active_producers(finished)
    assert all(row["request_id"] == binding["request_id"] and row["generation"] == 0
               for row in (request, assignment, slot, launch))
    assert request["winning_operation"] == assignment["operation"] == slot["operation"]
    assert request["state"] == "pending" and slot["held"]
    assert launch["assignment"] == assignment["assignment"]
    assert launch["state"] == "claimed" and launch["quiet_evidence"] is None
    occurrence = "-".join(str(assignment[key]) for key in ("request_id", "generation", "assignment"))
    assert occurrence != joined["occurrence"] and bytes.fromhex(launch["occurrence"][2:]).decode() == occurrence
    assert wait_builder_gate(host, settings, occurrence, timeout) == bytes.fromhex(launch["boundary"][2:]).decode()
    assert bytes.fromhex(launch["boundary"][2:]) == bytes.fromhex(joined["boundary"])
    release_evaluator(kube4, timeout, live["name"])
    browser.wait_for_evaluation(invocation)
    check_fresh_report(second, binding, terminal=True)
    assert journal_snapshot(exclude=invocation) == journal
    recovered_journal = journal_snapshot()
    assert len(recovered_journal.splitlines()) == len(journal.splitlines()) + 3


with subtest("Join the fresh build and replay the original open and new sealed evaluations"):
    host.succeed(f"printf '%s\\n' release > {state}/descendant-release", timeout=timeout)
    host.wait_until_succeeds(f"test -s {state}/descendant-joined", timeout=timeout)
    result = browser.wait_for_result(invocation, evaluation="succeeded")
    completed = [
        second, binding, request | {"state": "succeeded"}, assignment, slot | {"held": False},
        launch | {"state": joined["state"], "quiet_evidence": retained_history[-1][0]["quiet_evidence"]},
    ]
    postgres_eventually(lambda: fresh_records() == completed, "settlement of the recovered evaluator's fresh build")
    decision, transcript = builder_join(host, settings, occurrence)
    expected = {key: str(assignment[key]) for key in ("generation", "operation", "claimant", "assignment")}
    assert decision == expected | {
        "request": str(binding["request_id"]), "descriptor": bytes.fromhex(assignment["descriptor"][2:]).decode(),
        "decision": "admitted-bound-join",
    }
    work = json.loads(transcript)["work"]
    assert (work["derivationPath"], work["output"], work["expectedPath"]) == (derivation, "out", output)
    for token, expected_id in [(live["token"], receipt["invocation"]), (fresh, invocation)]:
        replay_admission(browser, token, expected_id)
        assert fresh_records() == completed
        assert journal_snapshot() == recovered_journal
    replay(finished)
    assert web.execution(finished) == settled
    first_epoch, second_epoch = (
        json.loads(bytes.fromhex(row["binding"][2:]))["producer"]["historyEpoch"]
        for row in (original_run, second)
    )
    assert first_epoch != second_epoch
    for epoch, observed in ((first_epoch, run), (second_epoch, result)):
        prior = browser.historical_run(epoch, observed["id"], status=observed["status"])
        assert prior["evaluation"] == observed["evaluation"] and prior["source"] == observed["source"], prior
        (historical_build,) = prior["builds"]
        (observed_build,) = observed["builds"]
        for field in ("selection", "status", "worker", "derivationPath", "outputPath"):
            assert historical_build[field] == observed_build[field], prior
    assert journal_snapshot() == recovered_journal
    assert fresh_records() == completed
    assert not active_producers(live) and not active_producers(finished)
    commands = host.succeed(f"cat {state}/build-invocations").splitlines()
    assert len(commands) == 2 and commands[0] == identity[1]
    host.succeed(join([settings["nixStore"], "--store", "local", "--verify-path", output]))
    assert host.succeed(join(["cat", output])) == live["name"] + " Kubernetes Hydra artifact\n"
