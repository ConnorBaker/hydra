

def journal_snapshot():
    # Compare both complete report sequences, including attribution and order.
    statement = """
        SELECT invocation, number, hex(source), next_ordinal, quote(outcome), ordinal, hex(report)
        FROM hydra_eval_attempts LEFT JOIN hydra_eval_reports USING (invocation, number)
        ORDER BY invocation, number, length(ordinal), ordinal
    """
    return kube4.succeed(join([
        settings["sqlite"], "-readonly", "-cmd", ".timeout 5000", settings["evaluatorJournal"], statement,
    ]))


def active_producers(lane):
    # A writer probe could wake the FIFO reader. Observe its command instead.
    profile = json.loads(lane["early"][3]["source"])
    return kube4.succeed(
        f'executable={quote(profile["executable"])}; gate={quote(profile["evaluationArgs"][-1])}; '
        'for exe in /proc/[0-9]*/exe; do '
        'test "$(readlink "$exe")" = "$executable" || continue; '
        'grep -Fxzq -- "$gate" "${exe%/exe}/cmdline" && echo "$exe"; done; true'
    ).splitlines()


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
