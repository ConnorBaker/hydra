with subtest("An unreachable planner preserves the cursor; HiGHS then chooses one cold grant"):
    command = [tools["scheduler"], "schedule-managed-warm", schedule, "--once"]
    kube1.fail("systemctl is-active --quiet warm-jobset-planner.service", timeout=timeout)
    error = kube1.fail(shlex.join(command) + " 2>&1", timeout=timeout)
    assert "connection refused" in error.casefold() or "econnrefused" in error.casefold(), error
    assert managed_grant() is None and cursor() == "0:" and cold(None)
    assert sql("managed", "SELECT count(*) FROM hydra_resource_reserved.recoverable_grants") == "0"

    run("systemctl", "start", "warm-jobset-planner.service")
    kube1.wait_for_open_port(tools["plannerPort"], addr="127.0.0.1", timeout=timeout)
    assert run(*command).strip() == "managed warm admission pass finished"
    planner_report, = solver_reports()
    assert planner_report["selected"] == 1 and planner_report["snapshot"], planner_report
    grant = managed_grant()
    assert (grant["run"], grant["attempt"], grant["report"], grant["operation"],
            grant["claimant"], grant["generation"], grant["assignment"]) == (invocation, 0, 0, 81, 19, 0, 0)
    assert grant["held"] and grant["charges"] == [1] and grant["state"] == "pending"
    assert grant["launch"] is None and grant["actor"] is None and grant["receipt"] is None
    assert cursor().startswith("1:") and len(cursor()) > 2
    assert cold(None) and fleet()["charged"] and fleet()["epoch"] == 0
    assert_one_grant("managed")
    advertise = [tools["scheduler"], "advertise-managed-warm", visitor_config, "--once"]
    assert run(*advertise).strip() == "unchanged"
    assert sql("managed", "SELECT count(*) FROM hydra_executor_directory.roles") == "0"
    assert managed_grant() == grant
    run("systemctl", "stop", "warm-jobset-planner.service")


def confirm_route(uid, revision):
    # Only the assertion knows the expected Pod UID and directory revision.
    def observe(last):
        code, stdout = kube1.execute(shlex.join(advertise) + " 2>&1", timeout=timeout)
        if code and "unconfirmed managed worker instance" in stdout and not last:
            return False
        assert code == 0 and stdout.strip() == "advertised", (code, stdout)
        return True

    retry(observe, timeout=timeout)
    assert run(*advertise).strip() == "unchanged"
    assert sql("managed", """
        SELECT claimant, octet_length(journal), draining::int, revision,
               convert_from(worker,'UTF8'), convert_from(host,'UTF8'), port
          FROM hydra_executor_directory.roles
    """) == f"19|0|0|{revision+1}|{uid}|{address}|{worker_port}"


with subtest("The held visitor starts exactly the Pod admitted by the retained grant"):
    if tools["elected"]:
        hooks["start_scaler"]()
    else:
        run("systemctl", "start", "warm-jobset-scaler.service")
    retry(serving, timeout=timeout)
    live, = pods()
    pod, actor = live["metadata"]["name"], live["metadata"]["uid"]
    assert live["spec"]["nodeName"] == "kube1" and live["status"]["containerStatuses"][0]["restartCount"] == 0
    assert pod_exec(pod, "/bin/printenv", "HYDRA_WORKER_INSTANCE").strip() == actor
    if staging is None:
        assert pod_exec(pod, tools["nix"] + "/nix-store", "--store", "local", "--query", "--outputs", drv).strip() == out
    pod_exec(pod, "/bin/test", "!", "-e", out)

    confirm_route(actor, 0)
    assert managed_grant() == grant
    visit = [tools["scheduler"], "visit-managed-warm", visitor_config, "--once"]
    if staging is not None:
        staging.interrupt_staging()
        staging.import_image_signatures()
    run(*visit)
    fifo = wait_sandbox(pod)
    active = managed_grant()
    assert active == grant | {"actor": actor, "launch": "claimed"}, active
    assert_one_grant("managed")
    assert journal_state() == open_attempt and evaluation_held() == "t" and fleet()["charged"]
    assert solver_reports() == [planner_report]
    if staging is not None:
        staging.check_attachment()
    if tools["elected"] or tools["promotion"]:
        hooks["during_build"]()
        assert serving(None) and managed_grant() == active and wait_sandbox(pod) == fifo
    if "publication" in hooks:
        hooks["publication"].retain_worker()
        assert serving(None) and managed_grant() == active and wait_sandbox(pod) == fifo
    metadata = release_sandbox(pod, fifo, out)


with subtest("Complete the exact NAR receipt before the evaluator seals"):
    terminal, receipt = settle(invocation, grant, actor, drv, out, metadata)
    before = read_run()
    check_build(before, receipt)
    assert before["evaluation"]["status"] == "pending" and before["status"] != "succeeded", before
    assert journal_state() == open_attempt and evaluation_held() == "t"
    assert_one_grant("managed")
    assert sql("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "1"
    assert solver_reports() == [planner_report]
    if "publication" in hooks:
        hooks["publication"].recover(pod, actor, config, terminal, receipt)
    if staging is not None:
        staging.check_cleanup()
    retry(cold, timeout=timeout)


replace_gateway = not (tools["elected"] or tools["promotion"])
with subtest("Replay trigger and result with the worker absent"):

    unit = "warm-jobset-gateway.service"
    old_gateway = run("systemctl", "show", unit, "-p", "InvocationID", "--value").strip()
    if replace_gateway:
        run("systemctl", "restart", unit)
    wait_gateway()
    successor = run("systemctl", "show", unit, "-p", "InvocationID", "--value").strip()
    assert old_gateway and successor and (old_gateway != successor) == replace_gateway
    replay_trigger()
    http("/trigger", intent | {"force": False}, 409)
    observed = read_run()
    check_build(observed, receipt)
    assert observed["evaluation"]["status"] == "pending" and cold(None)
    assert managed_grant() == terminal and journal_state() == open_attempt

    evaluation_guest.succeed(f"printf '%s\\n' '\"release\"' > {quote(state + '/release.nix')}", timeout=timeout)
    retry(lambda _: journal_state() == f"{invocation}|0|1|f|f", timeout=timeout)
    # This dedicated direct evaluator accepts a successful exit as proof of its own quiescence.
    if staging is None:
        assert reconcile(reconcile_config) and evaluation_held() == "t"
        trusted = write("reconcile-success.json", reconcile_fields | {"trustDirectSuccess": True})
        retry(lambda _: reconcile(trusted) and evaluation_held() == "f", timeout=timeout)
    else:
        staging.check_evaluator_join()
        retry(lambda _: reconcile(reconcile_config) and evaluation_held() == "f", timeout=timeout)
    retry(lambda _: read_run()["status"] == "succeeded", timeout=timeout)
    check_build(read_run(), receipt)
    replay_trigger()
    assert_one_grant("ledger")
    assert_one_grant("managed")
    assert managed_grant() == terminal and cold(None) and not fleet()["charged"]
