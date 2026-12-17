

with subtest("A fresh saved trigger admits a distinct cold build through the retained Service"):
    assert cold(None) and not fleet()["charged"]
    write("fresh", "next")
    second_intent = {"triggerId": secrets.token_hex(16), "force": True}
    write("second-trigger.json", second_intent)
    second_response = http("/trigger", second_intent, 202)
    second_id = second_response["runId"]
    assert second_id > invocation and not second_response["replayed"]
    second_record = json.loads(trigger_row(second_id))
    assert second_record["id"] == second_id and second_record["token"] == second_intent["triggerId"]
    second_epoch = json.loads(second_record["binding"])["producer"]["historyEpoch"]
    second_path = f"/runs/{second_epoch}/{second_id}"
    retry(lambda _: reconcile_request(reconcile_config, second_intent), timeout=timeout)
    second_report = json.loads(sql("evaluator", f"""
        SELECT convert_from(report,'UTF8') FROM hydra_evaluation_journal.reports
         WHERE invocation={int(second_id)} AND number=0
    """))
    second_drv, second_out = second_report["drvPath"], second_report["outputs"]["out"]
    assert second_report["attrPath"] == ["ci", "job"] and second_drv != drv and second_out != out
    assert cold(None) and managed_grant(second_id) is None
    run("systemctl", "start", "warm-jobset-planner.service")
    kube1.wait_for_open_port(tools["plannerPort"], addr="127.0.0.1", timeout=timeout)
    assert run(*command).strip() == "managed warm admission pass finished"
    # A completed one-row registration round wraps to the start of the
    # new cut. The first page revisits the terminal request without work.
    assert cursor().startswith("2:") and managed_grant(second_id) is None and cold(None)
    # The scheduler handles an empty snapshot locally.
    assert managed_grant() == terminal and solver_reports() == [planner_report]
    assert run(*command).strip() == "managed warm admission pass finished"
    assert cursor().startswith("3:")
    second_grant = managed_grant(second_id)
    assert second_grant["request"] != grant["request"] and second_grant["run"] == second_id
    assert second_grant["held"] and second_grant["charges"] == [1] and second_grant["launch"] is None
    assert second_grant["receipt"] is None and second_grant["claimant"] == 19
    assert [row["selected"] for row in solver_reports()] == [1, 1]
    retry(serving, timeout=timeout)
    fresh_worker, = pods()
    second_pod, second_actor = fresh_worker["metadata"]["name"], fresh_worker["metadata"]["uid"]
    assert second_actor != actor and second_actor == fleet()["admitted"]
    assert pod_exec(second_pod, "/bin/printenv", "HYDRA_WORKER_INSTANCE").strip() == second_actor
    pod_exec(second_pod, "/bin/test", "!", "-e", second_out)
    confirm_route(second_actor, 1)
    run(*visit)
    second_fifo = wait_sandbox(second_pod)
    assert managed_grant(second_id) == second_grant | {"actor": second_actor, "launch": "claimed"}
    assert managed_grant() == terminal
    second_metadata = release_sandbox(second_pod, second_fifo, second_out)
    second_terminal, second_receipt = settle(second_id, second_grant, second_actor, second_drv,
                                             second_out, second_metadata)
    assert second_receipt != receipt
    kube1.succeed(f"printf '%s\\n' '\"release\"' > {quote(state + '/release.nix')}", timeout=timeout)
    retry(lambda _: reconcile_request(trusted, second_intent) and
          sql("ledger", "SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held") == "0", timeout=timeout)
    retry(lambda _: http(second_path)["run"]["status"] == "succeeded", timeout=timeout)
    check_build(http(second_path)["run"], second_receipt)
    retry(cold, timeout=timeout)
    replay_trigger()
    again = http("/trigger", second_intent, 202)
    assert again["replayed"] and again["runId"] == second_id
    check_build(read_run(), receipt)
    assert managed_grant() == terminal and managed_grant(second_id) == second_terminal
    assert sql("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "2"
    for database in ("managed", "ledger"):
        assert sql(database, "SELECT count(*) FROM hydra_resource_reserved.recoverable_grants") == "2"
    assert not fleet()["charged"]
    assert run("systemctl", "show", unit, "-p", "InvocationID", "--value").strip() == old_gateway
    hooks["after_replay"]()
