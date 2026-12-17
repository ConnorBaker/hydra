

with subtest("A fresh saved trigger admits a distinct cold build through the retained Service"):
    assert cold(None) and not fleet()["charged"]
    second_intent, second_id, second_path, second_drv, second_out = submit_fresh()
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
    finish_fresh(second_intent, second_path, second_receipt)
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
