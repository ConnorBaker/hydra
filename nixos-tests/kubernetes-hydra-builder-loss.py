

receipt, grant, execution, attempt, intent = live["early"]
state = settings["state"]
occurrence = execution["occurrence"]
dispatch = {key: str(value) for key, value in grant.items()}
dispatch["profile"] = dispatch.pop("descriptor")
request_body = {"dispatch": dispatch, "operation": "OBSERVE"}
observe = join([
    settings["grpcurl"], "-plaintext", "-connect-timeout", "3", "-max-time", "8",
    "-import-path", settings["workerProto"], "-proto", "control.proto", "-d", json.dumps(request_body),
    f"{live['workerIP']}:{settings['port']}", "hydra.worker.v1.RealizationWorker/Control",
])


def check_worker():
    # OBSERVE cannot bind or launch work. Wait for the gateway to bind the
    # exact consumed claim. ACTIVE means potentially live, not proof of a PID.
    def observed():
        reply = json.loads(observer.succeed(observe))
        if reply == request_body | {"result": "UNKNOWN"}:
            return False
        assert reply == request_body | {"result": "FOUND", "phase": "ACTIVE"}, reply
        return True

    postgres_eventually(observed, "the worker to observe the existing unjoined dispatch", seconds=30)


def check_unsettled():
    assert postgres_writer(observer) == before
    check_retained_records()
    assert held_slot(live) == identity[2]
    request = web.query(live, """
        SELECT request_id, generation, state, winning_operation
        FROM hydra_reserved_launch_completion.recoverable_requests
    """)
    assert request == f"{grant['request']}|{grant['generation']}|pending|{grant['operation']}", request


def admission_evidence():
    scope = host.succeed(f"cat {state}/execution/boundary.json").strip()
    assert scope == bytes.fromhex(execution["boundary"]).decode()
    decision = host.succeed(f"cat {state}/execution/{occurrence}.decision")
    assert json.loads(decision) == {key: str(value) for key, value in grant.items()} | {"decision": "admitted-bound-join"}
    assert host.succeed(f"cat {state}/build-invocations").splitlines() == [identity[1]]
    host.succeed(f"test ! -e {state}/descendant-joined && test ! -e {state}/execution/{occurrence}.quiescence")
    return decision, host.succeed(f"cat {state}/worker.json")


def check_pending_build(invocation):
    run = live["browser"].latest()
    assert run["id"] == invocation and run["status"] == "pending", run
    assert run["evaluation"]["status"] == "succeeded", run
    (build,) = run["builds"]
    assert build["status"] in ("pending", "running") and build.get("outputPath") is None, run
    assert build["selection"] == {"name": live["output"], "output": "out"}, build
    assert build["derivationPath"] == live["realization"]["derivationPath"], build


with subtest("Power off the non-writer builder with a real output but no whole-action join"):
    assert active_node == live["node"] and web.pod(web.active)["spec"]["nodeName"] == "kube2"
    assert check_early(live) == live["early"]
    check_unsettled()
    check_worker()
    output = live["realization"]["outputPath"]
    host.succeed(join([settings["nixStore"], "--store", "local", "--verify-path", output]))
    admitted = admission_evidence()
    # Preserve the fixture launch log on disk. The detached build still owns
    # its live descendant, with no executor reply or quiescence evidence.
    host.succeed("sync")
    assert held_identity(live) == identity
    wait_builder_gate(host, settings, occurrence, timeout)
    assert postgres_quorum_ready(observer) == before
    host.crash()
    node = f"node/{active_node}"
    web.kubectl("wait", "--for=condition=Ready=Unknown", node, "--timeout=120s")
    observer.fail(observe)
    # The builder also hosted a standby. Wait out a missing writer endpoint,
    # but fail on the first ready writer if its identity changed.
    writer = postgres_eventually(lambda: postgres_writer(observer), "a ready writer after builder loss")
    assert writer == before, (before, writer)
    check_unsettled()

with subtest("Finish evaluation on the survivor without accepting the lost build"):
    finished["browser"].wait_for_result(finished["early"][0]["invocation"], evaluation="succeeded")
    assert check_evaluator_journal(kube4, seeded["profiles"], live["name"]) == attempt
    release_evaluator(kube4, timeout, live["name"])
    live["browser"].wait_for_evaluation(receipt["invocation"])
    closed = check_evaluator_journal(kube4, seeded["profiles"], live["name"], terminal=True)
    assert all(closed[key] == attempt[key] for key in ("invocation", "number", "operation", "binding"))
    check_pending_build(receipt["invocation"])
    replay(live)
    check_unsettled()
    check_pending_build(receipt["invocation"])

with subtest("Restart the same worker authority and retain its unresolved charge"):
    host.start()
    host.wait_for_unit("k3s.service", timeout=timeout)
    boot = host.succeed("cat /proc/sys/kernel/random/boot_id").strip()
    assert boot and boot != identity[0].splitlines()[0]
    assert admission_evidence() == admitted
    web.kubectl("wait", "--for=jsonpath={.status.nodeInfo.bootID}=" + boot, node, "--timeout=150s")
    web.kubectl("wait", "--for=condition=Ready", node, "--timeout=120s")
    check_unsettled()
    observer.fail(observe)
    install_builder_credentials(host, live["database"], database_ip)
    host.succeed(f"systemctl start {unit}")
    host.wait_for_open_port(settings["port"], timeout=timeout)
    assert admission_evidence() == admitted
    check_unsettled()
    # Reconstruct the view from durable records in a fresh frontend.
    web.replace()
    replay(live)
    finished["browser"].wait_for_result(finished["early"][0]["invocation"], evaluation="succeeded")
    postgres_eventually(lambda: postgres_quorum_ready(observer) == before, "original synchronous writer and both replicas")
    host.succeed(f"systemctl is-active --quiet {unit}")
    check_worker()
    check_pending_build(receipt["invocation"])
    check_unsettled()
    assert admission_evidence() == admitted
    assert check_evaluator_journal(kube4, seeded["profiles"], live["name"], terminal=True) == closed


def queued_work():
    # Count each relation independently. A join could hide a second grant
    # without a launch or an unbound trigger left behind by a retry.
    runs, bindings, requests, *counts = json.loads(web.query(live, """
        SELECT json_build_array(
          (SELECT json_agg(r ORDER BY invocation) FROM hydra_jobset_run_registry.runs r),
          (SELECT json_agg(b ORDER BY invocation) FROM hydra_realization_registration.bindings b),
          (SELECT json_agg(r ORDER BY request_id) FROM hydra_reserved_launch_completion.recoverable_requests r),
          (SELECT count(*) FROM hydra_reserved_launch_completion.recoverable_grants),
          (SELECT count(*) FROM hydra_reserved_launch_completion.slot_grants),
          (SELECT count(*) FROM hydra_reserved_launch_completion.launches))
    """))
    assert counts == [1, 1, 1], counts
    return runs, bindings, requests


with subtest("Accept and evaluate fresh work through the same ingress without reusing the uncertain slot"):
    (first_run,), (first_binding,), (first_request,) = queued_work()
    browser = live["browser"]
    fresh = browser.form()
    assert fresh != live["token"]
    browser.submit(fresh)
    # Registration and the pending worker request commit separately.
    postgres_eventually(lambda: len(queued_work()[2]) == 2, "second request waiting for the occupied slot")
    waiting = queued_work()
    (old_run, new_run), (old_binding, new_binding), requests = waiting
    assert (old_run, old_binding) == (first_run, first_binding)
    assert bytes.fromhex(new_run["trigger_id"][2:]).decode() == fresh
    invocation = new_run["invocation"]
    assert receipt["invocation"] < invocation == new_binding["invocation"]
    assert new_binding["request_id"] != first_binding["request_id"]
    assert all(new_binding[key] == first_binding[key] for key in ("name", "selection", "evidence"))
    pending = {"request_id": new_binding["request_id"], "generation": 0, "state": "pending", "winning_operation": None}
    assert len(requests) == 2 and first_request in requests and pending in requests, requests
    check_fresh_report(new_run, new_binding, terminal=False)
    release_evaluator(kube4, timeout, live["name"])
    browser.wait_for_evaluation(invocation)
    check_fresh_report(new_run, new_binding, terminal=True)
    check_pending_build(invocation)
    for token, expected in [(live["token"], receipt["invocation"]), (fresh, invocation)]:
        replay_admission(browser, token, expected)
        check_pending_build(invocation)
        assert queued_work() == waiting
    assert web.grant(live) == grant and web.execution(live) == execution
    assert held_slot(live) == identity[2]
    assert admission_evidence() == admitted
    check_worker()
