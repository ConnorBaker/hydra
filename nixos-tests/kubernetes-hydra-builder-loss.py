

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


def check_pending_build():
    run = live["browser"].latest()
    assert run["id"] == receipt["invocation"] and run["status"] == "pending", run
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
    postgres_eventually(lambda: live["browser"].latest()["evaluation"]["status"] == "succeeded",
                        "sealed evaluation while builder is unavailable")
    closed = check_evaluator_journal(kube4, seeded["profiles"], live["name"], terminal=True)
    assert all(closed[key] == attempt[key] for key in ("invocation", "number", "operation", "binding"))
    check_pending_build()
    replay(live)
    check_unsettled()
    check_pending_build()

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
    check_pending_build()
    check_unsettled()
    assert admission_evidence() == admitted
    assert check_evaluator_journal(kube4, seeded["profiles"], live["name"], terminal=True) == closed
