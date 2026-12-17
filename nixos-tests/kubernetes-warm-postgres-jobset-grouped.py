
# Both listeners are live. The operator serializes gate ownership for
# this mixed fleet. Two independent grouped observers share the scheduler config.
host_route = {"host": "127.0.0.1", "port": tools["port"], "claimant": "20"}
routes = [worker_route, host_route]
host_unit = tools["unit"]
directory = tools["directory"]
execution = directory + "/execution"
group_config = installed | {"routes": routes, "admissionBatch": 2, "realizationBatch": 2,
                            "remotePlanner": planner_route}
schedule_file = write("group.json", group_config)
visit = [tools["scheduler"], "schedule-managed-warm-group", schedule_file, "--once"]
observe_group = [tools["scheduler"], "advertise-managed-warm-group", schedule_file]
first_observer = "warm-observer-a.service"
peer_observer = "warm-observer-b.service"


def observer_process(unit):
    fields = run("systemctl", "show", unit, "-p", "InvocationID", "-p", "MainPID",
                 "-p", "ActiveState", "-p", "NRestarts")
    data = dict(line.split("=", 1) for line in fields.splitlines())
    pid = int(data["MainPID"])
    assert data["ActiveState"] == "active" and pid > 0 and data["InvocationID"] and data["NRestarts"] == "0"
    start = run("cat", f"/proc/{pid}/stat").rsplit(")", 1)[1].split()[19]
    return data["InvocationID"], pid, start


def start_observer(unit):
    run("systemd-run", "--unit=" + unit, "--service-type=exec", *observe_group)
    return observer_process(unit)


def stop_observer(unit, process):
    run("systemctl", "stop", unit)
    kube1.fail(shlex.join(["systemctl", "is-active", unit]))
    run("test", "!", "-e", f"/proc/{process[1]}")


def published(route):
    return sql("managed", f"""
        SELECT octet_length(journal), draining::int, revision,
               convert_from(worker,'UTF8'), convert_from(host,'UTF8'), port
          FROM hydra_executor_directory.roles
         WHERE claimant={int(route["claimant"])}
    """)


def advertisement(route, actor, revision):
    return f"0|0|{revision}|{actor}|{route['host']}|{route['port']}"


def enrolled(run_id):
    rows = sql("managed", f"""
        SELECT convert_from(e.evidence,'UTF8')
          FROM hydra_realization_registration.bindings b
          JOIN hydra_resource_reserved.proposal_enrollment e USING (request_id)
         WHERE b.invocation={int(run_id)} AND e.generation=0 ORDER BY e.operation
    """)
    pair = [json.loads(line) for line in rows.splitlines()]
    first, second = pair
    assert first["request"] == second["request"] and first["original"] == second["original"]
    for row, offer in zip(pair, setup["rule"]["placements"], strict=True):
        assert row["placement"] == offer["id"]
        assert all(row[key] == offer[key] for key in ("operation", "worker", "claimant"))
    return pair


def gates():
    return sql("managed", """
        SELECT claimant, convert_from(instance,'UTF8')
          FROM hydra_resource_reserved.warm_workers ORDER BY claimant
    """)


def host_actor():
    fields = run("systemctl", "show", host_unit, "-p", "InvocationID", "-p", "MainPID", "-p", "ActiveState")
    data = dict(line.split("=", 1) for line in fields.splitlines())
    assert data["ActiveState"] == "active" and int(data["MainPID"]) > 0 and data["InvocationID"]
    line, = run(tools["ss"], "-H", "-4", "-lntp", f"sport = :{host_route['port']}").splitlines()
    assert line.split()[3] == f"127.0.0.1:{host_route['port']}" and f"pid={data['MainPID']}," in line
    return data["InvocationID"]


def targets():
    parts = get("endpointslices", "-l", "kubernetes.io/service-name=" + worker)["items"]
    return [r["targetRef"]["uid"] for part in parts for r in part["endpoints"] if r["conditions"].get("ready")]


def pod_actor():
    obj, = pods()
    uid = obj["metadata"]["uid"]
    assert not obj["metadata"].get("deletionTimestamp") and desired() == 1
    assert obj["status"]["containerStatuses"][0]["restartCount"] == 0
    service_meta = get("service/" + worker)
    assert service_meta["metadata"]["uid"] == service_uid and service_meta["spec"]["clusterIP"] == address
    assert targets() == [uid] and pod_exec(pod, "/bin/printenv", "HYDRA_WORKER_INSTANCE").strip() == uid
    return uid


def probe(route):
    payload = route | {"history": binding["wireHistory"], "scope": binding["scope"], "timeoutMs": 10000}
    file = write("probe.json", payload)
    kube1.wait_until_succeeds(shlex.join([tools["probe"], "--check-route", file]), timeout=timeout)


def turn(route, action, actor):
    return [*tools["authorize"], tools["psql"], tools["services"], "gate", binding["history"],
            binding["wireHistory"], binding["scope"], route["claimant"], action, actor]


def activate(route, actor, revision):
    probe(route)
    current = host_actor if route == host_route else pod_actor
    assert current() == actor
    run(*turn(route, "open", actor))
    expected = advertisement(route, actor, revision)
    retry(lambda _: published(route) == expected, timeout=timeout)
    assert current() == actor


def check_winner(run_id, row, actor):
    current = managed_grant(run_id)
    assert current["run"] == run_id and current["attempt"] == current["report"] == 0
    assert current["generation"] == current["assignment"] == 0
    assert all(str(current[k]) == row[k] for k in ("request", "operation", "claimant", "descriptor")), current
    assert current["state"] == "pending" and current["held"] and current["charges"] == [1]
    assert current["launch"] == "claimed" and current["actor"] == actor and current["receipt"] is None
    return current


def check_retirement(count):
    for table in ("recoverable_grants", "slot_grants", "launches"):
        assert sql("managed", f"SELECT count(*) FROM hydra_resource_reserved.{table}") == str(count)
    assert sql("managed", """
        SELECT count(*) FROM hydra_resource_reserved.launches
         WHERE state='retired-claimed' AND convert_from(quiet_evidence,'UTF8')='whole-action-joined'
    """) == str(count)
    assert sql("managed", "SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held") == "0"


with subtest("Two enrolled alternatives with reachable workers still require live admission"):
    pair = enrolled(invocation)
    assert gates() == "19|\n20|"
    run("systemctl", "start", tools["prepareUnit"])
    worker_file = directory + "/worker.json"
    worker_fields = config | host_route | {"directory": execution, "postgres": service("managed")}
    run("install", "-m", "0600", write("host.json", worker_fields), worker_file)
    run("systemctl", "start", host_unit)
    kubectl("scale", "deployment/" + worker, "--replicas=1")
    kubectl("rollout", "status", "deployment/" + worker, "--timeout=110s")
    live, = pods()
    pod = live["metadata"]["name"]
    retry(lambda _: targets() == [live["metadata"]["uid"]], timeout=timeout)
    for route in routes:
        probe(route)
    original, pod_uid = host_actor(), pod_actor()
    assert pod_uid != original
    pod_exec(pod, "/bin/test", "!", "-e", out)
    kube1.fail(shlex.join([tools["nix"] + "/nix-store", "--store", "local", "--query", "--hash", out]))
    run("systemctl", "start", "warm-jobset-planner.service")
    kube1.wait_for_open_port(tools["plannerPort"], addr="127.0.0.1", timeout=timeout)
    crossed = write("crossed.json", group_config | {"routes": list(reversed(routes))})
    refused = kube1.fail(shlex.join([*visit[:2], crossed, "--once"]) + " 2>&1", timeout=timeout)
    assert "expected ordered live managed worker routes" in refused and cursor() == "0:", refused
    run(*visit)
    assert gates() == "19|\n20|" and managed_grant() is None and not solver_reports()
    assert sql("managed", "SELECT count(*) FROM hydra_grant_proposals.calls") == "0"
    assert sql("managed", "SELECT count(*) FROM hydra_resource_reserved.recoverable_grants") == "0"
    assert all(not published(route) for route in routes)
    initial_process = start_observer(first_observer)
    activate(host_route, original, 1)
    assert observer_process(first_observer) == initial_process
    peer_process = start_observer(peer_observer)
    assert peer_process[0] != initial_process[0]
    assert gates() == f"19|\n20|{original}" and enrolled(invocation) == pair


def host_starts():
    lines = run("journalctl", "-b", "-q", "-o", "json", "--output-fields=UNIT", "_PID=1",
                "MESSAGE_ID=39f53479d3a045ac8e11786248231fbf", *["UNIT=" + unit for unit in units])
    assert sorted(json.loads(line)["UNIT"] for line in lines.splitlines()) == sorted(units)


def root_link():
    line, = run(tools["nix"] + "/nix-store", "--store", "local", "--query", "--roots", "--", out).splitlines()
    link, target = line.split(" -> ")
    assert target == out
    return link


with subtest("HiGHS chooses the second live role and only its stock host executes"):
    run(*visit)
    grant = check_winner(invocation, pair[1], original)
    assert_one_grant("managed")
    planner_report, = solver_reports()
    assert planner_report["selected"] == 1 and planner_report["snapshot"]
    scope = run("cat", execution + "/boundary.json")
    occurrence = f"{grant['request']}-0-0"
    suffix = "-".join(map(str, json.loads(scope))) + "-" + occurrence + ".service"
    units = ["hydra-" + role + "-" + suffix for role in ("executor", "build")]
    locate = shlex.join([tools["locateFIFO"], units[1]])
    fifo = kube1.wait_until_succeeds(locate, timeout=timeout).strip()
    assert fifo.startswith("/proc/") and fifo.endswith("/root/build/release")
    assert sql("managed", """
        SELECT encode(boundary,'hex'),encode(occurrence,'hex') FROM hydra_resource_reserved.launches
    """) == scope.encode().hex() + "|" + occurrence.encode().hex()
    assert "busy worker" in kube1.fail(shlex.join(turn(host_route, "close", original)) + " 2>&1", timeout=timeout)
    assert host_actor() == original and gates() == f"19|\n20|{original}"

    # Negative control only. Keep scheduling paused while the gate names
    # a different Pod. Both observers must challenge the actual listener.
    crossed_uid = ("0" if pod_uid[0] != "0" else "1") + pod_uid[1:]
    run(*turn(worker_route, "open", crossed_uid))
    for process in (initial_process, peer_process):
        command = ["journalctl", "-b", "-q", "-o", "cat", "_SYSTEMD_INVOCATION_ID=" + process[0]]
        kube1.wait_until_succeeds(shlex.join(command) +
                                  " | grep -F 'claimant 19: unconfirmed managed worker instance'", timeout=timeout)
    assert pod_actor() == pod_uid and not published(worker_route)
    run(*turn(worker_route, "close", crossed_uid))
    assert observer_process(first_observer) == initial_process
    assert observer_process(peer_observer) == peer_process
    assert managed_grant() == grant and kube1.succeed(locate).strip() == fifo
    stop_observer(first_observer, initial_process)
    assert observer_process(peer_observer) == peer_process
    assert published(host_route) == advertisement(host_route, original, 1)
    assert gates() == f"19|\n20|{original}" and not published(worker_route)
    assert managed_grant() == grant and kube1.succeed(locate).strip() == fifo
    assert journal_state() == open_attempt and evaluation_held() == "t"
    kube1.succeed("printf 'release\\n' > " + quote(fifo), timeout=timeout)
    stem = execution + "/" + occurrence
    kube1.wait_until_succeeds("test -s " + quote(stem + ".quiescence"), timeout=timeout)
    joined = run("cat", stem + ".quiescence")
    joined_record = json.loads(joined)
    assert joined_record["version"] == 2 and joined_record["scope"] == scope
    assert joined_record["admission"] == run("cat", stem + ".decision") and joined_record["result"]
    assert run("cat", out) == tools["contents"]
    info = json.loads(run(tools["nix"] + "/nix", "--store", "local", "path-info", "--json", out))
    metadata = info[out] if isinstance(info, dict) else info[0]
    terminal, receipt = settle(invocation, grant, original, drv, out, metadata)
    check_retirement(1)
    check_build(read_run(), receipt)
    host_starts()
    pod_exec(pod, "/bin/test", "!", "-e", out)
    assert journal_state() == open_attempt and evaluation_held() == "t"


with subtest("Issue the retired second dispatch and retain its root on the host"):
    order = state + "/order"
    source_pins = state + "/source-pins"
    receiver_pins = state + "/receiver-pins"
    policy = mode | {"worker": worker_file, "workerInstance": original, "project": project, "jobset": jobset,
                     "managedWarmQueue": history(True), "registry": source_pins,
                     "destination": {"receiver": "scheduled-receiver", "directory": receiver_pins}}
    issue = [tools["issuer"], write("issuer.json", policy), intent["triggerId"], order]
    provisional = root_link()
    assert provisional.startswith(execution + "/")
    run(*issue)
    raw_order = run("cat", order)
    issued = json.loads(raw_order)
    assert issued["history"] == binding["wireHistory"] and issued["scope"] == binding["scope"]
    for field in ("operation", "claimant", "assignment"):
        assert issued[field] == str(grant[field])
    assert issued["receiver"] == "scheduled-receiver" and issued["directory"] == receiver_pins
    assert issued["receipt"]["closure"][out]["narHash"] == metadata["narHash"]
    root = source_pins + "/" + json.loads(issued["source"])["key"] + ".root-0"
    assert root_link() == root
    first_event = run("cat", order + ".issuance")


with subtest("Replace the supervisor and gateway on retained storage while Iets is still open"):
    run(*turn(host_route, "close", original))
    run("systemctl", "restart", host_unit)
    probe(host_route)
    replacement = host_actor()
    assert replacement != original
    assert published(host_route) == advertisement(host_route, original, 1)
    activate(host_route, replacement, 2)
    assert observer_process(peer_observer) == peer_process
    assert gates() == f"19|\n20|{replacement}"
    assert run("cat", execution + "/boundary.json") == scope and run("cat", stem + ".quiescence") == joined
    run("unlink", order)
    write("issuer.json", policy | {"workerInstance": replacement})
    assert "different grouped worker assignment" in kube1.fail(shlex.join(issue) + " 2>&1", timeout=timeout)
    kube1.fail("test -e " + quote(order))
    assert run("cat", order + ".issuance") == first_event and root_link() == root
    assert managed_grant() == terminal
    write("issuer.json", policy)
    run(*issue)
    assert run("cat", order) == raw_order and run("cat", order + ".issuance") == first_event
    assert root_link() == root
    gateway = "warm-jobset-gateway.service"
    show_gateway = ["systemctl", "show", gateway, "-p", "InvocationID", "--value"]
    old_gateway = run(*show_gateway).strip()
    run("systemctl", "restart", gateway)
    wait_gateway()
    successor = run(*show_gateway).strip()
    assert old_gateway and successor and old_gateway != successor
    replay_trigger()
    http("/trigger", intent | {"force": False}, 409)
    check_build(read_run(), receipt)
    assert read_run()["evaluation"]["status"] == "pending"
    assert managed_grant() == terminal and journal_state() == open_attempt and evaluation_held() == "t"
    check_retirement(1)
    host_starts()

    kube1.succeed(f"printf '%s\\n' '\"release\"' > {quote(state + '/release.nix')}", timeout=timeout)
    retry(lambda _: journal_state() == f"{invocation}|0|1|f|f", timeout=timeout)
    assert reconcile(reconcile_config) and evaluation_held() == "t"
    trusted = write("reconcile-success.json", reconcile_fields | {"trustDirectSuccess": True})
    retry(lambda _: reconcile(trusted) and evaluation_held() == "f", timeout=timeout)
    retry(lambda _: read_run()["status"] == "succeeded", timeout=timeout)


with subtest("A new open report chooses the first role while the replacement remains live but closed"):
    run(*turn(host_route, "close", replacement))
    assert not published(worker_route)
    activate(worker_route, pod_uid, 1)
    assert observer_process(peer_observer) == peer_process
    assert gates() == f"19|{pod_uid}\n20|" and host_actor() == replacement
    second_intent, second_id, second_path, second_drv, second_out = submit_fresh()
    assert managed_grant(second_id) is None and managed_grant() == terminal
    assert sql("evaluator", f"""
        SELECT number,next_ordinal,outcome IS NULL,prelaunch FROM hydra_evaluation_journal.attempts
         WHERE invocation={int(second_id)}
    """) == "0|1|t|f"
    second_pair = enrolled(second_id)
    assert second_pair[0]["request"] != pair[0]["request"]
    assert pod_exec(pod, tools["nix"] + "/nix-store", "--store", "local", "--query",
                    "--outputs", second_drv).strip() == second_out
    pod_exec(pod, "/bin/test", "!", "-e", second_out)
    kube1.fail("test -e " + quote(second_out))
    run(*visit)
    second_grant = check_winner(second_id, second_pair[0], pod_uid)
    second_fifo = wait_sandbox(pod)
    assert [row["selected"] for row in solver_reports()] == [1, 1]
    assert managed_grant() == terminal and host_actor() == replacement
    second_metadata = release_sandbox(pod, second_fifo, second_out)
    second_terminal, second_receipt = settle(second_id, second_grant, pod_uid, second_drv,
                                             second_out, second_metadata)
    check_retirement(2)
    assert second_receipt != receipt and pod_actor() == pod_uid
    finish_fresh(second_intent, second_path, second_receipt)
    replay_trigger()
    again = http("/trigger", second_intent, 202)
    assert again["replayed"] and again["runId"] == second_id
    check_build(read_run(), receipt)
    assert run(*show_gateway).strip() == successor and managed_grant() == terminal
    assert managed_grant(second_id) == second_terminal and enrolled(invocation) == pair
    assert run("cat", order) == raw_order and run("cat", order + ".issuance") == first_event
    assert root_link() == root and solver_reports()[0] == planner_report
    assert sql("ledger", "SELECT count(*) FROM hydra_resource_reserved.recoverable_grants") == "2"
    host_starts()
    pod_exec(pod, "/bin/test", "!", "-e", out)
    assert published(host_route) == advertisement(host_route, replacement, 2)
    assert published(worker_route) == advertisement(worker_route, pod_uid, 1)
    assert observer_process(peer_observer) == peer_process
    stop_observer(peer_observer, peer_process)
