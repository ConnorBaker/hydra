"""Lose the answering frontend while a second gateway serves the same jobset."""

start_kubernetes(parallel=True)
timeout = timedelta(seconds=180)
lose_writer = settings["loss"] == "gateways-writer"
with subtest("Open two gateways on one database, evaluator and managed worker"):
    postgres_install(kube1, settings["operatorManifest"], settings["resources"])
    seeded = prepare_evaluator(kube4, timeout)
    install_envoy_gateway(kube1)
    kube1.succeed("k3s kubectl apply --server-side -f " + settings["manifest"])
    kube1.succeed("k3s kubectl -n hydra rollout status deploy/hydra-evaluator --timeout=120s")
    writer = postgres_protect(kube1)
    servers = {"kube1": kube1, "kube2": kube2, "kube3": kube3}
    hosts = [name for name in servers if name != writer[1]] if lose_writer else ["kube2", "kube3"]
    ingress_node = hosts[0] if lose_writer else "kube1"
    observer = servers[ingress_node]
    worker, builder = ("builder-b", kube3) if lose_writer and writer[1] == "kube1" else ("builder-a", kube1)
    database_ip = cluster_ip(observer, "hydra-db-rw")
    options = "\n".join(settings["pgTimeouts"]) if lose_writer else "connect_timeout=5"
    profile = seeded["profiles"][0]
    lane: dict = {
        "name": "first", "output": ["ci", "first"], "realization": profile, "evaluator": settings["profiles"][0],
        "worker": worker, "workerIP": cluster_ip(observer, worker), "workerPort": settings["port"],
        "pool": worker, "database": "hydra_a", "hostname": "first.hydra.test",
        "authority": f"first.hydra.test:{settings['gatewayPort']}",
    }
    service_file = "/run/kube-pg-service.conf"
    entry = (f"[hydra_a]\nhost={database_ip}\ndbname=hydra_a\nuser=hydra\n"
             f"password=fixture-hydra-postgres\ntarget_session_attrs=read-write\n{options}\n")
    builder.succeed("umask 077 && " + join(["printf", "%s", entry]) + " > " + service_file)
    ledger = {
        "backend": "postgres", "pool": lane["pool"], "slots": 1,
        "postgres": {"service": lane["database"], "serviceFile": service_file},
    }
    cache = f"http://{settings['address']}:{settings['cachePort']}"
    prepare_builder(builder, settings, profile, ledger, cache, seeded["publicKey"], timeout, gate=True)
    web = WebDeployment(observer, timeout)
    web.install([lane], cluster_ip(observer, "hydra-evaluator"), "hydra", hosts=hosts, concurrent=True)
    web.kubectl("wait", "--for=condition=Programmed", "gateway/hydra", "--timeout=120s")
    if lose_writer:
        selector = "gateway.envoyproxy.io/owning-gateway-name=hydra"
        proxies = "k3s kubectl -n envoy-gateway-system"
        observer.succeed(f"{proxies} wait pod -l {selector} --for=condition=Ready --timeout=120s", timeout=timeout)
        nodes = observer.succeed(f"{proxies} get pods -l {selector} --no-headers "
                                 "-o custom-columns=NODE:.spec.nodeName").splitlines()
        assert len(nodes) == len(set(nodes)) == 2 and "<none>" not in nodes, nodes
        services = json.loads(observer.succeed(f"{proxies} get services -o json"))["items"]
        (entrypoint,) = [item["spec"] for item in services
                         if any(port.get("nodePort") == settings["gatewayPort"] for port in item["spec"]["ports"])]
        assert entrypoint["externalTrafficPolicy"] == "Cluster"
    ingress = settings["nodeAddresses"][ingress_node]
    browser = Browser(kube4, ingress, settings["gatewayPort"], lane, timeout)
    browser.wait_ready()


def routes():
    return [
        web.kubectl("get", resource, "-o", "jsonpath={.metadata.uid}/{.spec}")
        for resource in ("gateway/hydra", "httproute/hydra-web-first", "service/hydra-web-first")
    ]


def ready_uids():
    slices = postgres_objects(observer, "endpointslices", "-l", "kubernetes.io/service-name=hydra-web-first")
    return {endpoint["targetRef"]["uid"] for item in slices["items"] for endpoint in (item.get("endpoints") or [])
            if endpoint["conditions"].get("ready")}


def trace(replica):
    # Keep HTML responses off the test driver's serial channel.
    pod = pods[replica]["metadata"]["name"]
    command = join(["k3s", "kubectl", "-n", NAMESPACE, "logs", pod, "-c", "proxy-first"])
    return observer.succeed(command + r" | sed -nE '/X-Hydra-Probe:|triggerId=|HTTP\/1.[01] (200|303)|Location:/Ip'")


def sql(statement):
    # Query the current writer independently of both frontends.
    value = postgres_sql(observer, writer[0], statement, "hydra_a", direct=True)
    assert value is not None, statement
    return value


def by_token(token):
    assert re.fullmatch("[a-f0-9-]{36}", token)
    return json.loads(sql(f"""
        SELECT json_build_object('invocation', invocation, 'trigger', convert_from(trigger_id, 'UTF8'),
          'submission', encode(submission, 'hex'), 'binding', encode(binding, 'hex'))
        FROM hydra_jobset_run_registry.runs WHERE trigger_id = convert_to('{token}', 'UTF8')
    """))


with subtest("Both pod identities serve requests through the unchanged public route"):
    original_routes = routes()
    pods = {replica: web.pod(replica) for replica in REPLICAS}
    assert {pod["spec"]["nodeName"] for pod in pods.values()} == set(hosts)
    uids = {replica: pod["metadata"]["uid"] for replica, pod in pods.items()}
    assert len(set(uids.values())) == 2
    postgres_eventually(lambda: ready_uids() == set(uids.values()), "both gateways in the ready endpoint set")

    def probe_both():
        kube4.succeed(browser.detail_command() + " -H 'X-Hydra-Probe: serving' > /dev/null")
        return all("x-hydra-probe: serving" in log.lower() and " 200 " in log for log in map(trace, REPLICAS))

    postgres_eventually(probe_both, "both gateways to serve the marked ingress probe")


with subtest("Leave the only POST reply unread and identify the pod returning its redirect"):
    token = browser.form()
    body = f"triggerId={token}"
    headers = [
        f"POST /jobset/{PROJECT}/first HTTP/1.1", f"Host: {lane['authority']}",
        f"Origin: {browser.origin}", f"Referer: {browser.url}",
        "Content-Type: application/x-www-form-urlencoded", f"Content-Length: {len(body)}",
        "Connection: close", "", body,
    ]
    # Keep the socket open so the gateway completes its response. This client
    # never reads it, even if the entire reply reaches the kernel buffer.
    request = r"\r\n".join(headers)
    silent = (f"exec 3<>/dev/tcp/{ingress}/{settings['gatewayPort']}; "
              f"printf {quote(request)} >&3; exec /run/current-system/sw/bin/sleep {600 if lose_writer else 300}")
    kube4.succeed(join(["systemd-run", "--unit=unread-trigger", "/run/current-system/sw/bin/bash", "-eu", "-c", silent]))
    postgres_eventually(lambda: sql("SELECT count(*) FROM hydra_jobset_run_registry.runs") == "1", "committed trigger")
    receipt = by_token(token)
    assert receipt["trigger"] == token

    # The forwarded body can remain in a partial log line until the response.
    def answered():
        for name in REPLICAS:
            log = trace(name)
            if body in log and " 303 " in log and "location: " + browser.url in log.lower():
                return name
        return None

    answering = postgres_eventually(answered, "the original request and redirect in one pod")
    (survivor,) = [name for name in REPLICAS if name != answering]
    sent = trace(answering)
    assert sent.count(body) == 1 and sent.count(" 303 ") == 1 and "location: " + browser.url in sent.lower(), sent
    untouched = trace(survivor)
    assert "x-hydra-probe: serving" in untouched.lower() and body not in untouched and " 303 " not in untouched
    if not lose_writer:
        kube4.succeed("systemctl is-active --quiet unread-trigger && systemctl stop unread-trigger")
    print(f"unread response at {uids[answering]}, remaining gateway {uids[survivor]}")


def claim():
    # Count the underlying rows separately: an inner join alone can hide
    # an extra unmatched launch, slot reservation or granted assignment.
    for table in ("launches", "slot_grants", "recoverable_grants"):
        assert sql(f"SELECT count(*) FROM hydra_reserved_launch_completion.{table}") == "1", table
    slot = sql("SELECT xmin, ctid FROM hydra_reserved_launch_completion.slot_grants WHERE held")
    assert slot
    execution = web.execution(lane)
    grant = web.grant(lane)
    occurrence = "-".join(str(grant[key]) for key in ("request", "generation", "assignment"))
    assert execution["occurrence"] == occurrence and execution["state"] == "claimed", execution
    assert execution["held"] and execution["quiescence"] is None
    boundary = wait_builder_gate(builder, settings, occurrence, timeout)
    assert bytes.fromhex(execution["boundary"]).decode() == boundary
    (launch,) = builder.succeed(f"cat {settings['state']}/build-invocations").splitlines()
    return grant, execution, slot, launch


def history_tables():
    # An inner join could conceal an orphan or a missing claim.
    recovering, *tables = json.loads(sql("""
        SELECT json_build_array(pg_is_in_recovery(),
          (SELECT json_agg(r ORDER BY invocation) FROM hydra_jobset_run_registry.runs r),
          (SELECT json_agg(b ORDER BY invocation) FROM hydra_realization_registration.bindings b),
          (SELECT json_agg(r ORDER BY request_id) FROM hydra_reserved_launch_completion.recoverable_requests r),
          (SELECT json_agg(g ORDER BY request_id) FROM hydra_reserved_launch_completion.recoverable_grants g),
          (SELECT json_agg(s ORDER BY request_id) FROM hydra_reserved_launch_completion.slot_grants s),
          (SELECT json_agg(l ORDER BY request_id) FROM hydra_reserved_launch_completion.launches l))
    """))
    assert recovering is False and all(tables)
    return tables


def original_history():
    tables = history_tables()
    assert all(len(table) == 1 for table in tables)
    rows = [table[0] for table in tables]
    run, binding, pending, granted, slot, launch = rows
    assert run["invocation"] == binding["invocation"] == receipt["invocation"]
    assert all(row["request_id"] == intent["request"] for row in rows[1:])
    assert pending["state"] == "pending" and pending["winning_operation"] == granted["operation"] == slot["operation"]
    assert granted["assignment"] == launch["assignment"] and slot["held"]
    assert launch["state"] == "claimed" and launch["quiet_evidence"] is None
    return rows


def descendant():
    state = settings["state"]
    return builder.succeed(
        f'cat /proc/sys/kernel/random/boot_id {state}/descendant && '
        f'cut -d " " -f 22 /proc/$(cat {state}/descendant)/stat'
    )


def unread_socket():
    return kube4.succeed(
        "systemctl is-active --quiet unread-trigger && "
        "pid=$(systemctl show --property=MainPID --value unread-trigger) && "
        "test -S /proc/$pid/fd/3 && readlink /proc/$pid/fd/3"
    )


def gateway_identity(pod):
    containers = {item["name"]: (item["containerID"], item["restartCount"])
                  for item in pod["status"]["containerStatuses"]}
    assert set(containers) == {"proxy-first", "web-first"}
    return pod["metadata"]["uid"], containers


def check_ingress():
    assert routes() == original_routes and ready_uids() == {uids[survivor]}
    assert gateway_identity(web.pod(survivor)) == gateway_identity(pods[survivor])
    assert web.kubectl("get", f"deployment/hydra-web-{answering}", "-o", "jsonpath={.spec.replicas}").strip() == "0"
    assert web.query(lane, "SELECT host(inet_server_addr()) WHERE NOT pg_is_in_recovery()") == promoted


def check_survivor():
    check_ingress()
    assert descendant() == original_descendant


with subtest("Remove only the answering gateway with the original execution charged"):
    builder.wait_until_succeeds(f"test -s {settings['state']}/descendant", timeout=timeout)
    assert ready_uids() == set(uids.values())
    attempt = check_evaluator_journal(kube4, seeded["profiles"])
    assert attempt["invocation"] == str(receipt["invocation"])
    web.active = survivor  # Only selects where the test runs independent psql probes.
    held = claim()
    intent = web.registration(lane)
    assert (intent["invocation"], intent["request"]) == (receipt["invocation"], held[0]["request"])
    original_intent = ("SELECT row_to_json(b) FROM hydra_realization_registration.bindings b "
                       f"WHERE request_id = {intent['request']}")
    original_bytes = sql(original_intent)
    assert original_bytes
    if lose_writer:
        original_ip = postgres_writer_ip(observer, writer)
        original_rows = original_history()
        original_descendant = descendant()
        socket_id = unread_socket()
        assert postgres_quorum_ready(observer) == writer
    web.kubectl("scale", f"deployment/hydra-web-{answering}", "--replicas=0")
    web.kubectl("wait", "--for=delete", "pod/" + pods[answering]["metadata"]["name"], "--timeout=120s")
    postgres_eventually(lambda: ready_uids() == {uids[survivor]}, "original surviving gateway only")
    assert routes() == original_routes
    assert postgres_writer(observer) == writer
    assert by_token(token) == receipt and claim() == held and web.registration(lane) == intent
    assert check_evaluator_journal(kube4, seeded["profiles"]) == attempt


if lose_writer:
    with subtest("Promote a different writer while the answering gateway is absent and the reply unread"):
        assert postgres_quorum_ready(observer) == writer
        before = writer
        servers[before[1]].crash()
        writer = postgres_recover(observer, before)
        promoted = postgres_writer_ip(observer, writer)
        assert promoted != original_ip and cluster_ip(observer, "hydra-db-rw") == database_ip
        # Read the promoted pod directly before any browser retry. The warm
        # survivor may have observed this work through its own recovery loop.
        assert original_history() == original_rows
        assert unread_socket() == socket_id
        kube4.succeed("systemctl stop unread-trigger")
        postgres_eventually(lambda: ready_uids() == {uids[survivor]}, "original survivor after promotion")
        check_survivor()
        log = trace(survivor)
        assert "x-hydra-probe: serving" in log.lower() and body not in log and " 303 " not in log
        assert by_token(token) == receipt and claim() == held and web.registration(lane) == intent
        assert check_evaluator_journal(kube4, seeded["profiles"]) == attempt


def replay_receipt(trigger, expected):
    # The redirect alone is indistinguishable from acceptance of a new run.
    # Follow it with the same cookie jar and check the replayed run ID.
    marker = ["--header", "X-Hydra-Probe: replay"] if lose_writer else []
    page = kube4.succeed(join(browser.curl + marker + [
        "--cookie", "", "--location", "--max-redirs", "1", "--header", "Accept: text/html",
        "--retry", "3", "--retry-max-time", "30",
        "--header", f"Origin: {browser.origin}", "--referer", browser.url,
        "--data-urlencode", f"triggerId={trigger}", browser.action,
    ]))
    assert f"This request was already registered as run {expected['invocation']}." in page, page
    assert by_token(trigger) == expected


def replay_original():
    replay_receipt(token, receipt)
    assert claim() == held


with subtest("Recover the same receipt and admit a new trigger through the original ingress"):
    browser.wait_ready()
    replay_original()
    if lose_writer:
        def replay_seen():
            log = trace(survivor)
            return "x-hydra-probe: replay" in log.lower() and body in log and " 303 " in log

        postgres_eventually(replay_seen, "marked original token replay on the survivor")
        assert original_history() == original_rows
        check_survivor()
    assert web.receipt(lane) == receipt and web.registration(lane) == intent
    assert check_evaluator_journal(kube4, seeded["profiles"]) == attempt
    release_evaluator(kube4, timeout)
    browser.wait_for_evaluation(receipt["invocation"])
    check_evaluator_journal(kube4, seeded["profiles"], terminal=True)
    fresh = browser.form()
    assert fresh != token
    browser.submit(fresh)
    second = by_token(fresh)
    assert second["trigger"] == fresh and second["invocation"] > receipt["invocation"]
    postgres_eventually(lambda: sql("SELECT count(*) FROM hydra_realization_registration.bindings") == "2",
                        "a second reported selection while the only slot remains charged")
    assert browser.latest()["id"] == second["invocation"]
    replay_original()
    assert browser.latest()["id"] == second["invocation"]
    assert by_token(fresh) == second
    assert sql(original_intent) == original_bytes
    assert sql("SELECT count(*) FROM hydra_jobset_run_registry.runs") == "2"
    bindings = sql("SELECT invocation, request_id FROM hydra_realization_registration.bindings ORDER BY invocation")
    original_row, fresh_row = bindings.splitlines()
    assert original_row == f"{receipt['invocation']}|{intent['request']}"
    invocation, key = fresh_row.split("|")
    assert int(invocation) == second["invocation"] and int(key) != intent["request"]
    assert routes() == original_routes and ready_uids() == {uids[survivor]}
    assert postgres_writer(observer) == writer
    if lose_writer:
        check_survivor()
        postgres_eventually(lambda: f"triggerId={fresh}" in trace(survivor), "fresh trigger on the survivor")
    print(f"gateway {uids[survivor]} retained trigger {token} and admitted {fresh} under one held execution")


def check_citations(*, sealed):
    statement = """
      SELECT invocation, number, hex(source) AS source, CAST(outcome AS TEXT) AS outcome
      FROM hydra_eval_attempts ORDER BY CAST(invocation AS INTEGER)
    """
    sqlite = [settings["sqlite"], "-readonly", "-cmd", ".timeout 5000", settings["evaluatorJournal"]]
    attempts = json.loads(kube4.succeed(join(sqlite + ["-json", statement])))
    assert len(attempts) == 2
    for run, binding, row in zip(runs, bindings_by_run, attempts):
        producer = json.loads(bytes.fromhex(run["binding"][2:]))["producer"]
        operation = bytes(producer["operation"])
        first_run = run["invocation"] == receipt["invocation"]
        assert (operation.hex() == attempt["operation"]) == first_run
        assert len(operation) == 32 and bytes(producer["journalSource"]).decode() == attempt["source"]
        assert producer["profile"] == lane["evaluator"]["key"] and producer["authority"] == AUTHORITY
        assert bytes.fromhex(row["source"]) == b"\0hydra.jobset-operation.v1" + operation + bytes(producer["journalSource"])
        assert int(row["invocation"]) == binding["invocation"] == run["invocation"]
        assert int(row["number"]) == binding["attempt"]
        closed = sealed or first_run
        assert row["outcome"] == ('"completed"' if closed else None)
        report = json.loads(kube4.succeed(join(sqlite + [
            "SELECT CAST(report AS TEXT) FROM hydra_eval_reports "
            f"WHERE invocation='{run['invocation']}' AND number='{binding['attempt']}' "
            f"AND ordinal='{int(binding['ordinal'])}'",
        ])))
        assert report["attrPath"] == lane["output"] == json.loads(bytes.fromhex(binding["name"][2:]))
        assert bytes.fromhex(binding["selection"][2:]) == b"out"
        assert (report["drvPath"], report["outputs"]["out"]) == (derivation, output)
        assert json.loads(bytes.fromhex(binding["evidence"][2:])) == {
            "derivationPath": report["drvPath"], "outputs": [["out", report["outputs"]["out"]]],
        }


def settled_rows(rows):
    request, grant, slot, launch = rows
    return [
        request | {"state": "succeeded"}, grant, slot | {"held": False},
        launch | {"state": "retired-claimed", "quiet_evidence": "\\x" + b"whole-action-joined".hex()},
    ]


def executions():
    observed_runs, observed_bindings, *tables = history_tables()
    assert (observed_runs, observed_bindings) == (runs, bindings_by_run)
    assert all(len(rows) == 2 for rows in tables)
    pairs = [{row["request_id"]: row for row in rows} for rows in tables]
    assert all(set(pair) == {intent["request"], int(key)} for pair in pairs)
    return [pair[int(key)] for pair in pairs], [pair[intent["request"]] for pair in pairs]


def check_join(rows):
    _, grant, _, launch = rows
    occurrence = bytes.fromhex(launch["occurrence"][2:]).decode()
    decision, transcript = builder_join(builder, settings, occurrence)
    expected = {field: str(grant[field]) for field in ("generation", "operation", "claimant", "assignment")}
    assert decision == expected | {
        "request": str(grant["request_id"]), "descriptor": bytes.fromhex(grant["descriptor"][2:]).decode(),
        "decision": "admitted-bound-join",
    }
    work = json.loads(transcript)["work"]
    assert (work["derivationPath"], work["output"], work["expectedPath"]) == (derivation, "out", output)
    return decision, transcript


def release_descendant():
    # The next command can start immediately after release. Count launches
    # while the gate is held, and again after both settlements.
    builder.succeed(f"printf '%s\\n' release > {state}/descendant-release", timeout=timeout)
    builder.wait_until_succeeds(f"test -s {state}/descendant-joined", timeout=timeout)


def check_artifact():
    assert not _worker_invalid(builder, settings, derivation, output)
    assert builder.succeed(join(["cat", output])) == "first Kubernetes Hydra artifact\n"


if lose_writer:
    with subtest("Observe and remove the original output before its descendant releases the slot"):
        state = settings["state"]
        derivation, output = profile["derivationPath"], profile["outputPath"]
        runs, bindings_by_run, *charged = history_tables()
        assert len(runs) == len(bindings_by_run) == 2
        assert runs[0] == original_rows[0] and bindings_by_run[0] == original_rows[1]
        assert runs[1]["invocation"] == second["invocation"] and bindings_by_run[1]["request_id"] == int(key)
        assert all([row for row in table if row["request_id"] == intent["request"]] == [original]
                   for table, original in zip(charged, original_rows[2:]))
        waiting = [row for row in charged[0] if row["request_id"] != intent["request"]]
        assert not waiting or waiting == [{
            "request_id": int(key), "generation": 0, "state": "pending", "winning_operation": None,
        }]
        assert [len(table) for table in charged[1:]] == [1, 1, 1]
        check_citations(sealed=False)
        assert claim() == held and descendant() == original_descendant
        # The Nix main process has exited. The unrooted output is present
        # now, but a later successful join only attests historical execution.
        check_artifact()
        builder.succeed(join([settings["nixStore"], "--store", "local", "--delete", output]))
        assert _worker_invalid(builder, settings, derivation, output) == {output}
        builder.succeed(f"test ! -e {quote(output)} && test ! -L {quote(output)}")
        assert claim() == held and descendant() == original_descendant
        builder.succeed(f"mv {state}/descendant {state}/first-descendant")
        release_descendant()

    with subtest("Settle the original and observe the rebuilt output while the second occurrence is charged"):
        builder.wait_until_succeeds(f"test -s {state}/descendant && test -f {quote(output)}", timeout=timeout)
        fresh_rows, original_final = executions()
        assert original_final == settled_rows(original_rows[2:])
        original_join = check_join(original_final)
        pending, granted, slot, launch = fresh_rows
        assert pending["generation"] == granted["generation"] == slot["generation"] == launch["generation"] == 0
        assert pending["state"] == "pending" and pending["winning_operation"] == granted["operation"] == slot["operation"]
        assert granted["assignment"] == launch["assignment"] and slot["held"]
        assert launch["state"] == "claimed" and launch["quiet_evidence"] is None
        occurrence = "-".join(str(granted[field]) for field in ("request_id", "generation", "assignment"))
        assert occurrence != held[1]["occurrence"] and bytes.fromhex(launch["occurrence"][2:]).decode() == occurrence
        scope = wait_builder_gate(builder, settings, occurrence, timeout)
        assert scope == bytes.fromhex(launch["boundary"][2:]).decode() == bytes.fromhex(held[1]["boundary"]).decode()
        assert descendant() != original_descendant
        commands = builder.succeed(f"cat {state}/build-invocations").splitlines()
        assert len(commands) == 2 and commands[0] == held[3]
        check_artifact()
        latest = browser.latest()
        assert latest["id"] == second["invocation"] and latest["status"] == latest["evaluation"]["status"] == "pending"
        (building,) = latest["builds"]
        assert building["status"] in ("pending", "running") and building.get("outputPath") is None, latest
        assert building["selection"] == {"name": lane["output"], "output": "out"}, latest
        assert building["derivationPath"] == derivation, latest
        check_ingress()
        assert executions() == (fresh_rows, original_final)
        builder.succeed(f"mv {state}/descendant-joined {state}/first-descendant-joined")
        release_descendant()

    with subtest("Complete the second build before evaluation seals and replay both triggers on the survivor"):
        browser.wait_for_result(second["invocation"], evaluation="pending")
        final = (settled_rows(fresh_rows), original_final)
        postgres_eventually(lambda: executions() == final, "both joined launches and released slots")
        fresh_join = check_join(fresh_rows)
        check_citations(sealed=False)
        release_evaluator(kube4, timeout)
        browser.wait_for_result(second["invocation"], evaluation="succeeded")
        for trigger, expected in [(token, receipt), (fresh, second)]:
            replay_receipt(trigger, expected)
            browser.wait_for_result(second["invocation"], evaluation="succeeded")
            assert executions() == final
            assert builder.succeed(f"cat {state}/build-invocations").splitlines() == commands
        assert check_join(original_final) == original_join and check_join(fresh_rows) == fresh_join
        check_citations(sealed=True)
        check_artifact()
        check_ingress()
        assert postgres_writer(observer) == writer
