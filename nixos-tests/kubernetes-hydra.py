start_kubernetes()
timeout = timedelta(seconds=180)
servers = {"kube1": kube1, "kube2": kube2, "kube3": kube3}
builder_nodes = ("kube1", "kube3")
split_evaluation = settings["loss"] == "builder"
with subtest("Install the synchronous database, ingress and gated remote evaluator offline"):
    postgres_install(kube1, settings["operatorManifest"], settings["resources"])
    seeded = prepare_evaluator(kube4, timeout)
    install_envoy_gateway(kube1)
    kube1.succeed("k3s kubectl apply --server-side -f " + settings["gatewayManifest"])
    if split_evaluation:
        peer = prepare_evaluator(kube2, timeout)
        assert peer["profiles"] == seeded["profiles"]
    install_backend(kube1, timeout, peer="kube2" if split_evaluation else None)
    if split_evaluation:
        kube1.succeed("k3s kubectl -n hydra-peer rollout status deploy/hydra-evaluator --timeout=120s")
        peer_ip = cluster_ip(kube1, "hydra-evaluator", "hydra-peer")
        assert peer_ip and peer_ip != cluster_ip(kube1, "hydra-evaluator")
    kube1.succeed("k3s kubectl -n hydra rollout status deploy/hydra-evaluator --timeout=120s")
    before = postgres_protect(kube1)
    hosts = [host for host in servers if host != before[1]]
    active_node = next(node for node in builder_nodes if node != before[1])
    if settings["loss"] == "builder":
        # The replacement and the observer must both survive the builder cut.
        hosts = [active_node, "kube2"]
        observer = kube2
    else:
        observer = servers[hosts[0]]
    web = WebDeployment(observer, timeout)


def install_builder_credentials(guest, database, database_ip):
    service_file = "/run/kube-pg-service.conf"
    entry = (f"[{database}]\nhost={database_ip}\ndbname={database}\nuser=hydra\n"
             "password=fixture-hydra-postgres\ntarget_session_attrs=read-write\n@pgTimeouts@\n")
    guest.succeed("umask 077 && " + join(["printf", "%s", entry]) + " > " + service_file)
    return service_file


with subtest("Route the selected outputs to independent managed Nix workers"):
    database_ip = cluster_ip(observer, "hydra-db-rw")
    evaluator_hosts: dict = {}
    lanes: list[dict] = []
    for index, (suffix, node) in enumerate(zip(("a", "b"), builder_nodes)):
        profile = seeded["profiles"][index]
        label = profile["key"]
        worker = "builder-" + suffix
        host = label + ".hydra.test"
        database = "hydra_" + suffix
        lane = {
            "name": label, "output": ["ci", label], "realization": profile, "evaluator": settings["profiles"][index],
            "worker": worker, "workerIP": cluster_ip(observer, worker), "workerPort": settings["port"],
            "node": node, "pool": worker,
            "database": database, "hostname": host, "authority": f"{host}:{settings['gatewayPort']}",
        }
        # Both evaluators survive the builder cut. Keep the interrupted lane on kube4.
        evaluator_node, inputs = "kube4", seeded
        if split_evaluation and node != active_node:
            evaluator_node, inputs = "kube2", peer
            lane["evaluatorRoute"] = {"authority": "peer-evaluator", "host": peer_ip, "port": 50060}
        evaluator_hosts[label] = kube4 if evaluator_node == "kube4" else kube2
        cache = f"http://{settings['nodeAddresses'][evaluator_node]}:{settings['cachePort']}"
        lanes.append(lane)
        guest = servers[node]
        service_file = install_builder_credentials(guest, database, database_ip)
        ledger = {
            "backend": "postgres", "pool": worker, "slots": 1,
            "postgres": {"service": database, "serviceFile": service_file},
        }
        prepare_builder(guest, settings, profile, ledger, cache, inputs["publicKey"], timeout, gate=True)
    assert lanes[0]["workerIP"] != lanes[1]["workerIP"]
    web.install(lanes, cluster_ip(observer, "hydra-evaluator"), "hydra", hosts=hosts)
    web.kubectl("wait", "--for=condition=Programmed", "gateway/hydra", "--timeout=120s")
    selector = "gateway.envoyproxy.io/owning-gateway-name=hydra"
    proxies = "k3s kubectl -n envoy-gateway-system"
    observer.succeed(f"{proxies} wait --for=condition=Ready pod -l {selector} --timeout=120s", timeout=timeout)
    placement = "custom-columns=NODE:.spec.nodeName"
    nodes = observer.succeed(f"{proxies} get pods -l {selector} -o {placement} --no-headers").splitlines()
    assert len(nodes) == len(set(nodes)) == 2 and "<none>" not in nodes, nodes
    services = json.loads(observer.succeed(f"{proxies} get services -o json"))["items"]
    ingress_services = [
        service["spec"] for service in services
        if any(port.get("nodePort") == settings["gatewayPort"] for port in service["spec"]["ports"])
    ]
    assert len(ingress_services) == 1, ingress_services
    assert ingress_services[0]["externalTrafficPolicy"] == "Cluster", ingress_services
    if settings["loss"] == "evaluator":
        # Exercise cross-node forwarding even when the proxies move. Both the
        # client and ingress must survive the loss of kube4.
        entry = next(name for name in servers if name not in nodes)
        client = next(machine for name, machine in servers.items() if name != entry)
    else:
        entry, client = "kube4", kube4
    ingress = settings["nodeAddresses"][entry]
    for index, lane in enumerate(lanes):
        start = 1000 * index + 1
        web.check_origin(lane, index)
        web.provision_invocation_range(lane, start, start + 999)
        lane["browser"] = Browser(client, ingress, settings["gatewayPort"], lane, timeout)
        lane["browser"].wait_ready()


def check_registration(lane, receipt, grant, attempt):
    producer = json.loads(bytes.fromhex(receipt["binding"]))["producer"]
    assert producer["profile"] == lane["evaluator"]["key"]
    assert producer["authority"] == lane.get("evaluatorRoute", {}).get("authority", AUTHORITY)
    assert bytes(producer["operation"]).hex() == attempt["operation"]
    assert bytes(producer["journalSource"]).decode() == attempt["source"]
    intent = web.registration(lane)
    assert intent["request"] == grant["request"] and grant["generation"] == 0
    assert intent["invocation"] == receipt["invocation"] and str(intent["attempt"]) == attempt["number"]
    assert json.loads(bytes.fromhex(intent["name"])) == lane["output"]
    assert bytes.fromhex(intent["selection"]) == b"out"
    statement = ("SELECT CAST(report AS TEXT) FROM hydra_eval_reports "
                 f"WHERE invocation='{intent['invocation']}' AND number='{intent['attempt']}' "
                 f"AND ordinal='{int(intent['ordinal'])}'")
    report = json.loads(evaluator_hosts[lane["name"]].succeed(join([
        settings["sqlite"], "-readonly", "-cmd", ".timeout 5000", settings["evaluatorJournal"], statement,
    ])))
    assert report["attrPath"] == lane["output"]
    assert json.loads(bytes.fromhex(intent["evidence"])) == {
        "derivationPath": report["drvPath"], "outputs": [["out", report["outputs"]["out"]]],
    }
    return intent


def check_early(lane):
    browser = lane["browser"]
    receipt = web.receipt(lane)
    assert receipt["trigger"] == lane["token"], receipt
    run = browser.latest()
    assert run["id"] == receipt["invocation"] and run["status"] == run["evaluation"]["status"] == "pending", run
    attempt = check_evaluator_journal(evaluator_hosts[lane["name"]], seeded["profiles"], lane["name"])
    assert attempt["invocation"] == str(receipt["invocation"]) and attempt["operation"], attempt
    grant, execution = web.grant(lane), web.execution(lane)
    assert execution["state"] == "claimed" and execution["held"] and execution["quiescence"] is None, execution
    occurrence = "-".join(str(grant[field]) for field in ("request", "generation", "assignment"))
    assert execution["occurrence"] == occurrence, execution
    guest = servers[lane["node"]]
    scope = wait_builder_gate(guest, settings, occurrence, timeout)
    assert bytes.fromhex(execution["boundary"]).decode() == scope, execution
    return receipt, grant, execution, attempt, check_registration(lane, receipt, grant, attempt)


def active_producers(lane):
    # A writer probe could wake the FIFO reader. Observe its command instead.
    profile = json.loads(lane["early"][3]["source"])
    return evaluator_hosts[lane["name"]].succeed(
        f'executable={quote(profile["executable"])}; gate={quote(profile["evaluationArgs"][-1])}; '
        'for exe in /proc/[0-9]*/exe; do '
        'test "$(readlink "$exe")" = "$executable" || continue; '
        'grep -Fxzq -- "$gate" "${exe%/exe}/cmdline" && echo "$exe"; done; true'
    ).splitlines()


with subtest("Submit both public forms and hold each physical attempt after the Nix process exits"):
    for lane in lanes:
        browser = lane["browser"]
        token = browser.form()
        browser.reject_foreign_origin(token)
        assert web.query(lane, "SELECT count(*) FROM hydra_jobset_run_registry.runs") == "0"
        browser.submit(token)
        lane["token"] = token
        guest = servers[lane["node"]]
        output = lane["realization"]["outputPath"]
        guest.wait_until_succeeds(f"test -s {settings['state']}/descendant && test -f {quote(output)}", timeout=timeout)
        lane["early"] = check_early(lane)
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


def replay(lane):
    browser = lane["browser"]
    receipt, grant, _, _, intent = lane["early"]
    assert (web.receipt(lane), web.grant(lane), web.registration(lane)) == (receipt, grant, intent)
    browser.wait_ready()
    browser.submit(lane["token"], replay=True)
    assert (web.receipt(lane), web.grant(lane), web.registration(lane)) == (receipt, grant, intent)


def join_build(lane):
    guest = servers[lane["node"]]
    receipt, grant, execution, attempt, intent = lane["early"]
    release_builder(guest, settings, timeout)
    browser = lane["browser"]
    browser.wait_for_result(receipt["invocation"], evaluation="pending")
    expected = execution | {"held": False, "state": "retired-claimed", "quiescence": "whole-action-joined"}
    postgres_eventually(lambda: web.execution(lane) == expected, "original whole-action settlement")
    admission, transcript = builder_join(guest, settings, execution["occurrence"])
    assert admission == {key: str(value) for key, value in grant.items()} | {"decision": "admitted-bound-join"}
    work = json.loads(transcript)["work"]
    profile = lane["realization"]
    assert (work["derivationPath"], work["output"], work["expectedPath"]) == (
        profile["derivationPath"], "out", profile["outputPath"],
    )
    assert guest.succeed(join(["cat", profile["outputPath"]])) == lane["name"] + " Kubernetes Hydra artifact\n"
    for evaluator in evaluator_hosts.values():
        assert _worker_invalid(evaluator, settings, profile["outputPath"]) == {profile["outputPath"]}
    assert check_evaluator_journal(evaluator_hosts[lane["name"]], seeded["profiles"], lane["name"]) == attempt
    return expected


def settle(lane):
    expected = join_build(lane)
    receipt, grant, _, attempt, intent = lane["early"]
    browser = lane["browser"]
    release_evaluator(evaluator_hosts[lane["name"]], timeout, lane["name"])
    run = browser.wait_for_result(receipt["invocation"], evaluation="succeeded")
    assert run["status"] == "succeeded"
    closed = check_evaluator_journal(evaluator_hosts[lane["name"]], seeded["profiles"], lane["name"], terminal=True)
    assert all(closed[key] == attempt[key] for key in ("invocation", "number", "operation", "binding"))
    assert web.receipt(lane) == receipt and web.grant(lane) == grant and web.execution(lane) == expected
    assert web.registration(lane) == intent
    return expected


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
