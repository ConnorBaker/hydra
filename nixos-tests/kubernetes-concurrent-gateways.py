"""Lose the answering frontend while a second gateway serves the same jobset."""

start_kubernetes(parallel=True)
timeout = timedelta(seconds=180)
with subtest("Open two gateways on one database, evaluator and managed worker"):
    postgres_install(kube1, settings["operatorManifest"], settings["resources"])
    seeded = prepare_evaluator(kube4, timeout)
    install_envoy_gateway(kube1)
    kube1.succeed("k3s kubectl apply --server-side -f " + settings["manifest"])
    kube1.succeed("k3s kubectl -n hydra rollout status deploy/hydra-evaluator --timeout=120s")
    writer = postgres_protect(kube1)
    profile = seeded["profiles"][0]
    lane = {
        "name": "first", "output": ["ci", "first"], "realization": profile, "evaluator": settings["profiles"][0],
        "worker": "builder-a", "workerIP": cluster_ip(kube1, "builder-a"), "workerPort": settings["port"],
        "pool": "builder-a", "database": "hydra_a", "hostname": "first.hydra.test",
        "authority": f"first.hydra.test:{settings['gatewayPort']}",
    }
    service_file = "/run/kube-pg-service.conf"
    entry = (f"[hydra_a]\nhost={cluster_ip(kube1, 'hydra-db-rw')}\ndbname=hydra_a\nuser=hydra\n"
             "password=fixture-hydra-postgres\ntarget_session_attrs=read-write\nconnect_timeout=5\n")
    kube1.succeed("umask 077 && " + join(["printf", "%s", entry]) + " > " + service_file)
    ledger = {
        "backend": "postgres", "pool": lane["pool"], "slots": 1,
        "postgres": {"service": lane["database"], "serviceFile": service_file},
    }
    cache = f"http://{settings['address']}:{settings['cachePort']}"
    prepare_builder(kube1, settings, profile, ledger, cache, seeded["publicKey"], timeout, gate=True)
    web = WebDeployment(kube1, timeout)
    web.install([lane], cluster_ip(kube1, "hydra-evaluator"), "hydra", concurrent=True)
    web.kubectl("wait", "--for=condition=Programmed", "gateway/hydra", "--timeout=120s")
    ingress = settings["nodeAddresses"]["kube1"]
    browser = Browser(kube4, ingress, settings["gatewayPort"], lane, timeout)
    browser.wait_ready()


def routes():
    return [
        web.kubectl("get", resource, "-o", "jsonpath={.metadata.uid}/{.spec}")
        for resource in ("gateway/hydra", "httproute/hydra-web-first", "service/hydra-web-first")
    ]


def ready_uids():
    slices = postgres_objects(kube1, "endpointslices", "-l", "kubernetes.io/service-name=hydra-web-first")
    return {endpoint["targetRef"]["uid"] for item in slices["items"] for endpoint in (item.get("endpoints") or [])
            if endpoint["conditions"].get("ready")}


def trace(replica):
    # Keep HTML responses off the test driver's serial channel.
    pod = pods[replica]["metadata"]["name"]
    command = join(["k3s", "kubectl", "-n", NAMESPACE, "logs", pod, "-c", "proxy-first"])
    return kube1.succeed(command + r" | sed -nE '/X-Hydra-Probe:|triggerId=|HTTP\/1.[01] (200|303)|Location:/Ip'")


def sql(statement):
    # Query the original writer independently of both frontends.
    value = postgres_sql(kube1, writer[0], statement, "hydra_a", direct=True)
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
    assert {pod["spec"]["nodeName"] for pod in pods.values()} == {"kube2", "kube3"}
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
              f"printf {quote(request)} >&3; exec /run/current-system/sw/bin/sleep 300")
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
    assert body not in trace(survivor) and " 303 " not in trace(survivor)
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
    boundary = wait_builder_gate(kube1, settings, occurrence, timeout)
    assert bytes.fromhex(execution["boundary"]).decode() == boundary
    (launch,) = kube1.succeed(f"cat {settings['state']}/build-invocations").splitlines()
    return grant, execution, slot, launch


with subtest("Remove only the answering gateway with the original execution charged"):
    kube1.wait_until_succeeds(f"test -s {settings['state']}/descendant", timeout=timeout)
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
    web.kubectl("scale", f"deployment/hydra-web-{answering}", "--replicas=0")
    web.kubectl("wait", "--for=delete", "pod/" + pods[answering]["metadata"]["name"], "--timeout=120s")
    postgres_eventually(lambda: ready_uids() == {uids[survivor]}, "original surviving gateway only")
    assert routes() == original_routes
    assert postgres_writer(kube1) == writer
    assert by_token(token) == receipt and claim() == held and web.registration(lane) == intent
    assert check_evaluator_journal(kube4, seeded["profiles"]) == attempt


def replay_original():
    # The redirect alone is indistinguishable from acceptance of a new run.
    # Follow it with the same cookie jar and check the replayed run ID.
    page = kube4.succeed(join(browser.curl + [
        "--cookie", "", "--location", "--max-redirs", "1", "--header", "Accept: text/html",
        "--retry", "3", "--retry-max-time", "30",
        "--header", f"Origin: {browser.origin}", "--referer", browser.url,
        "--data-urlencode", body, browser.action,
    ]))
    assert f"This request was already registered as run {receipt['invocation']}." in page, page
    assert by_token(token) == receipt and claim() == held


with subtest("Recover the same receipt and admit a new trigger through the original ingress"):
    browser.wait_ready()
    replay_original()
    assert web.receipt(lane) == receipt and web.registration(lane) == intent
    assert check_evaluator_journal(kube4, seeded["profiles"]) == attempt
    release_evaluator(kube4, timeout)
    postgres_eventually(lambda: browser.latest()["evaluation"]["status"] == "succeeded", "first evaluation seal")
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
    assert postgres_writer(kube1) == writer
    print(f"gateway {uids[survivor]} retained trigger {token} and admitted {fresh} under one held execution")
