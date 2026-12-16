"""Lose the answering frontend while a second gateway serves the same jobset."""

# Wait for each guest to reach Ready and list its required images before the next
# starts. The competing gateways run together once all four nodes are ready.
start_kubernetes()
timeout = timedelta(seconds=180)
cold_replay = settings["loss"] == "gateways-cold-replay"
lose_writer = settings["loss"] == "gateways-writer" or cold_replay


def envoy(machine, *args):
    return postgres_kubectl(machine, "-n", "envoy-gateway-system", *args)


def controller_snapshot():
    pods = json.loads(envoy(observer, "get", "pods", "-l", "control-plane=envoy-gateway", "-o=json"))["items"]
    ready = {
        pod["metadata"]["name"]: (pod["metadata"]["uid"], pod["spec"]["nodeName"])
        for pod in pods if not pod["metadata"].get("deletionTimestamp")
        and any(c["type"] == "Ready" and c["status"] == "True" for c in pod["status"].get("conditions", []))
    }
    resource = json.loads(envoy(observer, "get", "lease/5b9825d2.gateway.envoyproxy.io", "-o=json"))
    spec = resource["spec"]
    holder = spec.get("holderIdentity") or ""
    name, _, identity = holder.partition("_")
    return ready, {
        "uid": resource["metadata"]["uid"], "holder": holder, "pod": name if identity else "",
        "transitions": spec.get("leaseTransitions", 0), "renewed": spec.get("renewTime"),
    }


def renewed_since(earlier, later):
    # Compare timestamps only within a single holder's clock.
    stamp = postgres_datetime.datetime.fromisoformat
    return (all(later[field] == earlier[field] for field in ("uid", "holder", "transitions"))
            and later["renewed"] and stamp(later["renewed"]) > stamp(earlier["renewed"]))


def spread_controllers():
    # Bootstrap the elected controller on the writer before creating the
    # Gateway. Scale the same template once a sole leader has been observed.
    eligible = "hydra.test/envoy-controller"
    separate = {
        "topologyKey": "kubernetes.io/hostname",
        "labelSelector": {"matchLabels": {"control-plane": "envoy-gateway"}},
    }
    affinity = {"podAntiAffinity": {"requiredDuringSchedulingIgnoredDuringExecution": [separate]}}
    deployment = "deployment/envoy-gateway"
    patch = {"spec": {
        "replicas": 1, "strategy": {"type": "Recreate", "rollingUpdate": None},
        "template": {"spec": {"nodeSelector": {eligible: "yes"}, "affinity": affinity}},
    }}
    rollout = f"k3s kubectl -n envoy-gateway-system rollout status {deployment} --timeout=120s"
    postgres_kubectl(observer, "label", "node", writer[1], f"{eligible}=yes")
    envoy(observer, "patch", deployment, "--type=merge", "-p", json.dumps(patch))
    observer.succeed(rollout, timeout=timeout)

    def writer_elected():
        ready, lease = controller_snapshot()
        if (len(ready) == 1 and lease["pod"] in ready and ready[lease["pod"]][1] == writer[1]
                and lease["renewed"]):
            return ready, lease
        return None

    first, election = postgres_eventually(writer_elected, "Envoy leader on the writer")
    postgres_kubectl(observer, "label", "node", "kube4", f"{eligible}=yes")
    envoy(observer, "scale", deployment, "--replicas=2")
    observer.succeed(rollout, timeout=timeout)
    ready, lease = controller_snapshot()
    assert len(ready) == 2 and {node for _, node in ready.values()} == {writer[1], "kube4"}, ready
    assert first.items() <= ready.items()
    assert all(lease[field] == election[field] for field in ("uid", "holder", "transitions")), lease
    print("Envoy controller placement and first election", ready, election, flush=True)
    return ready, election


def check_controllers():
    # Ignore stale readiness on the crashed node. Require the original peer.
    ready, lease = controller_snapshot()
    name = lease["pod"]
    if (name in controllers and controllers[name][1] == "kube4" and ready.get(name) == controllers[name]
            and lease["uid"] == leases_before["uid"] and lease["transitions"] > leases_before["transitions"]
            and lease["renewed"]):
        return lease
    return None


def peer_renewal(baseline):
    def check():
        lease = check_controllers()
        return lease if lease and renewed_since(baseline, lease) else None

    return postgres_eventually(check, "renewal by the new Envoy leader")


def writer_renewal(baseline):
    def check():
        ready, lease = controller_snapshot()
        assert ready == configured, ready
        return lease if renewed_since(baseline, lease) else None

    return postgres_eventually(check, "renewal by the Envoy leader on the writer")


def wait_for_frontend_hosts(machine, hosts):
    # K3s can serve API requests before its local kubelet has restarted.
    # Require a fresh heartbeat from each pinned node as well as Ready.
    baseline = {}

    def renewed():
        code, output = machine.execute(
            "k3s kubectl --request-timeout=5s -n kube-node-lease get leases -o=json", timeout=timedelta(seconds=15),
        )
        if code:
            print("Reading kubelet leases failed", output, flush=True)
            return False
        current = {
            item["metadata"]["name"]: postgres_datetime.datetime.fromisoformat(item["spec"]["renewTime"])
            for item in json.loads(output)["items"] if item["spec"].get("renewTime")
        }
        for name in hosts:
            if name in current:
                baseline.setdefault(name, current[name])
        print("Frontend kubelet heartbeats", baseline, current, flush=True)
        return all(name in current and current[name] > baseline[name] for name in hosts)

    postgres_eventually(renewed, f"new kubelet heartbeats on {hosts}")
    machine.succeed(join(["k3s", "kubectl", "wait", "--for=condition=Ready", "--timeout=120s",
                          *(f"node/{name}" for name in hosts)]), timeout=timeout)


def provision_lane(index, node):
    name = ("first", "second")[index]
    database = ("hydra_a", "hydra_b")[index]
    worker = {"kube1": "builder-a", "kube2": "builder-c", "kube3": "builder-b"}[node]
    hostname = f"{name}.hydra.test"
    profile = seeded["profiles"][index]
    assert name == profile["key"]
    service_file = "/run/kube-pg-service.conf"
    entry = (f"[{database}]\nhost={database_ip}\ndbname={database}\nuser=hydra\n"
             f"password=fixture-hydra-postgres\ntarget_session_attrs=read-write\n{options}\n")
    guest = servers[node]
    guest.succeed("umask 077 && " + join(["printf", "%s", entry]) + " > " + service_file)
    ledger = {
        "backend": "postgres", "pool": worker, "slots": 1,
        "postgres": {"service": database, "serviceFile": service_file},
    }
    cache = f"http://{settings['address']}:{settings['cachePort']}"
    prepare_builder(guest, settings, profile, ledger, cache, seeded["publicKey"], timeout, gate=True)
    return {
        "name": name, "output": ["ci", name], "realization": profile, "evaluator": settings["profiles"][index],
        "worker": worker, "workerIP": cluster_ip(observer, worker), "workerPort": settings["port"],
        "node": node, "pool": worker, "database": database, "hostname": hostname,
        "authority": f"{hostname}:{settings['gatewayPort']}",
    }


with subtest("Open concurrent gateways with one managed worker per jobset"):
    postgres_install(kube1, settings["operatorManifest"], settings["resources"])
    seeded = prepare_evaluator(kube4, timeout)
    install_envoy_gateway(kube1)
    if lose_writer:
        writer = postgres_protect(kube1)
        observer = kube2 if writer[1] == "kube1" else kube1
        configured, initial = spread_controllers()
    kube1.succeed("k3s kubectl apply --server-side -f " + settings["gatewayManifest"])
    install_backend(kube1, timeout)
    kube1.succeed("k3s kubectl -n hydra rollout status deploy/hydra-evaluator --timeout=120s")
    if not lose_writer:
        writer = postgres_protect(kube1)
    servers = {"kube1": kube1, "kube2": kube2, "kube3": kube3}
    hosts = [name for name in servers if name != writer[1]] if lose_writer else ["kube2", "kube3"]
    ingress_node = hosts[0] if lose_writer else "kube1"
    observer = servers[ingress_node]
    builder_node = "kube3" if lose_writer and writer[1] == "kube1" else "kube1"
    database_ip = cluster_ip(observer, "hydra-db-rw")
    options = "\n".join(settings["pgTimeouts"]) if lose_writer else "connect_timeout=5"
    lane: dict = provision_lane(0, builder_node)
    builder, profile = servers[builder_node], lane["realization"]
    lanes = [lane]
    if lose_writer:
        (other_node,) = [node for node in hosts if node != builder_node]
        other: dict = provision_lane(1, other_node)
        assert other["workerIP"] != lane["workerIP"]
        lanes.append(other)
    web = WebDeployment(observer, timeout)
    try:
        if lose_writer:
            wait_for_frontend_hosts(observer, hosts)
        web.install(lanes, cluster_ip(observer, "hydra-evaluator"), "hydra", hosts=hosts, concurrent=True)
    except Exception:
        try:
            print("Frontend setup failed", observer.execute(
                "k3s kubectl --request-timeout=5s get nodes; "
                "k3s kubectl --request-timeout=5s -n hydra get pods -l app=hydra-web -o wide; "
                "k3s kubectl --request-timeout=5s -n hydra get pods -l app=hydra-web "
                "-o 'custom-columns=NAME:.metadata.name,CREATED:.metadata.creationTimestamp,"
                "INIT-END:.status.initContainerStatuses[*].state.terminated.finishedAt,"
                "CONTAINERS:.status.containerStatuses[*].name,READY:.status.containerStatuses[*].ready,"
                "STARTED:.status.containerStatuses[*].state.running.startedAt,"
                "WAITING:.status.containerStatuses[*].state.waiting.reason'",
                timeout=timedelta(seconds=20),
            ), flush=True)
        except Exception as diagnostic:
            print("Could not inspect frontend setup", diagnostic, flush=True)
        raise
    web.kubectl("wait", "--for=condition=Programmed", "gateway/hydra", "--timeout=120s")
    if lose_writer:
        # The registries are independent but the evaluator journal is shared.
        web.provision_invocation_range(lane, 1, 1000)
        web.provision_invocation_range(other, 1001, 2000)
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
    if lose_writer:
        other_browser = Browser(kube4, ingress, settings["gatewayPort"], other, timeout)
        other_browser.wait_ready()


def routes():
    resources = ["gateway/hydra"]
    for item in lanes:
        resources.extend([f"httproute/hydra-web-{item['name']}", f"service/hydra-web-{item['name']}"])
    return [web.kubectl("get", resource, "-o", "jsonpath={.metadata.uid}/{.spec}") for resource in resources]


def ready_uids(target=lane):
    slices = postgres_objects(observer, "endpointslices", "-l", f"kubernetes.io/service-name=hydra-web-{target['name']}")
    return {endpoint["targetRef"]["uid"] for item in slices["items"] for endpoint in (item.get("endpoints") or [])
            if endpoint["conditions"].get("ready")}


def all_routes_ready(expected):
    return all(ready_uids(item) == expected for item in lanes)


def trace(replica, target=lane):
    # Keep HTML responses off the test driver's serial channel.
    pod = pods[replica]["metadata"]["name"]
    command = join(["k3s", "kubectl", "-n", NAMESPACE, "logs", pod, "-c", "proxy-" + target["name"]])
    return observer.succeed(command + r" | sed -nE '/X-Hydra-Probe:|triggerId=|HTTP\/1.[01] (200|303)|Location:/Ip'")


def sql(statement, target=lane):
    # Query the current writer independently of both frontends.
    value = postgres_sql(observer, writer[0], statement, target["database"], direct=True)
    assert value is not None, statement
    return value


def by_token(token, target=lane):
    assert re.fullmatch("[a-f0-9-]{36}", token)
    return json.loads(sql(f"""
        SELECT json_build_object('invocation', invocation, 'trigger', convert_from(trigger_id, 'UTF8'),
          'submission', encode(submission, 'hex'), 'binding', encode(binding, 'hex'))
        FROM hydra_jobset_run_registry.runs WHERE trigger_id = convert_to('{token}', 'UTF8')
    """, target))


with subtest("Both pod identities serve requests through the unchanged public route"):
    original_routes = routes()
    pods = {replica: web.pod(replica) for replica in REPLICAS}
    assert {pod["spec"]["nodeName"] for pod in pods.values()} == set(hosts)
    uids = {replica: pod["metadata"]["uid"] for replica, pod in pods.items()}
    assert len(set(uids.values())) == 2
    postgres_eventually(lambda: all_routes_ready(set(uids.values())), "both gateways in the ready endpoint set")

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


def history_tables(target=lane):
    # An inner join could conceal an orphan or a missing claim.
    recovering, *tables = json.loads(sql("""
        SELECT json_build_array(pg_is_in_recovery(),
          (SELECT json_agg(r ORDER BY invocation) FROM hydra_jobset_run_registry.runs r),
          (SELECT json_agg(b ORDER BY invocation) FROM hydra_realization_registration.bindings b),
          (SELECT json_agg(r ORDER BY request_id) FROM hydra_reserved_launch_completion.recoverable_requests r),
          (SELECT json_agg(g ORDER BY request_id) FROM hydra_reserved_launch_completion.recoverable_grants g),
          (SELECT json_agg(s ORDER BY request_id) FROM hydra_reserved_launch_completion.slot_grants s),
          (SELECT json_agg(l ORDER BY request_id) FROM hydra_reserved_launch_completion.launches l))
    """, target))
    assert recovering is False and all(tables)
    return tables


def single_history(target, expected, registration):
    tables = history_tables(target)
    assert all(len(table) == 1 for table in tables)
    rows = [table[0] for table in tables]
    run, binding, pending, granted, slot, launch = rows
    assert run["invocation"] == binding["invocation"] == expected["invocation"]
    assert all(row["request_id"] == registration["request"] for row in rows[1:])
    assert pending["generation"] == granted["generation"] == slot["generation"] == launch["generation"] == 0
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
    assert set(containers) == {prefix + item["name"] for item in lanes for prefix in ("proxy-", "web-")}
    return pod["metadata"]["uid"], containers


def check_ingress():
    assert routes() == original_routes and all_routes_ready({uids[survivor]})
    assert gateway_identity(web.pod(survivor)) == gateway_identity(pods[survivor])
    assert web.kubectl("get", f"deployment/hydra-web-{answering}", "-o", "jsonpath={.spec.replicas}").strip() == "0"
    for target in lanes:
        assert web.query(target, "SELECT host(inet_server_addr()) WHERE NOT pg_is_in_recovery()") == promoted


def check_survivor():
    check_ingress()
    assert descendant() == original_descendant


with subtest("Remove only the answering gateway with the original execution charged"):
    builder.wait_until_succeeds(f"test -s {settings['state']}/descendant", timeout=timeout)
    assert all_routes_ready(set(uids.values()))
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
        original_rows = single_history(lane, receipt, intent)
        original_descendant = descendant()
        socket_id = unread_socket()
        ready = postgres_quorum_ready(observer)
        assert ready == writer, (writer, ready)
    web.kubectl("scale", f"deployment/hydra-web-{answering}", "--replicas=0")
    web.kubectl("wait", "--for=delete", "pod/" + pods[answering]["metadata"]["name"], "--timeout=120s")
    postgres_eventually(lambda: all_routes_ready({uids[survivor]}), "original surviving gateway only")
    assert routes() == original_routes
    assert postgres_writer(observer) == writer
    assert by_token(token) == receipt and claim() == held and web.registration(lane) == intent
    assert check_evaluator_journal(kube4, seeded["profiles"]) == attempt


if lose_writer:
    with subtest("Promote a different writer while the answering gateway is absent and the reply unread"):
        ready = postgres_quorum_ready(observer)
        assert ready == writer, (writer, ready)
        controllers, leases_before = controller_snapshot()
        print("Envoy controllers before writer crash", controllers, leases_before, flush=True)
        assert len(controllers) == len({node for _, node in controllers.values()}) == 2
        assert controllers == configured and renewed_since(initial, leases_before)
        leases_before = writer_renewal(leases_before)
        assert postgres_writer(observer) == writer
        print("Last observed renewal on writer", leases_before, flush=True)
        before = writer
        servers[before[1]].crash()
        writer = postgres_recover(observer, before)
        promoted = postgres_writer_ip(observer, writer)
        assert promoted != original_ip and cluster_ip(observer, "hydra-db-rw") == database_ip
        # Read the promoted pod directly before any browser retry. The warm
        # survivor may have observed this work through its own recovery loop.
        assert single_history(lane, receipt, intent) == original_rows
        assert unread_socket() == socket_id
        kube4.succeed("systemctl stop unread-trigger")
        transferred = postgres_eventually(check_controllers, "Envoy leadership transfer to the original peer")
        renewed = peer_renewal(transferred)
        print("Envoy leadership transfer and renewal", transferred, renewed, flush=True)
        postgres_eventually(lambda: all_routes_ready({uids[survivor]}), "original survivor after promotion")
        check_survivor()
        log = trace(survivor)
        assert "x-hydra-probe: serving" in log.lower() and body not in log and " 303 " not in log
        assert by_token(token) == receipt and claim() == held and web.registration(lane) == intent
        assert check_evaluator_journal(kube4, seeded["profiles"]) == attempt


def restart_frontend(expected_history):
    # Keep the deployment template and both routes fixed. Witness the loss
    # of each local state directory rather than inferring it from readiness.
    deployment = f"deployment/hydra-web-{survivor}"
    warm = pods[survivor]
    sentinel = "/run/hydra/warm-pod"
    for target in lanes:
        web.kubectl("exec", warm["metadata"]["name"], "-c", "web-" + target["name"], "--", settings["bash"],
                    "-eu", "-c", f"echo warm > {sentinel} && test -s {sentinel}")
    web.kubectl("scale", deployment, "--replicas=0")
    web.kubectl("wait", "--for=delete", "pod/" + warm["metadata"]["name"], "--timeout=120s")
    postgres_eventually(lambda: all_routes_ready(set()), "neither route has a ready application pod")
    assert routes() == original_routes
    assert history_tables() == expected_history
    assert descendant() == original_descendant
    web.kubectl("scale", deployment, "--replicas=1")
    web.wait_for_frontend(survivor)
    cold = web.pod(survivor)
    uid, containers = gateway_identity(cold)
    assert cold["status"]["podIP"] not in {pod["status"]["podIP"] for pod in pods.values()}
    assert uid not in uids.values() and cold["spec"]["nodeName"] == warm["spec"]["nodeName"]
    previous = {item[0] for pod in pods.values() for item in gateway_identity(pod)[1].values()}
    assert all(cid not in previous for cid, _ in containers.values())
    for target in lanes:
        web.kubectl("exec", cold["metadata"]["name"], "-c", "web-" + target["name"], "--", settings["bash"],
                    "-eu", "-c", f"test -d /run/hydra && test ! -e {sentinel}")
    postgres_eventually(lambda: all_routes_ready({uid}), "only the newly started gateway on both routes")
    pods[survivor] = cold
    uids[survivor] = uid
    check_survivor()
    try:
        browser.wait_ready()
    except Exception:
        print("Cold ingress failed", controller_snapshot(), flush=True)
        for target in lanes:
            print(target["name"], ready_uids(target), trace(survivor, target)[-1024:], flush=True)
        raise
    assert history_tables() == expected_history
    assert claim() == held


if cold_replay:
    with subtest("Replace the remaining gateway before the first token replay on the promoted writer"):
        restart_frontend([[row] for row in original_rows])
        assert single_history(lane, receipt, intent) == original_rows
        assert check_evaluator_journal(kube4, seeded["profiles"]) == attempt
        untouched = trace(survivor)
        assert body not in untouched and " 303 " not in untouched and "x-hydra-probe: replay" not in untouched.lower()


def replay_receipt(trigger, expected, client=browser):
    # The redirect alone is indistinguishable from acceptance of a new run.
    # Follow it with the same cookie jar and check the replayed run ID.
    marker = ["--header", "X-Hydra-Probe: replay"] if lose_writer else []
    page = kube4.succeed(join(client.curl + marker + [
        "--cookie", "", "--location", "--max-redirs", "1", "--header", "Accept: text/html",
        "--retry", "3", "--retry-max-time", "30",
        "--header", f"Origin: {client.origin}", "--referer", client.url,
        "--data-urlencode", f"triggerId={trigger}", client.action,
    ]))
    assert f"This request was already registered as run {expected['invocation']}." in page, page
    assert by_token(trigger, client.lane) == expected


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
        assert single_history(lane, receipt, intent) == original_rows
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
    assert routes() == original_routes and all_routes_ready({uids[survivor]})
    assert postgres_writer(observer) == writer
    if lose_writer:
        check_survivor()
        postgres_eventually(lambda: f"triggerId={fresh}" in trace(survivor), "fresh trigger on the survivor")
    print(f"gateway {uids[survivor]} retained trigger {token} and admitted {fresh} under one held execution")


def check_citations(*, sealed, extra=None):
    statement = """
      SELECT invocation, number, hex(source) AS source, CAST(outcome AS TEXT) AS outcome
      FROM hydra_eval_attempts ORDER BY CAST(invocation AS INTEGER)
    """
    sqlite = [settings["sqlite"], "-readonly", "-cmd", ".timeout 5000", settings["evaluatorJournal"]]
    attempts = json.loads(kube4.succeed(join(sqlite + ["-json", statement])))
    expected = [
        (lane, runs[0], bindings_by_run[0], attempt, True),
        (lane, runs[1], bindings_by_run[1], attempt, sealed),
    ]
    if extra:
        target_rows, witness, terminal = extra
        expected.append((other, target_rows[0], target_rows[1], witness, terminal))
    assert len(attempts) == len(expected)
    operations = set()
    for (target, run, binding, witness, closed), row in zip(expected, attempts):
        producer = json.loads(bytes.fromhex(run["binding"][2:]))["producer"]
        operation = bytes(producer["operation"])
        assert operation not in operations
        operations.add(operation)
        if run["invocation"] != second["invocation"]:
            assert operation.hex() == witness["operation"]
        assert len(operation) == 32 and bytes(producer["journalSource"]).decode() == witness["source"]
        assert producer["profile"] == target["evaluator"]["key"] and producer["authority"] == AUTHORITY
        assert bytes.fromhex(row["source"]) == b"\0hydra.jobset-operation.v1" + operation + bytes(producer["journalSource"])
        assert int(row["invocation"]) == binding["invocation"] == run["invocation"]
        assert int(row["number"]) == binding["attempt"]
        assert row["outcome"] == ('"completed"' if closed else None)
        report = json.loads(kube4.succeed(join(sqlite + [
            "SELECT CAST(report AS TEXT) FROM hydra_eval_reports "
            f"WHERE invocation='{run['invocation']}' AND number='{binding['attempt']}' "
            f"AND ordinal='{int(binding['ordinal'])}'",
        ])))
        assert report["attrPath"] == target["output"] == json.loads(bytes.fromhex(binding["name"][2:]))
        assert bytes.fromhex(binding["selection"][2:]) == b"out"
        selected = target["realization"]
        assert (report["drvPath"], report["outputs"]["out"]) == (selected["derivationPath"], selected["outputPath"])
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


def check_join(rows, target=lane):
    selected = target["realization"]
    _, grant, _, launch = rows
    occurrence = bytes.fromhex(launch["occurrence"][2:]).decode()
    decision, transcript = builder_join(servers[target["node"]], settings, occurrence)
    expected = {field: str(grant[field]) for field in ("generation", "operation", "claimant", "assignment")}
    assert decision == expected | {
        "request": str(grant["request_id"]), "descriptor": bytes.fromhex(grant["descriptor"][2:]).decode(),
        "decision": "admitted-bound-join",
    }
    work = json.loads(transcript)["work"]
    assert (work["derivationPath"], work["output"], work["expectedPath"]) == (
        selected["derivationPath"], "out", selected["outputPath"],
    )
    return decision, transcript


def release_descendant():
    # The next command can start immediately after release. Count launches
    # while the gate is held, and again after both settlements.
    builder.succeed(f"printf '%s\\n' release > {state}/descendant-release", timeout=timeout)
    builder.wait_until_succeeds(f"test -s {state}/descendant-joined", timeout=timeout)


def check_artifact(target=lane):
    machine, selected = servers[target["node"]], target["realization"]
    assert not _worker_invalid(machine, settings, selected["derivationPath"], selected["outputPath"])
    assert machine.succeed(join(["cat", selected["outputPath"]])) == target["name"] + " Kubernetes Hydra artifact\n"


def cold_restart():
    restart_frontend([runs, bindings_by_run, *charged])
    check_citations(sealed=False)
    for trigger, expected in [(token, receipt), (fresh, second)]:
        replay_receipt(trigger, expected)
        assert browser.latest()["id"] == second["invocation"]
        assert history_tables() == [runs, bindings_by_run, *charged]

    def cold_replays():
        log = trace(survivor)
        return "x-hydra-probe: replay" in log.lower() and body in log and f"triggerId={fresh}" in log

    postgres_eventually(cold_replays, "both original jobset tokens in the new gateway log")
    check_survivor()
    return peer_renewal(renewed)


def check_pending_successor():
    latest = browser.latest()
    assert latest["id"] == second["invocation"] and latest["status"] == latest["evaluation"]["status"] == "pending"
    (building,) = latest["builds"]
    assert building["status"] in ("pending", "running") and building.get("outputPath") is None, latest
    assert building["selection"] == {"name": lane["output"], "output": "out"}, latest
    assert building["derivationPath"] == derivation, latest


def worker_identity():
    unit = settings["unit"]
    fields = builder.succeed(f"systemctl show {unit} -p ActiveState -p MainPID -p InvocationID -p NRestarts")
    status = dict(line.split("=", 1) for line in fields.splitlines())
    assert status["ActiveState"] == "active" and status["NRestarts"] == "0", status
    pid = int(status["MainPID"])
    assert pid > 1 and status["InvocationID"], status
    return pid, status["InvocationID"]


def check_worker_down():
    # The listener and the execution unit have independent lifetimes.
    unit = settings["unit"]
    builder.succeed(f"systemctl is-failed --quiet {unit}")
    assert builder.succeed(f"systemctl show --property=ExecMainStatus --value {unit}").strip() == "9"
    builder.wait_for_closed_port(settings["port"], timeout=timeout)
    assert claim() == held and descendant() == original_descendant
    assert history_tables() == [runs, bindings_by_run, *charged]


def verify_unrelated():
    other_browser.wait_for_result(other_receipt["invocation"], evaluation="succeeded")
    assert history_tables(other) == other_final
    assert check_join(other_rows[2:], other) == other_join
    assert other_builder.succeed(f"cat {state}/build-invocations").splitlines() == [other_command]
    check_artifact(other)


if lose_writer:
    with subtest("Retain the primary jobset across a cold restart of the surviving gateway"):
        state = settings["state"]
        derivation, output = profile["derivationPath"], profile["outputPath"]
        # Registration can be visible before the worker request reaches
        # the ledger. Snapshot both requests before stopping the frontend.
        postgres_eventually(lambda: sql(
            "SELECT count(*) FROM hydra_reserved_launch_completion.recoverable_requests "
            f"WHERE request_id = {int(key)}"
        ) == "1", "second request waiting for the occupied slot")
        runs, bindings_by_run, *charged = history_tables()
        assert len(runs) == len(bindings_by_run) == 2
        assert runs[0] == original_rows[0] and bindings_by_run[0] == original_rows[1]
        assert runs[1]["invocation"] == second["invocation"] and bindings_by_run[1]["request_id"] == int(key)
        assert all([row for row in table if row["request_id"] == intent["request"]] == [original]
                   for table, original in zip(charged, original_rows[2:]))
        waiting = [row for row in charged[0] if row["request_id"] != intent["request"]]
        assert waiting == [{
            "request_id": int(key), "generation": 0, "state": "pending", "winning_operation": None,
        }]
        assert [len(table) for table in charged[1:]] == [1, 1, 1]
        check_citations(sealed=False)
        assert claim() == held and descendant() == original_descendant
        assert 1 <= receipt["invocation"] < second["invocation"] <= 1000
        check_artifact()
        after_cold = cold_restart()

    with subtest("Lose the managed worker daemon while the promoted writer retains the charged build"):
        original_worker = worker_identity()
        builder.succeed(f"kill -KILL {original_worker[0]}")
        builder.wait_until_succeeds(f"systemctl is-failed --quiet {settings['unit']}", timeout=timeout)
        check_worker_down()
        check_survivor()

    with subtest("Build a different jobset through the cold gateway while the original worker daemon is down"):
        other_builder = servers[other["node"]]
        other_output = other["realization"]["outputPath"]
        assert _worker_invalid(other_builder, settings, other_output) == {other_output}
        other_builder.succeed(f"test ! -e {quote(other_output)} && test ! -e {state}/build-invocations")
        assert sql("SELECT count(*) FROM hydra_jobset_run_registry.runs", other) == "0"
        other_browser.wait_ready()
        other_token = other_browser.form()
        assert other_token not in (token, fresh)
        other_browser.submit(other_token)
        other_receipt = by_token(other_token, other)
        assert other_receipt["trigger"] == other_token and 1001 <= other_receipt["invocation"] <= 2000
        postgres_eventually(lambda: f"triggerId={other_token}" in trace(survivor, other), "unrelated trigger at cold pod")
        try:
            other_builder.wait_until_succeeds(
                f"test -s {state}/descendant && test -f {quote(other_output)}", timeout=timeout,
            )
        except Exception:
            # A failed executor and a slow build can leave the same missing markers.
            kubectl = "k3s kubectl --request-timeout=5s -n hydra"
            for guest, command in [
                (other_builder, f"ls -l {state}/execution {state}/descendant {state}/build-invocations "
                                f"{quote(other_output)} 2>&1; journalctl -b -u 'hydra-executor-*.service' "
                                "-n 16 --no-pager -o short-monotonic | cut -c1-360; journalctl -b "
                                f"-u {quote(settings['unit'])} -n 8 --no-pager -o short-monotonic | cut -c1-360"),
                (observer, f"{kubectl} get pod/{quote(writer[0])} -o wide; {kubectl} get lease/hydra-db -o yaml; "
                           f"{kubectl} logs {quote(writer[0])} -c postgres --previous --tail=24 | cut -c1-360"),
            ]:
                try:
                    print("Second build", command, guest.execute(command, timeout=timedelta(seconds=20)), flush=True)
                except Exception as diagnostic:
                    print("Could not inspect second build", diagnostic, flush=True)
            try:
                print("Second launch records on promoted pod", postgres_sql(observer, writer[0], """
                    SELECT request_id, generation, assignment, state, quiet_evidence IS NOT NULL
                    FROM hydra_reserved_launch_completion.launches LIMIT 3
                """, other["database"], direct=True), flush=True)
            except Exception as diagnostic:
                print("Could not inspect launch records", diagnostic, flush=True)
            raise
        other_intent = web.registration(other)
        other_rows = single_history(other, other_receipt, other_intent)
        other_grant, other_launch = other_rows[3], other_rows[5]
        other_occurrence = "-".join(str(other_grant[field]) for field in ("request_id", "generation", "assignment"))
        assert bytes.fromhex(other_launch["occurrence"][2:]).decode() == other_occurrence
        boundary = wait_builder_gate(other_builder, settings, other_occurrence, timeout)
        assert boundary == bytes.fromhex(other_launch["boundary"][2:]).decode()
        assert boundary != bytes.fromhex(held[1]["boundary"]).decode()
        (other_command,) = other_builder.succeed(f"cat {state}/build-invocations").splitlines()
        check_artifact(other)
        other_attempt = check_evaluator_journal(kube4, seeded["profiles"], other["name"])
        check_citations(sealed=False, extra=(other_rows, other_attempt, False))
        check_worker_down()
        release_builder(other_builder, settings, timeout)
        other_browser.wait_for_result(other_receipt["invocation"], evaluation="pending")
        other_final = [[row] for row in other_rows[:2] + settled_rows(other_rows[2:])]
        postgres_eventually(lambda: history_tables(other) == other_final, "unrelated settlement and slot release")
        other_join = check_join(other_rows[2:], other)
        release_evaluator(kube4, timeout, other["name"])
        other_browser.wait_for_result(other_receipt["invocation"], evaluation="succeeded")
        closed = check_evaluator_journal(kube4, seeded["profiles"], other["name"], terminal=True)
        assert all(other_attempt[field] == closed[field] for field in ("invocation", "number", "binding", "operation"))
        extra_citation = (other_rows, other_attempt, True)
        check_citations(sealed=False, extra=extra_citation)
        replay_receipt(other_token, other_receipt, other_browser)
        verify_unrelated()
        check_survivor()
        check_pending_successor()
        check_worker_down()

    with subtest("Restart the managed worker against the promoted writer and retain the original execution"):
        builder.succeed(f"systemctl start {settings['unit']}")
        builder.wait_for_open_port(settings["port"], timeout=timeout)
        restarted_worker = worker_identity()
        assert all(old != new for old, new in zip(original_worker, restarted_worker, strict=True))
        assert claim() == held and descendant() == original_descendant
        assert history_tables() == [runs, bindings_by_run, *charged]
        check_pending_successor()

    with subtest("Observe and remove the original output before its descendant releases the slot"):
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
        check_pending_successor()
        check_ingress()
        assert executions() == (fresh_rows, original_final)
        builder.succeed(f"mv {state}/descendant-joined {state}/first-descendant-joined")
        release_descendant()

    with subtest("Complete the second build before evaluation seals and replay both triggers on the cold gateway"):
        browser.wait_for_result(second["invocation"], evaluation="pending")
        final = (settled_rows(fresh_rows), original_final)
        postgres_eventually(lambda: executions() == final, "both joined launches and released slots")
        fresh_join = check_join(fresh_rows)
        check_citations(sealed=False, extra=extra_citation)
        release_evaluator(kube4, timeout)
        browser.wait_for_result(second["invocation"], evaluation="succeeded")
        for trigger, expected in [(token, receipt), (fresh, second)]:
            replay_receipt(trigger, expected)
            browser.wait_for_result(second["invocation"], evaluation="succeeded")
            assert executions() == final
            assert builder.succeed(f"cat {state}/build-invocations").splitlines() == commands
        assert check_join(original_final) == original_join and check_join(fresh_rows) == fresh_join
        check_citations(sealed=True, extra=extra_citation)
        verify_unrelated()
        check_artifact()
        check_ingress()
        assert postgres_writer(observer) == writer
        assert worker_identity() == restarted_worker
        last_observed = peer_renewal(after_cold)
        print("Final peer renewal", peer_renewal(last_observed), flush=True)
