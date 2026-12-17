

# No token-based visits or one-shot scheduler after this point. Observe only
# committed writes. A translated or ambiguous client address fails attribution.
coordinator = "hydra-managed-warm-coordinator"
coordinator_secret = "managed-coordinators"
failed_agent = None
boundary_scope = bytes.fromhex(receipt.split("|")[10]).decode()
streams = [("ledger", "trigger_cursor"), ("managed", "registration_cursor"), ("managed", "held_cursor")]


def audit_coordinators(db):
    cursors = "".join(f"""
        CREATE TRIGGER advanced AFTER UPDATE ON hydra_resource_reserved.{table}
          FOR EACH ROW WHEN (NEW.revision > OLD.revision) EXECUTE FUNCTION public.record_controller()
    ;""" for database, table in streams if db == database)
    admin(db, f"""
        CREATE TABLE public.controller_writes (action text, peer inet NOT NULL, row_id numeric);
        GRANT INSERT ON public.controller_writes TO {db};
        CREATE FUNCTION public.record_controller() RETURNS trigger LANGUAGE plpgsql AS $$
        BEGIN
          INSERT INTO public.controller_writes VALUES (TG_TABLE_NAME, inet_client_addr(),
            CASE WHEN TG_TABLE_NAME LIKE '%_cursor' THEN (to_jsonb(NEW)->>'revision')::numeric
                 ELSE (to_jsonb(NEW)->>'request_id')::numeric END);
          RETURN NEW;
        END $$;
        {cursors}
        CREATE TRIGGER granted AFTER INSERT ON hydra_resource_reserved.recoverable_grants
          FOR EACH ROW WHEN (NEW.assignment IS NOT NULL) EXECUTE FUNCTION public.record_controller();
        CREATE TRIGGER released AFTER UPDATE ON hydra_resource_reserved.slot_grants
          FOR EACH ROW WHEN (OLD.held AND NOT NEW.held) EXECUTE FUNCTION public.record_controller()
    """)


def controller_peers(db, action, selector):
    return admin(db, f"""
        SELECT host(peer) FROM public.controller_writes WHERE action='{action}' AND row_id {selector}
    """).splitlines()


def revisions():
    return [int(admin(db, f"SELECT revision FROM hydra_resource_reserved.{table}")) for db, table in streams]


def active_controllers(previous, ips, *, charged=False):
    for (db, table), revision in zip(streams, previous, strict=True):
        # A fresh empty held round never advances its cursor.
        if table == "held_cursor" and not charged:
            continue
        seen = set(controller_peers(db, table, f"> {revision}"))
        assert seen <= ips, (db, table, seen, ips)
        if seen != ips:
            return False
    return True


def controller_pods():
    return get("pods", "-l", "app=" + coordinator)["items"]


def secret_pin():
    # Kubernetes forbids mutation of immutable Secret data. Check this object
    # without returning its PostgreSQL credentials to the test driver.
    pin = kubectl("get", "secret/" + coordinator_secret, "-o", "jsonpath={.metadata.uid}:{.immutable}")
    uid, immutable = pin.split(":")
    assert uid and immutable == "true"
    return uid


def controllers():
    # A dead kubelet can leave its Pod marked Running until eviction.
    # Ignore only the exact failed Pod, and only while its VM is off.
    if failed_agent is not None:
        machine, process, _ = failed_agent
        assert not machine.booted and machine.process is process and process.poll() is not None
    live = {}
    for pod in controller_pods():
        meta, status, spec = pod["metadata"], pod["status"], pod["spec"]
        if failed_agent is not None and meta["uid"] == failed_agent[2]:
            assert (meta["name"], spec["nodeName"], status["podIP"]) == (lost_name, lost_node, granting_ip)
            continue
        assert "deletionTimestamp" not in meta
        if "nodeName" not in spec:
            assert status["phase"] == "Pending"
            continue
        volume, = spec["volumes"]
        assert volume["secret"]["secretName"] == coordinator_secret and spec["automountServiceAccountToken"] is False
        assert {item["key"]: item["path"] for item in volume["secret"]["items"]} == {
            key: key for key in ("schedule.json", "reconcile.json", "pg_service.conf")}
        commands = {"scheduler": [tools["scheduler"], "schedule-managed-warm", schedule],
                    "reconciler": [tools["reconciler"], "--poll-roster", reconcile_file]}
        assert not spec.get("initContainers") and not spec.get("nodeSelector")
        assert set(spec["affinity"]) == {"podAntiAffinity"}
        for container in spec["containers"]:
            assert container["command"] == commands[container["name"]] and not container.get("args")
            assert container["securityContext"]["readOnlyRootFilesystem"]
            mount, = container["volumeMounts"]
            assert mount["name"] == volume["name"] and mount["mountPath"] == settings and mount["readOnly"]
        current = status["containerStatuses"]
        assert len(current) == 2 and all(c["ready"] and c["restartCount"] == 0 for c in current)
        processes = {c["name"]: c["containerID"] for c in current}
        assert set(processes) == {"scheduler", "reconciler"} and status["podIP"] not in live
        live[status["podIP"]] = (meta["name"], meta["uid"], spec["nodeName"], processes)
    return live


def isolated_agent(name, uid):
    # The taint excluded infrastructure Pods during cluster bootstrap.
    pods = json.loads(postgres_kubectl(kube2, "get", "pods", "-A", "--field-selector",
                                      "spec.nodeName=" + name, "-o", "json"))
    assert [p["metadata"]["uid"] for p in pods["items"]] == [uid]
    node = get("node/" + name)
    assert any(c["type"] == "Ready" and c["status"] == "True" for c in node["status"]["conditions"])
    return node["metadata"]["uid"]


def agent_down(name, uid):
    node = get("node/" + name)
    assert node["metadata"]["uid"] == uid
    return any(c["type"] == "Ready" and c["status"] in ("Unknown", "False")
               for c in node["status"]["conditions"])


def coordinator_environment(*, charged):
    replicas.unchanged()
    primary = get("pod/" + replication.writer[0])
    assert primary["spec"]["nodeName"] not in coordinator_agents
    return (lifecycle.check(successor, 4, successor, charged), active_id(kube1, unit),
            active_id(origin, "scheduled-evaluator"), primary["metadata"]["uid"],
            admin("postgres", "SELECT pg_postmaster_start_time()"),
            secret_pin(),
            get(deployment)["metadata"]["generation"],
            get("service/hydra-db-rw")["metadata"]["uid"])


def coordinator_submit(text):
    write(origin, state + "/revision", text + "\n")
    request = {"triggerId": secrets.token_hex(16), "force": True}
    answer = http("/trigger", request, 202)
    run = answer["runId"]
    assert not answer["replayed"] and run > fresh_id
    registration = trigger_row(run)
    assert json.loads(registration)["token"] == request["triggerId"]
    retry(lambda _: child(run) != "", timeout=timeout)
    return run, request, answer, registration, text


def assignment_for(run):
    row = admin("managed", f"""
        SELECT g.request_id,g.generation,g.assignment,encode(g.descriptor,'hex'),s.charges
          FROM hydra_realization_registration.bindings b
          JOIN hydra_resource_reserved.recoverable_grants g USING (request_id)
          JOIN hydra_resource_reserved.slot_grants s USING (request_id,generation,operation)
         WHERE b.invocation={int(run)} AND g.assignment IS NOT NULL
    """)
    assert len(row.splitlines()) == 1
    request, generation, assignment, descriptor, charges = row.split("|")
    assert charges == "{1}" and descriptor
    peer, = controller_peers("managed", "recoverable_grants", "= " + request)
    return "-".join((request, generation, assignment)), peer, row


def execution_for(occurrence):
    suffix = "-".join(map(str, json.loads(boundary_scope))) + "-" + occurrence + ".service"
    return ["hydra-" + role + "-" + suffix for role in ("executor", "build")]


def finish_coordinated(submission, grant, count, members):
    releasing_ip, = members
    run, request, answer, registration, text = submission
    occurrence, _, _ = grant
    identity = boundary_scope.encode().hex() + "|" + occurrence.encode().hex()
    prefix = f"{run}|0|0|81|19|f|succeeded|{successor}|retired-claimed|t|{identity}|"
    retry(lambda _: child(run).startswith(prefix), timeout=timeout)
    final = child(run)
    assert len(final.splitlines()) == 1 and final.removeprefix(prefix)
    assert assignment_for(run) == grant and owner() == successor
    assert admin("managed", f"""
        SELECT convert_from(quiet_evidence,'UTF8') FROM hydra_resource_reserved.launches
         WHERE occurrence=convert_to('{occurrence}','UTF8')
    """) == "whole-action-joined"
    units = execution_for(occurrence)
    events = run_on(kube1, "journalctl", "-b", "-q", "-o", "json", "--output-fields=UNIT", "_PID=1",
                    "MESSAGE_ID=39f53479d3a045ac8e11786248231fbf", *["UNIT=" + name for name in units])
    assert sorted(json.loads(line)["UNIT"] for line in events.splitlines()) == sorted(units)
    where = f" WHERE invocation='{run}'"
    assert journal(attempt + where) == f"{run}|0|1|1"
    result = json.loads(journal(report_query + where))["outputs"]["out"]
    assert result not in (output, new_output) and run_on(kube1, "cat", result) == text + "\n"
    run_on(kube1, nix_store, "--store", "daemon", "--verify-path", result)
    origin.succeed(f"""printf '%s\\n' '"release"' > {state}/release.nix""", timeout=timeout)
    retry(lambda _: journal(attempt + where) == f"{run}|0|1|0", timeout=timeout)
    retry(lambda _: controller_peers("ledger", "slot_grants", f"= {run}") == [releasing_ip], timeout=timeout)
    for db in ("ledger", "managed"):
        assert grants(db) == str(count)
        assert admin(db, "SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held") == "0"
    assert admin("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == str(count)
    run_epoch = json.loads(json.loads(registration)["binding"])["producer"]["historyEpoch"]
    path = f"/runs/{run_epoch}/{run}"
    retry(lambda _: http(path)["run"]["status"] == "succeeded", timeout=timeout)
    build, = http(path)["run"]["builds"]
    assert build["status"] == "succeeded" and build["outputPath"] == result
    assert http("/trigger", request, 202) == answer | {"replayed": True}
    http("/trigger", request | {"force": False}, 409)
    assert trigger_row(run) == registration and child(run) == final
    assert controllers() == members
    return final


with subtest("Install one trigger roster and observe committed cursor advances from both coordinator Pods"):
    kube2.fail("systemctl is-active --quiet survivor-builds scheduled-builds")
    run_on(kube2, tools["reconciler"], "--install-roster", reconcile_file)
    for database in ("ledger", "managed"):
        audit_coordinators(database)
    start_revisions = revisions()
    assert tools["profile"] == settings + "/pg_service.conf"
    write(kube2, settings + "/controller.conf", pg_profile("source_ro", "ledger", "managed"))
    kubectl("create", "secret", "generic", coordinator_secret, "--from-file=" + schedule,
            "--from-file=" + reconcile_file, "--from-file=pg_service.conf=" + settings + "/controller.conf")
    kubectl("patch", "secret", coordinator_secret, "--type=merge", "-p", '{"immutable":true}')
    installed_secret = secret_pin()
    hosts = set(coordinator_agents) or set(tools["web"]["hostnames"])
    excluded = sorted({f"kube{i}" for i in range(1, 6)} - hosts)
    kubectl("cordon", *excluded)
    if coordinator_agents:
        kubectl("taint", "nodes", *sorted(hosts), "hydra.io/coordinator:NoSchedule-")
    values = {"image": tools["web"]["image"], "scheduler": tools["scheduler"],
              "reconciler": tools["reconciler"], "secret": coordinator_secret}
    deployment = "deployment/" + coordinator
    install_hydra(kube2, "coordinators", {"managedWarmCoordinators": values}, timeout, [deployment])
    kubectl("rollout", "status", deployment, "--timeout=150s")
    pair = controllers()
    assert len(pair) == 2 and {pod[2] for pod in pair.values()} == hosts
    retry(lambda _: active_controllers(start_revisions, set(pair)), timeout=timeout)
    assert controllers() == pair and secret_pin() == installed_secret


fault = "Power off the VM of" if coordinator_agents else "Delete the Pod of"
with subtest(f"{fault} the coordinator that granted a running stock build"):
    interrupted = coordinator_submit("coordinator interrupted")
    third = interrupted[0]
    current_grant = assignment_for(third)
    occurrence, granting_ip, _ = current_grant
    lost_name, lost_uid, lost_node, _ = pair[granting_ip]
    remaining = {ip: item for ip, item in pair.items() if ip != granting_ip}
    remaining_ip, = remaining
    executor, build_unit = execution_for(occurrence)
    locate = shlex.join([tools["locateFIFO"], build_unit])
    fifo = kube1.wait_until_succeeds(locate, timeout=timeout).strip()
    identities = [active_id(kube1, u) for u in (unit, executor, build_unit)]
    charged = child(third)
    assert charged == (f"{third}|0|0|81|19|t|pending|{successor}|claimed|f|"
                       f"{boundary_scope.encode().hex()}|{occurrence.encode().hex()}|")
    assert controllers() == pair
    if coordinator_agents:
        protected = coordinator_environment(charged=True)
        node_id = isolated_agent(lost_node, lost_uid)
        victim = coordinator_agents[lost_node]
        qemu = victim.process
        assert victim.booted and qemu is not None and qemu.poll() is None
        victim.crash()
        failed_agent = (victim, qemu, lost_uid)
        assert controllers() == remaining
        retry(lambda _: agent_down(lost_node, node_id), timeout=timeout)
        # Do not credit a transaction still in flight at the power cut.
        retry(lambda _: admin("postgres", f"""
            SELECT NOT EXISTS (SELECT FROM pg_stat_activity
              WHERE client_addr = '{granting_ip}'::inet
                AND (xact_start IS NOT NULL OR state IS DISTINCT FROM 'idle'))
        """) == "t", timeout=timeout)
        assert coordinator_environment(charged=True) == protected
    else:
        kubectl("cordon", lost_node)
        kubectl("delete", "pod/" + lost_name, "--timeout=100s")
        retry(lambda _: len(controller_pods()) == 2 and all(
            p["metadata"]["uid"] != lost_uid for p in controller_pods()), timeout=timeout)
        assert controllers() == remaining
        waiting, = [p for p in controller_pods() if "nodeName" not in p["spec"]]
        assert waiting["status"]["phase"] == "Pending"
    cut = revisions()
    retry(lambda _: active_controllers(cut, {remaining_ip}, charged=True), timeout=timeout)
    assert controllers() == remaining and assignment_for(third) == current_grant
    assert child(third) == charged and trigger_row(third) == interrupted[3] and owner() == successor
    assert identities == [active_id(kube1, u) for u in (unit, executor, build_unit)]
    assert kube1.succeed(locate).strip() == fifo
    write(kube1, fifo, "release\n")
    third_receipt = finish_coordinated(interrupted, current_grant, 3, remaining)


with subtest("The unchanged peer admits a fresh run alone before any replacement"):
    alone = coordinator_submit("coordinator survivor")
    fourth = alone[0]
    fourth_grant = assignment_for(fourth)
    assert fourth > third and fourth_grant[0] != occurrence and fourth_grant[1] == remaining_ip
    assert controller_peers("ledger", "recoverable_grants", f"= {fourth}") == [remaining_ip]
    fourth_receipt = finish_coordinated(alone, fourth_grant, 4, remaining)
    if coordinator_agents:
        assert controllers() == remaining and agent_down(lost_node, node_id)
        assert coordinator_environment(charged=False) == protected
        assert active_controllers(cut, {remaining_ip}, charged=True)
    else:
        spare = excluded[-1]
        kubectl("uncordon", spare)
        kubectl("rollout", "status", deployment, "--timeout=150s")
        restored = controllers()
        assert len(restored) == 2 and restored[remaining_ip] == remaining[remaining_ip]
        replacement, = set(restored) - {remaining_ip}
        assert restored[replacement][1:3] == (waiting["metadata"]["uid"], spare)
        restarted = revisions()
        retry(lambda _: active_controllers(restarted, set(restored)), timeout=timeout)
        assert controllers() == restored and secret_pin() == installed_secret
    assert trigger_row(invocation) == original and trigger_row(fresh_id) == new_record
    assert child(invocation) == receipt and child(fresh_id) == settled
    assert child(third) == third_receipt and child(fourth) == fourth_receipt
    assert grants("managed") == grants("ledger") == "4" and len(replicas.inserts()) == 4
    replicas.unchanged()
    assert postgres_evaluator
    replication.check_evaluator()
    assert journal(attempt + " ORDER BY invocation") == "\n".join(
        f"{run}|0|1|0" for run in (invocation, fresh_id, third, fourth))


def audited_grants(db):
    return admin(db, """
        SELECT row_id, host(peer) FROM public.controller_writes WHERE action='recoverable_grants'
    """).splitlines()


def check_new_grant(previous, current, request, peer):
    # An ambiguous, additional or missing peer cannot witness this grant.
    assert sorted(current) == sorted([*previous, f"{request}|{peer}"]), (previous, current, request, peer)


def single_replacement(pending_uid):
    assert controllers() == replacement_only
    assert {p["metadata"]["uid"] for p in controller_pods()} == {waiting_uid, pending_uid}
    nodes = get("nodes")["items"]
    assert {n["metadata"]["name"] for n in nodes} == hosts | set(excluded)
    assert {n["metadata"]["name"] for n in nodes if not n["spec"].get("unschedulable")} == {spare}
    assert coordinator_environment(charged=False) == stable


if not coordinator_agents:
    with subtest("Only the new Pod on the spare node admits and releases a fifth run"):
        survivor_name, survivor_uid, survivor_node, _ = remaining[remaining_ip]
        replacement_only = {replacement: restored[replacement]}
        waiting_uid = waiting["metadata"]["uid"]
        assert replacement not in pair and waiting_uid not in {p[1] for p in pair.values()}
        assert not (set(restored[replacement][3].values()) &
                    {cid for p in pair.values() for cid in p[3].values()})
        stable = coordinator_environment(charged=False)
        kubectl("cordon", survivor_node)
        kubectl("delete", "pod/" + survivor_name, "--timeout=100s")
        retry(lambda _: len(controller_pods()) == 2 and all(
            p["metadata"]["uid"] != survivor_uid for p in controller_pods()), timeout=timeout)
        pending, = [p for p in controller_pods() if "nodeName" not in p["spec"]]
        pending_uid = pending["metadata"]["uid"]
        assert pending_uid not in {lost_uid, survivor_uid, waiting_uid}
        retry(lambda _: admin("postgres", f"""
            SELECT NOT EXISTS (SELECT FROM pg_stat_activity
              WHERE client_addr IN ('{granting_ip}'::inet, '{remaining_ip}'::inet))
        """) == "t", timeout=timeout)
        single_replacement(pending_uid)
        solo_cut = revisions()
        retry(lambda _: active_controllers(solo_cut, {replacement}), timeout=timeout)
        previous = {db: audited_grants(db) for db in ("ledger", "managed")}
        assert all(len(rows) == 2 for rows in previous.values())
        prior_inserts = replicas.inserts()
        on_spare = coordinator_submit("coordinator replacement")
        fifth = on_spare[0]
        fifth_grant = assignment_for(fifth)
        assert fifth > fourth and fifth_grant[0] not in (occurrence, fourth_grant[0])
        assert fifth_grant[1] == replacement
        fifth_receipt = finish_coordinated(on_spare, fifth_grant, 5, replacement_only)
        check_new_grant(previous["ledger"], audited_grants("ledger"), fifth, replacement)
        check_new_grant(previous["managed"], audited_grants("managed"), fifth_grant[2].split("|")[0], replacement)
        assert active_controllers(solo_cut, {replacement})
        assert assignment_for(third) == current_grant and assignment_for(fourth) == fourth_grant
        assert controller_peers("ledger", "recoverable_grants", f"= {fourth}") == [remaining_ip]

        for run_id, body, answer, registration, evidence in [
            (invocation, intent, response, original, receipt),
            (fresh_id, fresh_intent, fresh, new_record, settled),
            (*interrupted[:4], third_receipt),
            (*alone[:4], fourth_receipt),
            (*on_spare[:4], fifth_receipt),
        ]:
            assert http("/trigger", body, 202) == answer | {"replayed": True}
            assert trigger_row(run_id) == registration and child(run_id) == evidence
        assert replicas.inserts() == [*prior_inserts, [fifth, on_spare[1]["triggerId"], survivor["ip"]]]
        assert grants("ledger") == grants("managed") == "5"
        assert journal(attempt + " ORDER BY invocation") == "\n".join(
            f"{run}|0|1|0" for run in (invocation, fresh_id, third, fourth, fifth))
        single_replacement(pending_uid)
        kubectl("uncordon", lost_node, survivor_node, *excluded[:-1])
