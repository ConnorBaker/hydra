"""Submit one real jobset to the cold PostgreSQL worker fleet through HTTP."""

timeout = timedelta(seconds=120)
state = tools["state"]
project, jobset = "demo", "scheduled"
worker = "scheduled-builder"
worker_port = 20070
evaluator_route = {"host": "127.0.0.1", "port": tools["evaluatorPort"]}
planner_route = {"host": "127.0.0.1", "port": tools["plannerPort"], "timeoutMs": 10000}
kube = [tools["k3s"], "kubectl", "-n", "hydra"]
labels = {"hydra.io/worker": worker, "hydra.io/claimant": "19", "hydra.io/autoscale": "true"}
url = f"http://127.0.0.1:{tools['gatewayPort']}/api/v1/jobsets/{project}/{jobset}"


def run(*args):
    return kube1.succeed(shlex.join(args), timeout=timeout)


def kubectl(*args):
    return run(*kube, *args)


def get(*args):
    return json.loads(kubectl("get", *args, "-o=json"))


def pod_exec(pod, *args):
    return kubectl("exec", pod, "--", *args)


def write(name, text):
    path = state + "/" + name
    data = text if isinstance(text, str) else json.dumps(text)
    kube1.succeed("umask 077 && " + shlex.join(["printf", "%s", data]) + " > " + quote(path))
    return path


def install(manifest):
    kubectl("create", "-f", write("object.json", manifest))


def service(name):
    return {"service": name, "serviceFile": tools["services"]}


def sql(database, query):
    if tools["promotion"] and database == "managed":
        return hooks["managed_sql"](query)
    args = [tools["runuser"], "-u", "postgres", "--", tools["psql"], "-XqAtw",
            "-v", "ON_ERROR_STOP=1", "-d", database, "-c", query]
    return kube1.succeed("cd / && " + shlex.join(args), timeout=timeout).strip()


def http(suffix, body=None, expected=200):
    args = [tools["curl"], "-q", "-sS", "--max-time", "30", "-w", "\n%{http_code}", url + suffix]
    if body is not None:
        args.extend(["--json", json.dumps(body)])
    data, status = run(*args).strip().rsplit("\n", 1)
    assert int(status) == expected, (status, data)
    return json.loads(data)


def cursor():
    return sql("managed", "SELECT revision || ':' || coalesce(encode(marker,'hex'),'') "
                         "FROM hydra_resource_reserved.registration_cursor")


def fleet():
    return json.loads(run(tools["scaler"], state + "/scaler.json", "--inspect"))


def pods():
    return get("pods", "-l", "hydra.io/worker=" + worker)["items"]


def desired():
    obj = get("deployment/" + worker)
    assert obj["metadata"]["uid"] == deployment
    return obj["spec"]["replicas"]


def cold(_):
    return desired() == 0 and not pods() and fleet()["admitted"] is None


def serving(_):
    status = fleet()
    if desired() != 1 or status["admitted"] is None:
        return False
    matches = [p for p in pods() if p["metadata"]["uid"] == status["admitted"]]
    if len(matches) != 1 or matches[0]["metadata"].get("deletionTimestamp"):
        return False
    service_route = get("service/" + worker)
    assert service_route["metadata"]["uid"] == service_uid and service_route["spec"]["clusterIP"] == address
    parts = get("endpointslices", "-l", "kubernetes.io/service-name=" + worker)["items"]
    targets = [r["targetRef"]["uid"] for part in parts for r in part["endpoints"] if r["conditions"].get("ready")]
    return targets == [status["admitted"]]


def trigger_row(run_id=None):
    return sql("source", f"""
        SELECT json_build_object('id', invocation, 'scope', convert_from(scope,'UTF8'),
               'token', convert_from(trigger_id,'UTF8'), 'submission', encode(submission,'hex'),
               'binding', convert_from(binding,'UTF8')) FROM hydra_jobset_run_registry.runs WHERE invocation={int(invocation if run_id is None else run_id)}
    """)


def replay_trigger():
    response = http("/trigger", intent, 202)
    assert response["replayed"] and response["runId"] == invocation
    assert trigger_row() == original_trigger


def read_run():
    response = http(run_path)
    assert response["epoch"] == epoch and response["run"]["id"] == invocation
    return response["run"]


def reconcile(path):
    return reconcile_request(path, intent)


def reconcile_request(path, request):
    reply = run(tools["reconciler"], path, request["triggerId"]).strip()
    assert reply in ("pending", "transferred"), reply
    return reply == "transferred"


def journal_state():
    return sql("evaluator", """
        SELECT invocation, number, next_ordinal, outcome IS NULL, prelaunch
          FROM hydra_evaluation_journal.attempts
    """)


def evaluation_held():
    return sql("ledger", "SELECT held FROM hydra_resource_reserved.slot_grants")


def managed_grant(run_id=None):
    row = sql("managed", f"""
        SELECT json_build_object(
          'run', b.invocation, 'attempt', b.attempt, 'report', b.ordinal::numeric,
          'request', g.request_id, 'generation', g.generation, 'operation', g.operation,
          'claimant', g.claimant, 'assignment', g.assignment, 'descriptor', convert_from(g.descriptor,'UTF8'),
          'held', s.held, 'charges', s.charges, 'state', r.state,
          'actor', convert_from(l.instance,'UTF8'), 'launch', l.state,
          'quiet', l.quiet_evidence IS NOT NULL, 'receipt', encode(r.success_reference,'hex'))
          FROM hydra_realization_registration.bindings b
          JOIN hydra_resource_reserved.recoverable_grants g USING (request_id)
          JOIN hydra_resource_reserved.recoverable_requests r USING (request_id,generation)
          JOIN hydra_resource_reserved.slot_grants s USING (request_id,generation,operation)
          LEFT JOIN hydra_resource_reserved.launches l USING (request_id,generation,assignment)
         WHERE g.operation=r.winning_operation AND b.invocation={int(invocation if run_id is None else run_id)}
    """)
    return json.loads(row) if row else None


def assert_one_grant(database):
    assert sql(database, "SELECT count(*) FROM hydra_resource_reserved.recoverable_grants") == "1"


def solver_reports():
    log = run("journalctl", "-u", "warm-jobset-planner.service", "-o", "cat", "--no-pager")
    return [json.loads(line) for line in log.splitlines() if line.startswith("{")]


def wait_gateway():
    kube1.wait_until_succeeds(shlex.join([tools["curl"], "-fsS", "--max-time", "10", url]), timeout=timeout)


start_kubernetes()
with subtest("Provision PostgreSQL capture, queue histories and an empty worker Deployment"):
    kube1.wait_for_unit("postgresql-setup.service", timeout=timeout)
    run("install", "-d", "-m", "0700", state, state + "/planner")
    if tools["promotion"]:
        hooks["before_provision"]()
    sql("postgres", "ALTER ROLE reader SET default_transaction_read_only=on")
    for database in ("source", "ledger", "managed"):
        sql(database, f"ALTER DEFAULT PRIVILEGES FOR ROLE {database} GRANT USAGE ON SCHEMAS TO reader; "
                      f"ALTER DEFAULT PRIVILEGES FOR ROLE {database} GRANT SELECT ON TABLES TO reader")
    source = {"source": tools["jobs"],
              "evaluationArgs": ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"]}
    run("mkfifo", "-m", "0600", state + "/release.nix")
    producer = {"postgresJournal": service("evaluator") | {"epoch": 0}, "psql": tools["psql"],
                "iets": tools["iets"], "profiles": [source | {"key": "consumer"}]}
    evaluator_config = write("evaluator.json", producer)
    authority = run(tools["evaluator"], "--provision-journal", evaluator_config).strip()
    assert authority.startswith("hydra-journal-v1:") and len(authority.split(":")[1]) == 64, authority
    write("evaluator.json", producer | {"prelaunchAuthority": authority})
    run("systemctl", "start", "warm-jobset-evaluator.service")
    kube1.wait_for_open_port(tools["evaluatorPort"], addr="127.0.0.1", timeout=timeout)

    setup = tools["setupTemplate"] | evaluator_route | {"reserveWhileCold": True}
    if tools["elected"]:
        setup["scalerElection"] = True
    setup.update({key: service(key) for key in ("source", "ledger", "managed")})
    setup["rule"] = setup["rule"] | {"authority": authority}
    installed = json.loads(run(tools["setup"], write("setup.json", setup)))
    assert installed["reserveWhileCold"] and "controllerTerm" not in installed
    assert installed.get("scalerElection", False) == tools["elected"]
    queue = installed["managedWarmQueue"]
    origins = {key: queue["destination"][key] for key in ("evaluationOrigin", "realizationOrigin")}
    assert queue["destination"]["ledgerHistory"] != queue["evaluator"]["ledgerHistory"]
    binding = {"history": queue["destination"]["ledgerHistory"], "wireHistory": queue["wireHistory"],
               "scope": queue["scope"], "pool": queue["destination"]["pool"],
               "resourceLimits": queue["destination"]["resourceLimits"]}
    config = binding | {"claimants": ["19"], "claimant": "19", "host": "0.0.0.0", "port": worker_port,
                        "directory": "/execution", "launchScopes": [{"key": "ci", "systems": [tools["system"]]}],
                        "postgres": {"service": "managed", "serviceFile": "/config/pg_service.conf"}}
    worker_config = write("worker.json", config)
    primary = "target_session_attrs=primary\n" if tools["promotion"] else ""
    worker_pg = write("pg_service.conf", f"[managed]\nhost={tools['database']}\ndbname=managed\n"
                                         "user=managed\nconnect_timeout=4\n" + primary)
    if tools["elected"]:
        # A Pod on the second host can reach the writer through a translated address.
        kube1.succeed(
            "set -euo pipefail; password=$(cat /proc/sys/kernel/random/uuid); "
            "printf \"ALTER ROLE managed PASSWORD '%s';\\n\" \"$password\" | " +
            shlex.join([tools["psql"], "-U", "managed", "-d", "managed", "-Xqw", "-v", "ON_ERROR_STOP=1"]) +
            "; printf 'password=%s\\n' \"$password\" >> " + quote(worker_pg)
        )
    kubectl("create", "secret", "generic", worker, "--from-file=" + worker_config, "--from-file=" + worker_pg)
    container = {
        "name": "worker", "image": tools["image"], "imagePullPolicy": "Never", "command": [tools["stage"]],
        "securityContext": {"privileged": True, "runAsUser": 0},
        "env": [{"name": "HYDRA_WORKER_INSTANCE", "valueFrom": {"fieldRef": {"fieldPath": "metadata.uid"}}}],
        "ports": [{"name": "grpc", "containerPort": worker_port}],
        "readinessProbe": {"tcpSocket": {"port": "grpc"}, "periodSeconds": 1},
        "volumeMounts": [{"name": "config", "mountPath": "/config", "readOnly": True},
                         {"name": "execution", "mountPath": "/execution"}],
    }
    workload = {"containers": [container], "automountServiceAccountToken": False,
                "volumes": [{"name": "config", "secret": {"secretName": worker}},
                            {"name": "execution", "emptyDir": {}}]}
    if tools["elected"]:
        workload["nodeSelector"] = {"kubernetes.io/hostname": "kube1"}
    install({"apiVersion": "apps/v1", "kind": "Deployment",
             "metadata": {"name": worker, "labels": labels,
                          "annotations": {"hydra.io/history": binding["wireHistory"], "hydra.io/scope": binding["scope"]}},
             "spec": {"replicas": 0, "strategy": {"type": "Recreate"}, "selector": {"matchLabels": labels},
                      "template": {"metadata": {"labels": labels}, "spec": workload}}})
    install({"apiVersion": "v1", "kind": "Service", "metadata": {"name": worker},
             "spec": {"selector": labels, "ports": [{"name": "grpc", "port": worker_port, "targetPort": "grpc"}]}})
    endpoint = get("service/" + worker)
    address, service_uid = endpoint["spec"]["clusterIP"], endpoint["metadata"]["uid"]
    deployment = get("deployment/" + worker)["metadata"]["uid"]
    write("scaler.json", binding | {"postgres": service("managed"), "intervalMs": 500, "graceMs": 5000,
                                   "kubernetes": {"k3s": tools["k3s"], "namespace": "hydra",
                                                  "kubeconfig": "/etc/rancher/k3s/k3s.yaml"},
                                   "workers": [{"name": worker, "claimant": "19", "uid": deployment, "baseline": False}]})
    worker_route = {"host": address, "port": worker_port, "claimant": "19"}
    visitor = binding | {"postgres": service("managed"), "claimants": ["19"], "profile": "ci",
                         "realizationBatch": 2, "route": worker_route}
    visitor_config = write("visitor.json", visitor)
    schedule = write("schedule.json", visitor | origins | {"registry": service("managed"), "worker": "builder",
                     "admissionBatch": 1, "reserveWhileCold": True, "remotePlanner": planner_route})
    assert cursor() == "0:" and cold(None) and fleet()["epoch"] == 0


def history(read_only):
    suffix = "_ro" if read_only else ""
    return queue | {
        "evaluator": queue["evaluator"] | {"registry": service("source_ro"), "ledger": service("ledger" + suffix)},
        "destination": queue["destination"] |
        {"registry": service("managed" + suffix), "ledger": service("managed" + suffix)},
    }


with subtest("Register a saved HTTP trigger and transfer an open Iets report"):
    job = source | {"project": project, "name": jobset, "selections": [{"name": ["ci", "job"], "output": "out"}]}
    profile = {"project": project, "jobset": jobset, "profile": "consumer"}
    remote = {"registry": {"backend": "postgres", "executable": tools["psql"], "postgres": service("source")},
              "profiles": [profile], "evaluator": evaluator_route | {"authority": authority, "iets": tools["iets"]},
              "managedWarmQueue": history(True)}
    write("gateway.json", {"jobsets": [job], "remote": remote})
    reconcile_fields = evaluator_route | {"project": project, "jobset": jobset, "managedWarmQueue": history(False)}
    reconcile_config = write("reconcile.json", reconcile_fields)
    run("systemctl", "start", "warm-jobset-gateway.service")
    wait_gateway()
    intent = {"triggerId": secrets.token_hex(16), "force": True}
    write("trigger.json", intent)
    response = http("/trigger", intent, 202)
    invocation = response["runId"]
    assert not response["replayed"] and invocation > 0, response
    original_trigger = trigger_row()
    record = json.loads(original_trigger)
    assert record["token"] == intent["triggerId"] and record["id"] == invocation
    assert json.loads(record["scope"]) == [project, jobset]
    epoch = json.loads(record["binding"])["producer"]["historyEpoch"]
    run_path = f"/runs/{epoch}/{invocation}"
    assert read_run()["builds"] == []

    retry(lambda _: reconcile(reconcile_config), timeout=timeout)
    open_attempt = f"{invocation}|0|1|t|f"
    assert journal_state() == open_attempt and evaluation_held() == "t"
    report = json.loads(sql("evaluator", "SELECT convert_from(report,'UTF8') FROM hydra_evaluation_journal.reports"))
    assert report["attrPath"] == ["ci", "job"], report
    drv, out = report["drvPath"], report["outputs"]["out"]
    run("test", "-f", drv)
    kube1.fail("test -e " + quote(out))
    pending, = read_run()["builds"]
    assert pending["status"] == "pending" and managed_grant() is None
    assert sql("managed", "SELECT count(*) FROM hydra_realization_registration.bindings") == "1"


with subtest("An unreachable planner preserves the cursor; HiGHS then chooses one cold grant"):
    command = [tools["scheduler"], "schedule-managed-warm", schedule, "--once"]
    kube1.fail("systemctl is-active --quiet warm-jobset-planner.service", timeout=timeout)
    error = kube1.fail(shlex.join(command) + " 2>&1", timeout=timeout)
    assert "connection refused" in error.casefold() or "econnrefused" in error.casefold(), error
    assert managed_grant() is None and cursor() == "0:" and cold(None)
    assert sql("managed", "SELECT count(*) FROM hydra_resource_reserved.recoverable_grants") == "0"

    run("systemctl", "start", "warm-jobset-planner.service")
    kube1.wait_for_open_port(tools["plannerPort"], addr="127.0.0.1", timeout=timeout)
    assert run(*command).strip() == "managed warm admission pass finished"
    planner_report, = solver_reports()
    assert planner_report["selected"] == 1 and planner_report["snapshot"], planner_report
    grant = managed_grant()
    assert (grant["run"], grant["attempt"], grant["report"], grant["operation"],
            grant["claimant"], grant["generation"], grant["assignment"]) == (invocation, 0, 0, 81, 19, 0, 0)
    assert grant["held"] and grant["charges"] == [1] and grant["state"] == "pending"
    assert grant["launch"] is None and grant["actor"] is None and grant["receipt"] is None
    assert cursor().startswith("1:") and len(cursor()) > 2
    assert cold(None) and fleet()["charged"] and fleet()["epoch"] == 0
    assert_one_grant("managed")
    advertise = [tools["scheduler"], "advertise-managed-warm", visitor_config, "--once"]
    assert run(*advertise).strip() == "unchanged"
    assert sql("managed", "SELECT count(*) FROM hydra_executor_directory.roles") == "0"
    assert managed_grant() == grant
    run("systemctl", "stop", "warm-jobset-planner.service")


def confirm_route(uid, revision):
    # Only the assertion knows the expected Pod UID and directory revision.
    def observe(last):
        code, stdout = kube1.execute(shlex.join(advertise) + " 2>&1", timeout=timeout)
        if code and "unconfirmed managed worker instance" in stdout and not last:
            return False
        assert code == 0 and stdout.strip() == "advertised", (code, stdout)
        return True

    retry(observe, timeout=timeout)
    assert run(*advertise).strip() == "unchanged"
    assert sql("managed", """
        SELECT claimant, octet_length(journal), draining::int, revision,
               convert_from(worker,'UTF8'), convert_from(host,'UTF8'), port
          FROM hydra_executor_directory.roles
    """) == f"19|0|0|{revision+1}|{uid}|{address}|{worker_port}"


def wait_sandbox(pod):
    gated: list[str] = []

    def sandbox(_):
        status, path = kube1.execute(shlex.join([*kube, "exec", pod, "--", tools["gate"]]), timeout=timeout)
        if status == 0:
            gated.append(path.strip())
        return status == 0

    retry(sandbox, timeout=timeout)
    fifo, = gated
    assert fifo.startswith("/proc/") and fifo.endswith("/root/build/release")
    return fifo


def release_sandbox(pod, fifo, out):
    pod_exec(pod, "/bin/sh", "-ec", 'test -p "$1" && printf "release\n" > "$1"', "build", fifo)
    kube1.wait_until_succeeds(shlex.join([*kube, "exec", pod, "--", "/bin/test", "-f", out]), timeout=timeout)
    assert pod_exec(pod, "/bin/cat", out) == tools["contents"]
    info = json.loads(pod_exec(pod, tools["nix"] + "/nix", "--store", "local", "path-info", "--json", out))
    metadata = info[out] if isinstance(info, dict) else info[0]
    kube1.fail("test -e " + quote(out))
    return metadata


with subtest("The held visitor starts exactly the Pod admitted by the retained grant"):
    if tools["elected"]:
        hooks["start_scaler"]()
    else:
        run("systemctl", "start", "warm-jobset-scaler.service")
    retry(serving, timeout=timeout)
    live, = pods()
    pod, actor = live["metadata"]["name"], live["metadata"]["uid"]
    assert live["spec"]["nodeName"] == "kube1" and live["status"]["containerStatuses"][0]["restartCount"] == 0
    assert pod_exec(pod, "/bin/printenv", "HYDRA_WORKER_INSTANCE").strip() == actor
    assert pod_exec(pod, tools["nix"] + "/nix-store", "--store", "local", "--query", "--outputs", drv).strip() == out
    pod_exec(pod, "/bin/test", "!", "-e", out)

    confirm_route(actor, 0)
    assert managed_grant() == grant
    visit = [tools["scheduler"], "visit-managed-warm", visitor_config, "--once"]
    run(*visit)
    fifo = wait_sandbox(pod)
    active = managed_grant()
    assert active == grant | {"actor": actor, "launch": "claimed"}, active
    assert_one_grant("managed")
    assert journal_state() == open_attempt and evaluation_held() == "t" and fleet()["charged"]
    assert solver_reports() == [planner_report]
    if tools["elected"] or tools["promotion"]:
        hooks["during_build"]()
        assert serving(None) and managed_grant() == active and wait_sandbox(pod) == fifo
    metadata = release_sandbox(pod, fifo, out)


def check_build(result, receipt):
    build, = result["builds"]
    assert build["status"] == "succeeded" and build["outputPath"] == receipt["result"]["path"], build
    assert build["worker"] == f"claimant {receipt['binding']['claimant']}" and build["publication"] is None, build


def settle(run_id, grant, actor, drv, out, metadata):
    def settled(_):
        current = managed_grant(run_id)
        if current["held"]:
            run(*visit)
            current = managed_grant(run_id)
        return current["state"] == "succeeded" and not current["held"] and current["quiet"]

    retry(settled, timeout=timeout)
    terminal = managed_grant(run_id)
    assert terminal["actor"] == actor and terminal["launch"] == "retired-claimed"
    assert terminal == grant | {"actor": actor, "launch": "retired-claimed", "state": "succeeded",
                               "held": False, "quiet": True, "receipt": terminal["receipt"]}
    receipt = json.loads(bytes.fromhex(terminal["receipt"]))
    assert receipt["version"] == 1, receipt
    assert all(str(receipt["binding"][key]) == str(grant[key]) for key in
               ("request", "generation", "operation", "claimant", "assignment", "descriptor")), receipt
    artifact = receipt["result"]
    assert (artifact["derivationPath"], artifact["outputName"], artifact["path"]) == (drv, "out", out), artifact
    assert artifact["narHash"] == metadata["narHash"] and artifact["narSize"] == metadata["narSize"], artifact
    return terminal, receipt


with subtest("Complete the exact NAR receipt before the evaluator seals"):
    terminal, receipt = settle(invocation, grant, actor, drv, out, metadata)
    before = read_run()
    check_build(before, receipt)
    assert before["evaluation"]["status"] == "pending" and before["status"] != "succeeded", before
    assert journal_state() == open_attempt and evaluation_held() == "t"
    assert_one_grant("managed")
    assert sql("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "1"
    assert solver_reports() == [planner_report]
    retry(cold, timeout=timeout)


replace_gateway = not (tools["elected"] or tools["promotion"])
with subtest("Replay trigger and result with the worker absent"):

    unit = "warm-jobset-gateway.service"
    old_gateway = run("systemctl", "show", unit, "-p", "InvocationID", "--value").strip()
    if replace_gateway:
        run("systemctl", "restart", unit)
    wait_gateway()
    successor = run("systemctl", "show", unit, "-p", "InvocationID", "--value").strip()
    assert old_gateway and successor and (old_gateway != successor) == replace_gateway
    replay_trigger()
    http("/trigger", intent | {"force": False}, 409)
    observed = read_run()
    check_build(observed, receipt)
    assert observed["evaluation"]["status"] == "pending" and cold(None)
    assert managed_grant() == terminal and journal_state() == open_attempt

    kube1.succeed(f"printf '%s\\n' '\"release\"' > {quote(state + '/release.nix')}", timeout=timeout)
    retry(lambda _: journal_state() == f"{invocation}|0|1|f|f", timeout=timeout)
    # This dedicated direct evaluator accepts a successful exit as proof of its own quiescence.
    assert reconcile(reconcile_config) and evaluation_held() == "t"
    trusted = write("reconcile-success.json", reconcile_fields | {"trustDirectSuccess": True})
    retry(lambda _: reconcile(trusted) and evaluation_held() == "f", timeout=timeout)
    retry(lambda _: read_run()["status"] == "succeeded", timeout=timeout)
    check_build(read_run(), receipt)
    replay_trigger()
    assert_one_grant("ledger")
    assert_one_grant("managed")
    assert managed_grant() == terminal and cold(None) and not fleet()["charged"]
