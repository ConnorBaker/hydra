"""Scale and refresh a route-only Pod against the same managed PostgreSQL history."""

timeout = timedelta(seconds=120)
state = "/run/hydra-warm-scaler"
config_file = state + "/config.json"
name = "warm-builder"
service = "scaler.service"
successor = "scaler-successor.service"
old_epoch = "scaler-old-epoch.service"
kubectl = [tools["k3s"], "kubectl", "-n", "hydra"]
pg = tools["pg"]
runuser = [tools["runuser"], "-u", "postgres", "--"]
psql = [*runuser, pg + "/psql", "-XqAtw", "-v", "ON_ERROR_STOP=1"]
grace_ms = 4000
route_port = 20070


def write(path, value):
    kube1.succeed("umask 077 && " + shlex.join(["printf", "%s", json.dumps(value)]) + " > " + quote(path))


def admin(node, statement, database="fleet"):
    return node.succeed(shlex.join([*psql, "-d", database, "-c", statement]), timeout=timeout).strip()


def get(*objects):
    return json.loads(kube1.succeed(shlex.join([*kubectl, "get", *objects, "-o=json"]), timeout=timeout))


def bootstrap(*args):
    return kube1.succeed(shlex.join([*tools["bootstrap"], *args]), timeout=timeout).strip()


def desired():
    current = get("deployment/" + name)
    assert current["metadata"]["uid"] == deployment
    return current["spec"]["replicas"]


def pods():
    return get("pods", "-l", "hydra.io/worker=" + name)["items"]


def fleet_row(node):
    return json.loads(admin(node, """
        SELECT json_build_object('history', encode(uuid_send(f.lineage), 'hex'),
          'epoch', f.epoch, 'instance', convert_from(w.instance, 'UTF8'))
          FROM hydra_resource_reserved.warm_fleet f, hydra_resource_reserved.warm_workers w
         WHERE f.singleton AND w.claimant = 19
    """))


def assignment(node, key):
    return json.loads(admin(node, f"""
        SELECT json_build_object('request', g.request_id::text, 'generation', g.generation::text,
          'operation', g.operation::text, 'claimant', g.claimant::text, 'assignment', g.assignment::text,
          'descriptor', encode(g.descriptor, 'hex'), 'held', s.held, 'charges', s.charges,
          'state', r.state, 'launch', l.state)
          FROM hydra_resource_reserved.recoverable_grants g
          JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation)
          JOIN hydra_resource_reserved.recoverable_requests r USING (request_id, generation)
          LEFT JOIN hydra_resource_reserved.launches l USING (request_id, generation, assignment)
         WHERE g.request_id = {key} AND r.winning_operation = g.operation
    """))


def directory(node):
    return json.loads(admin(node, """
        SELECT coalesce(json_agg(json_build_object('claimant', claimant, 'journal', encode(journal, 'hex'),
          'revision', revision, 'instance', convert_from(worker, 'UTF8'), 'port', port,
          'host', convert_from(host, 'UTF8'), 'draining', draining)), '[]'::json)
          FROM hydra_executor_directory.roles
    """))


def route_record(uid, revision):
    return [{"claimant": 19, "journal": "", "revision": revision, "instance": uid,
             "host": worker_service, "port": route_port, "draining": False}]


def serving(uid, port=route_port):
    current = get("service/" + name)
    assert current["metadata"]["uid"] == service_uid and current["spec"]["clusterIP"] == worker_service
    slices = get("endpointslices", "-l", "kubernetes.io/service-name=" + name)
    ready = [(row["targetRef"]["uid"], [p["port"] for p in part["ports"]])
             for part in slices["items"] for row in part["endpoints"] if row.get("conditions", {}).get("ready")]
    return ready == [(uid, [port])]


def service_target(port):
    patch = [{"op": "replace", "path": "/spec/ports/0/targetPort", "value": port}]
    args = [*kubectl, "patch", "service/" + name, "--type=json", "-p", json.dumps(patch)]
    kube1.succeed(shlex.join(args), timeout=timeout)


def observer_config(path, host, port):
    write(path, pins | {"postgres": config["postgres"], "claimants": ["19"], "profile": "fixture",
                        "realizationBatch": 2, "route": {"claimant": "19", "host": host, "port": port}})


def refresh(uid, revision, *, refusal, invalid_endpoint=False):
    # Exercise the existing explicit comparison independently of the observer.
    host, port = ("127.0.0.1", 1) if invalid_endpoint else (worker_service, route_port)
    path = state + "/refresh.json"
    observer_config(path, host, port)
    args = [tools["scheduler"], "refresh-managed-warm", path, str(revision), uid]
    code, output = kube1.execute(shlex.join(args) + " 2>&1", timeout=timeout)
    assert code != 0 and refusal in output, (code, output)


def scaler_owner():
    current = get("deployment/" + name)
    assert current["metadata"]["uid"] == deployment
    return current["metadata"]["labels"]["hydra.io/scaler-owner"]


def gate_version(node):
    return admin(node, "SELECT xmin::text FROM hydra_resource_reserved.warm_workers WHERE claimant = 19")


def inspect():
    return json.loads(kube1.succeed(shlex.join([*scaler, "--inspect"]), timeout=timeout))


def invocation(unit):
    return kube1.succeed(f"systemctl show {quote(unit)} -p InvocationID --value", timeout=timeout).strip()


def log_count(unit, marker):
    logs = kube1.succeed(f"journalctl -u {quote(unit)} -o cat --no-pager", timeout=timeout)
    return sum(marker in line for line in logs.splitlines())


def action_count(unit, action):
    return log_count(unit, f'"action":"{action}"')


def active(node):
    current = pods()
    if len(current) != 1 or current[0]["metadata"].get("deletionTimestamp"):
        return False
    conditions = current[0]["status"].get("conditions", [])
    if not any(c["type"] == "Ready" and c["status"] == "True" for c in conditions):
        return False
    return desired() == 1 and fleet_row(node)["instance"] == current[0]["metadata"]["uid"]


def cold(node):
    return desired() == 0 and not pods() and fleet_row(node)["instance"] is None


def start_scaler(unit):
    kube1.succeed(shlex.join(["systemd-run", "--unit", unit, "--property=Type=exec", *scaler]), timeout=timeout)


start_kubernetes()
replica.start()
with subtest("Provision one managed fleet, a route-only Service and a synchronous standby"):
    kube1.wait_for_unit("postgresql-setup.service", timeout=timeout)
    replica.wait_until_succeeds(f"{pg}/pg_isready -q -h kube1 -t 2", timeout=timeout)
    kube1.succeed(f"install -d -m 0700 {state}", timeout=timeout)
    pins = {"history": "", "wireHistory": "c" * 64, "scope": "a" * 64, "pool": "warm",
            "resourceLimits": [{"name": "cpu", "maximum": 1}]}
    replica.succeed(shlex.join(["install", "-d", "-o", "postgres", "-g", "postgres", "-m", "0700",
                                tools["dataDir"]]), timeout=timeout)
    replica.succeed(shlex.join([
        *runuser, pg + "/pg_basebackup", "--pgdata", tools["dataDir"], "--wal-method=stream",
        "--checkpoint=fast", "--write-recovery-conf", "--no-password", "--dbname",
        "host=kube1 user=fleet_replication application_name=scaler_standby connect_timeout=5",
    ]), timeout=timeout)
    replica.succeed("systemctl start postgresql.target", timeout=timeout)
    replica.wait_for_unit("postgresql-setup.service", timeout=timeout)
    assert admin(replica, "SELECT pg_is_in_recovery()") == "t"
    cluster = admin(kube1, "SELECT system_identifier FROM pg_control_system()")
    assert cluster.isdecimal() and admin(replica, "SELECT system_identifier FROM pg_control_system()") == cluster
    admin(kube1, "ALTER SYSTEM SET synchronous_standby_names TO 'FIRST 1 (scaler_standby)'", "postgres")
    assert admin(kube1, "SELECT pg_reload_conf()") == "t"
    retry(lambda _: admin(kube1, "SELECT EXISTS (SELECT FROM pg_stat_replication WHERE "
                          "application_name = 'scaler_standby' AND sync_state = 'sync' AND state = 'streaming')") == "t",
          timeout=timeout)

    labels = {"hydra.io/worker": name, "hydra.io/claimant": "19", "hydra.io/autoscale": "true"}
    write(state + "/deployment.json", {
        "apiVersion": "apps/v1", "kind": "Deployment",
        "metadata": {"name": name, "namespace": "hydra", "labels": labels, "annotations": {
            "hydra.io/history": pins["wireHistory"], "hydra.io/scope": pins["scope"],
        }},
        "spec": {"replicas": 0, "strategy": {"type": "Recreate"}, "selector": {"matchLabels": labels},
                 "template": {"metadata": {"labels": labels}, "spec": {
                     "automountServiceAccountToken": False,
                     "volumes": [{"name": "fixture-tools", "hostPath": {"path": "/nix/store", "type": "Directory"}}],
                     "containers": [{"name": "route", "image": tools["image"], "imagePullPolicy": "Never",
                                     "command": [tools["responder"], pins["wireHistory"], pins["scope"]],
                                     "volumeMounts": [{"name": "fixture-tools", "mountPath": "/nix/store",
                                                       "readOnly": True}],
                                     "ports": [{"name": "grpc", "containerPort": route_port}],
                                     "env": [{"name": "HYDRA_WORKER_INSTANCE", "valueFrom": {
                                         "fieldRef": {"fieldPath": "metadata.uid"}}}],
                                     "readinessProbe": {"tcpSocket": {"port": "grpc"}, "periodSeconds": 1}}],
                 }}},
    })
    kube1.succeed(shlex.join([*kubectl, "apply", "-f", state + "/deployment.json"]), timeout=timeout)
    write(state + "/service.json", {
        "apiVersion": "v1", "kind": "Service", "metadata": {"name": name, "namespace": "hydra"},
        "spec": {"selector": labels, "ports": [{"name": "grpc", "port": route_port, "targetPort": "grpc"}]},
    })
    kube1.succeed(shlex.join([*kubectl, "apply", "-f", state + "/service.json"]), timeout=timeout)
    endpoint = get("service/" + name)
    worker_service = endpoint["spec"]["clusterIP"]
    service_uid = endpoint["metadata"]["uid"]
    deployment = get("deployment/" + name)["metadata"]["uid"]
    config = pins | {
        "postgres": {"service": "fleet", "serviceFile": tools["profile"]},
        "kubernetes": {"k3s": tools["k3s"], "kubeconfig": "/etc/rancher/k3s/k3s.yaml", "namespace": "hydra"},
        "workers": [{"name": name, "uid": deployment, "claimant": "19", "baseline": False}],
        "intervalMs": 500, "graceMs": grace_ms,
    }
    pins["history"] = bootstrap("provision")
    assert re.fullmatch(r"[a-f0-9]{32}", pins["history"])
    config["history"] = pins["history"]
    write(config_file, config)
    wrong_pin_file = state + "/wrong-fleet.json"
    write(wrong_pin_file, config | {"wireHistory": "d" * 64})
    kube1.fail(shlex.join([tools["scaler"], wrong_pin_file, "--once"]), timeout=timeout)
    assert fleet_row(kube1) == {"history": pins["history"], "epoch": 0, "instance": None}
    scaler = [tools["scaler"], config_file]
    retry(lambda _: cold(kube1), timeout=timeout)
    snapshot = inspect()
    assert snapshot["epoch"] == 0 and snapshot["admitted"] is None and not snapshot["charged"]
    assert fleet_row(kube1)["epoch"] == 0
    refresh("absent", 0, refusal="managed worker is not admitted")
    assert directory(kube1) == []
    start_scaler(service)
    retry(lambda _: action_count(service, "cold") > 0, timeout=timeout)

with subtest("A held grant activates exactly one Pod and prevents contraction beyond the idle grace"):
    bootstrap("grant", pins["history"], "101")
    retry(lambda _: active(kube1), timeout=timeout)
    first = fleet_row(kube1)["instance"]
    retry(lambda _: serving(first), timeout=timeout)
    refresh(first, 0, invalid_endpoint=True, refusal="unconfirmed managed worker route")
    assert directory(kube1) == []
    observer = "warm-observer.service"
    observer_file = state + "/observer.json"
    observer_config(observer_file, worker_service, route_port)
    kube1.succeed(shlex.join(["systemd-run", "--unit", observer, "--property=Type=exec",
                              tools["scheduler"], "advertise-managed-warm", observer_file]), timeout=timeout)
    watcher = invocation(observer)
    assert re.fullmatch(r"[0-9a-f]{32}", watcher)
    retry(lambda _: directory(kube1) == route_record(first, 1), timeout=timeout)
    assert directory(kube1) == route_record(first, 1)
    before = assignment(kube1, 101)
    assert (before["request"], before["generation"], before["operation"], before["claimant"], before["assignment"]) == (
        "101", "0", "7", "19", "0",
    )
    assert before["held"] and before["charges"] == [1] and before["state"] == "pending" and before["launch"] is None
    deadline = monotonic() + grace_ms / 1000
    retry(lambda _: monotonic() >= deadline and active(kube1), timeout=timeout)
    assert assignment(kube1, 101) == before and inspect()["charged"]

with subtest("Preserve the Pod and hold across a fenced PostgreSQL writer handoff"):
    # In the steady running branch the scaler only observes demand. A
    # failed gate mutation would disable its ledger and require a restart.
    running = action_count(service, "running")
    retry(lambda _: action_count(service, "running") > running, timeout=timeout)
    process = invocation(service)
    assert re.fullmatch(r"[0-9a-f]{32}", process)
    fleet = fleet_row(kube1)
    assert fleet == {"history": pins["history"], "epoch": 1, "instance": first}
    assert scaler_owner() == str(fleet["epoch"])
    version = gate_version(kube1)
    assert version.isdecimal()
    cutoff = admin(kube1, "SELECT pg_current_wal_flush_lsn()")
    assert re.fullmatch(r"[0-9A-F]+/[0-9A-F]+", cutoff), cutoff
    retry(lambda _: admin(replica, f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn") == "t", timeout=timeout)
    assert assignment(replica, 101) == before and fleet_row(replica) == fleet
    assert gate_version(replica) == version
    assert directory(replica) == route_record(first, 1)

    writer_error = f"hydra-managed-warm-scaler-postgres: warm-pool {name}: {pg}/psql exited with status "
    prior_errors = log_count(service, writer_error)
    kube1.succeed("touch /var/lib/fleet-writer-fenced && systemctl stop postgresql.target postgresql.service",
                  timeout=timeout)
    kube1.succeed("systemctl start postgresql.service", timeout=timeout)
    assert kube1.succeed("systemctl show postgresql.service -p ConditionResult --value").strip() == "no"
    kube1.fail("systemctl is-active --quiet postgresql.service", timeout=timeout)
    kube1.fail(f"{pg}/pg_isready -q -h kube1 -t 2", timeout=timeout)
    kube1.fail(shlex.join([*scaler, "--inspect"]), timeout=timeout)
    assert desired() == 1 and pods()[0]["metadata"]["uid"] == first
    retry(lambda _: log_count(service, writer_error) >= prior_errors + 2, timeout=timeout)
    running = action_count(service, "running")
    assert admin(replica, "SELECT pg_is_in_recovery()") == "t"
    assert invocation(service) == process and scaler_owner() == str(fleet["epoch"])
    assert admin(replica, f"SELECT pg_last_wal_replay_lsn() >= '{cutoff}'::pg_lsn") == "t"
    assert admin(replica, "SELECT pg_promote(true, 20)") == "t"
    assert admin(replica, "SELECT pg_is_in_recovery()") == "f"
    assert admin(replica, "SELECT system_identifier FROM pg_control_system()") == cluster
    retry(lambda _: action_count(service, "running") > running, timeout=timeout)
    assert invocation(service) == process and fleet_row(replica) == fleet
    assert scaler_owner() == str(fleet["epoch"]) and gate_version(replica) == version
    snapshot = inspect()
    assert snapshot["admitted"] == first and snapshot["charged"] and snapshot["epoch"] == fleet["epoch"]
    assert serving(first) and directory(replica) == route_record(first, 1)
    assert invocation(observer) == watcher
    bootstrap("replay", pins["history"], "101")
    assert assignment(replica, 101) == before and active(replica)
    assert admin(replica, "SELECT count(*) FROM hydra_resource_reserved.recoverable_grants") == "1"

with subtest("Fence an old scaler and scale down only after retiring and releasing the unused grant"):
    kube1.succeed("systemctl stop " + service, timeout=timeout)
    ready, signal = state + "/epoch-ready", state + "/check-epoch"
    stale = shlex.join([*tools["bootstrap"], "stale-epoch", pins["history"], ready, signal])
    kube1.succeed(f"systemd-run --unit {old_epoch} --property=Type=exec --remain-after-exit {stale}", timeout=timeout)
    kube1.wait_until_succeeds("test -r " + quote(ready), timeout=timeout)
    previous = fleet_row(replica)
    start_scaler(successor)
    retry(lambda _: action_count(successor, "running") > 0, timeout=timeout)
    assert fleet_row(replica) == previous | {"epoch": previous["epoch"] + 1}
    assert scaler_owner() == str(previous["epoch"] + 1)
    kube1.succeed("touch " + quote(signal), timeout=timeout)
    kube1.wait_until_succeeds(f"journalctl -u {old_epoch} -o cat --no-pager | grep -Fx superseded", timeout=timeout)
    assert assignment(replica, 101) == before and active(replica)
    bootstrap("retire", pins["history"], "101")
    retry(lambda _: cold(replica), timeout=timeout)
    assert assignment(replica, 101) == before | {"held": False, "launch": "retired-unused"}
    refresh(first, 1, refusal="managed worker is not admitted")
    assert directory(replica) == route_record(first, 1)
    # Preserve the Service address while withholding its usable route to the next Pod.
    service_target(1)

with subtest("Refresh the retained Service after the replacement receives admission"):
    bootstrap("grant", pins["history"], "102")
    retry(lambda _: active(replica), timeout=timeout)
    replacement = fleet_row(replica)["instance"]
    assert replacement != first and directory(replica) == route_record(first, 1)
    unconsumed = assignment(replica, 102)
    assert unconsumed["held"] and unconsumed["launch"] is None
    retry(lambda _: serving(replacement, 1), timeout=timeout)
    prior_refusals = log_count(observer, "unconfirmed managed worker instance")
    refresh(replacement, 1, refusal="unconfirmed managed worker route")
    assert directory(replica) == route_record(first, 1)
    refresh(first, 1, refusal="managed worker is not admitted")
    retry(lambda _: log_count(observer, "unconfirmed managed worker instance") > prior_refusals, timeout=timeout)
    assert directory(replica) == route_record(first, 1)
    service_target("grpc")
    retry(lambda _: serving(replacement), timeout=timeout)
    retry(lambda _: directory(replica) == route_record(replacement, 2), timeout=timeout)
    assert invocation(observer) == watcher
    assert directory(replica) == route_record(replacement, 2)
    bootstrap("reject-stale-pod", pins["history"], "102", first)
    assert assignment(replica, 102) == unconsumed
    bootstrap("retire", pins["history"], "102")
    retry(lambda _: cold(replica), timeout=timeout)
    assert assignment(replica, 102) == unconsumed | {"held": False, "launch": "retired-unused"}
