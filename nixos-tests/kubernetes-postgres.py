"""CloudNativePG setup and exact committed-read probes for K3s VM tests."""

import datetime as postgres_datetime
import json as postgres_json
from shlex import join as postgres_shell_join
import time as postgres_time


def postgres_kubectl(machine, *args):
    return machine.succeed(postgres_shell_join(["k3s", "kubectl", *args]),
                           timeout=postgres_datetime.timedelta(seconds=20)).strip()


def postgres_objects(machine, *args):
    return postgres_json.loads(postgres_kubectl(machine, "-n", "hydra", "get", *args, "-o=json"))


def postgres_eventually(probe, description, seconds=150):
    deadline = postgres_time.monotonic() + seconds
    while postgres_time.monotonic() < deadline:
        if answer := probe():
            return answer
        postgres_time.sleep(1)
    raise AssertionError(f"timed out waiting for {description}")


def postgres_install(machine, operator_manifest, resources):
    postgres_kubectl(machine, "apply", "--server-side", "-f", operator_manifest)
    operator = ["-n", "cnpg-system", "deployment/cnpg-controller-manager"]
    # Keep the operator's Lease holder recoverable independently of data placement.
    patch = {"spec": {"replicas": 2, "template": {"spec": {"affinity": {"podAntiAffinity": {
        "requiredDuringSchedulingIgnoredDuringExecution": [{
            "labelSelector": {"matchLabels": {"app.kubernetes.io/name": "cloudnative-pg"}},
            "topologyKey": "kubernetes.io/hostname",
        }],
    }}}}}}
    postgres_kubectl(machine, "patch", *operator, "--type=merge", "-p", postgres_json.dumps(patch))
    machine.succeed(postgres_shell_join(["k3s", "kubectl", "-n", "cnpg-system", "rollout", "status",
                                         "deployment/cnpg-controller-manager", "--timeout=120s"]),
                    timeout=postgres_datetime.timedelta(seconds=130))
    machine.wait_until_succeeds(postgres_shell_join(["k3s", "kubectl", "apply", "--server-side", "-f", resources]),
                               timeout=postgres_datetime.timedelta(seconds=45))


def postgres_writer(machine):
    cluster = postgres_objects(machine, "cluster/hydra-db").get("status", {})
    primary = cluster.get("currentPrimary")
    if not primary or primary != cluster.get("targetPrimary"):
        return None
    endpoints = postgres_objects(machine, "endpointslices", "-l", "kubernetes.io/service-name=hydra-db-rw")
    ready = [endpoint for item in endpoints["items"] for endpoint in (item.get("endpoints") or [])
             if endpoint.get("conditions", {}).get("ready") and endpoint.get("targetRef")]
    if len(ready) != 1 or ready[0]["targetRef"]["name"] != primary:
        return None
    leases = postgres_objects(machine, "leases", "--field-selector=metadata.name=hydra-db")
    if len(leases["items"]) != 1 or leases["items"][0]["spec"].get("holderIdentity") != primary:
        return None
    return primary, ready[0]["nodeName"]


def postgres_sql(machine, pod, statement, database="hydra", *, direct=False):
    client = ["psql", "-XqAt", "--set=ON_ERROR_STOP=1", f"--dbname={database}", "--command", statement]
    if direct:
        client += ["--username=postgres"]
    else:
        client = ["env", "PGPASSWORD=fixture-hydra-postgres", "PGCONNECT_TIMEOUT=4",
                  *client, "--username=hydra", "--host=hydra-db-rw.hydra.svc.cluster.local"]
    status, answer = machine.execute(postgres_shell_join(["k3s", "kubectl", "-n", "hydra", "exec", pod,
                                                          "-c", "postgres", "--", *client]),
                                     timeout=postgres_datetime.timedelta(seconds=15))
    if status != 0:
        print("PostgreSQL command failed", pod, database, direct, status, flush=True)
        return None
    return answer.strip()


def postgres_apps_ready(machine, writer):
    for database in ("hydra_a", "hydra_b"):
        user = postgres_sql(machine, writer, "SELECT current_user", database)
        if user != "hydra":
            print("PostgreSQL user probe failed", writer, database, user, flush=True)
            return False
    return True


def postgres_quorum_ready(machine):
    # A running replica bootstrap Job can occupy the third host for minutes.
    # Wait for three postgres containers before polling the writer and quorum.
    pods = postgres_kubectl(machine, "-n", "hydra", "get", "pods", "-l", "cnpg.io/cluster=hydra-db",
                            "--field-selector=status.phase=Running", "--no-headers",
                            "-o", "custom-columns=NAME:.metadata.name,NODE:.spec.nodeName,"
                            "OWNERS:.metadata.ownerReferences[*].kind,CONTAINERS:.spec.containers[*].name")
    rows = [line.split() for line in pods.splitlines()]
    if any(len(row) != 4 for row in rows) or len({row[0] for row in rows}) != len(rows):
        print("Unexpected PostgreSQL pod listing", flush=True)
        return None
    instances = {name: node for name, node, owners, containers in rows
                 if "Job" not in owners.split(",") and "postgres" in containers.split(",")}
    placement = set(instances.values())
    if len(instances) != 3 or len(placement) != 3 or placement != {row[1] for row in rows}:
        print("Waiting for three PostgreSQL instances", rows, flush=True)
        return None
    writer = postgres_writer(machine)
    affinity = postgres_objects(machine, "cluster/hydra-db")["spec"]["affinity"]["nodeAffinity"]
    terms = affinity["requiredDuringSchedulingIgnoredDuringExecution"]["nodeSelectorTerms"]
    allowed = {host for term in terms for expression in term["matchExpressions"]
               if expression["key"] == "kubernetes.io/hostname" and expression["operator"] == "In"
               for host in expression["values"]}
    if writer is None or instances.get(writer[0]) != writer[1] or not placement <= allowed:
        print("Unexpected PostgreSQL writer or placement", writer, instances, allowed, flush=True)
        return None
    quorum = postgres_objects(machine, "failoverquorums", "--field-selector=metadata.name=hydra-db")["items"]
    if len(quorum) != 1:
        print("Unexpected PostgreSQL failover quorum count", writer, len(quorum), flush=True)
        return None
    status = quorum[0].get("status", {})
    if status.get("primary") != writer[0] or status.get("standbyNumber") != 1 or len(status.get("standbyNames", [])) != 2:
        print("Unexpected PostgreSQL failover quorum", writer, status.get("primary"),
              status.get("standbyNumber"), status.get("standbyNames"), flush=True)
        return None
    health = postgres_sql(machine, writer[0], """
        SELECT current_setting('synchronous_commit') = 'on'
           AND current_setting('synchronous_standby_names') LIKE 'ANY 1%'
           AND count(*) FILTER (WHERE state = 'streaming' AND sync_state = 'quorum') = 2
        FROM pg_stat_replication
    """, "postgres", direct=True)
    if health != "t":
        print("PostgreSQL synchronous replication probe failed", writer, health, flush=True)
        return None
    return writer if postgres_apps_ready(machine, writer[0]) else None


def postgres_writer_ip(machine, writer):
    pod = postgres_objects(machine, "pod/" + writer[0])
    assert pod["spec"]["nodeName"] == writer[1]
    return pod["status"]["podIP"]


def postgres_protect(machine):
    # A replica bootstrap may retry its join job before the third pod starts.
    try:
        writer = postgres_eventually(lambda: postgres_quorum_ready(machine),
                                     "three placed synchronous PostgreSQL instances", seconds=300)
    except AssertionError:
        selector = "cnpg.io/cluster=hydra-db"
        probes = [
            ["get", "cluster/hydra-db", "-o",
             "jsonpath={.status.phase} {.status.phaseReason} {.status.instancesStatus}"],
            ["get", "pods", "-l", selector, "-o", "wide"],
            ["logs", "-l", selector, "--all-containers=true", "--prefix=true", "--tail=35", "--limit-bytes=12288"],
        ]
        for args in probes:
            command = postgres_shell_join(["k3s", "kubectl", "-n", "hydra", *args])
            try:
                status, output = machine.execute(command, timeout=postgres_datetime.timedelta(seconds=15))
                print("PostgreSQL bootstrap diagnostic", " ".join(args[:2]), status, output, flush=True)
            except Exception as error:
                print("PostgreSQL bootstrap diagnostic unavailable", args[0], error, flush=True)
        raise
    address = postgres_writer_ip(machine, writer)
    reply = postgres_sql(machine, writer[0], """
        BEGIN;
        CREATE TABLE fixture_receipts (operation text PRIMARY KEY, response text NOT NULL);
        INSERT INTO fixture_receipts VALUES ('original', 'exact published response')
          RETURNING host(inet_server_addr()), response;
        COMMIT;
    """)
    assert reply == f"{address}|exact published response", reply
    return writer


def postgres_history(machine, pod, *, direct=False):
    return postgres_sql(machine, pod, """
        SELECT count(*) = 2
           AND count(*) FILTER (WHERE operation = 'original' AND response = 'exact published response') = 1
           AND count(*) FILTER (WHERE operation = 'successor' AND response = 'one new response') = 1
        FROM fixture_receipts
    """, direct=direct) == "t"


def postgres_recover(machine, previous):
    machine.wait_until_succeeds("k3s kubectl get --raw=/readyz", timeout=postgres_datetime.timedelta(seconds=60))

    def switched():
        writer = postgres_writer(machine)
        if writer is None or writer[0] == previous[0] or writer[1] == previous[1]:
            return None
        reply = postgres_sql(machine, writer[0], """
            SELECT pg_is_in_recovery()::text || ':' || response
              FROM fixture_receipts WHERE operation = 'original'
        """)
        return writer if reply == "false:exact published response" else None

    writer = postgres_eventually(switched, "new leased writer and the original committed receipt")
    address = postgres_writer_ip(machine, writer)
    reply = postgres_sql(machine, writer[0], """
        INSERT INTO fixture_receipts VALUES ('successor', 'one new response')
          RETURNING host(inet_server_addr()), response
    """)
    assert reply == f"{address}|one new response", reply
    assert postgres_history(machine, writer[0])
    return writer


def postgres_rejoin(machine, former, current):
    def standby():
        if postgres_quorum_ready(machine) != current:
            return None
        pod = postgres_objects(machine, "pod/" + former[0])
        if pod["spec"].get("nodeName") != former[1]:
            return None
        if postgres_sql(machine, former[0], "SELECT pg_is_in_recovery()", direct=True) != "t":
            return None
        return postgres_history(machine, former[0], direct=True)

    postgres_eventually(standby, "former writer to rejoin and replay both receipts")
    # A failed connection or a missing table cannot stand in for SQLSTATE 25006.
    refusal = postgres_sql(machine, former[0], """
        DO $probe$
        BEGIN
            INSERT INTO fixture_receipts VALUES ('stale', 'must be rejected');
            RAISE EXCEPTION 'former writer accepted an insert';
        EXCEPTION WHEN read_only_sql_transaction THEN
            NULL;
        END
        $probe$;
        SELECT pg_is_in_recovery();
    """, direct=True)
    assert refusal == "t", refusal
    assert postgres_writer(machine) == current
    assert postgres_history(machine, current[0])
    return former[0]
