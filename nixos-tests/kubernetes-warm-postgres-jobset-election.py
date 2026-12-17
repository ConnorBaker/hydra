# Loaded before the shared jobset driver. Only the scaler Pods compete.
scaler_deployment = "hydra-managed-warm-scaler"
scale_owner = "hydra.io/scaler-owner"
scale_revision = "hydra.io/scale-revision"
running_turn = '"action":"running"'
standby_line = "hydra-managed-warm-scaler-postgres: standby"
initial_authorities: tuple
pair: dict
survivor: str
returning: str
pending_uid: str
progress_after_cut: int


def scaler_pods():
    selected = get("pods", "-l", "app=" + scaler_deployment)["items"]
    return {item["metadata"]["name"]: item for item in selected if "deletionTimestamp" not in item["metadata"]}


def pod_identity(item):
    status, = item["status"]["containerStatuses"]
    assert status["ready"] and status["restartCount"] == 0
    return item["metadata"]["uid"], item["spec"]["nodeName"], status["containerID"]


def scaler_progress():
    return json.loads(sql("managed", "SELECT json_build_array(epoch, pulse) FROM hydra_resource_reserved.warm_fleet"))


def authorities():
    return (sql("managed", "SELECT pg_postmaster_start_time()"),
            run("systemctl", "show", "warm-jobset-gateway.service", "-p", "InvocationID", "--value").strip())


def gate_version():
    return sql("managed", "SELECT xmin::text FROM hydra_resource_reserved.warm_workers WHERE claimant=19")


def sandbox_identity():
    # The gate helper identifies an unprivileged Bash in a different mount namespace.
    path = wait_sandbox(pod)
    process = path.split("/root/")[0]
    started = pod_exec(pod, "/bin/cat", process + "/stat").split()[21]
    return pod_identity(get("pod/" + pod)), path, started


def start_scaler():
    global initial_authorities, pair
    initial_authorities = authorities()
    assert all(initial_authorities)
    kubectl("create", "secret", "generic", "scaler-writer-v1", "--from-file=" + worker_pg)
    kubectl("patch", "secret", "scaler-writer-v1", "--type=merge", "-p", '{"immutable":true}')
    options = dict(image=tools["scalerRef"], executable="/bin/hydra-managed-warm-scaler-postgres",
                   kubectl="/bin/kubectl", secret="scaler-writer-v1",
                   workers=[dict(name=worker, claimant="19", uid=deployment, baseline=False)],
                   history=binding["history"], wireHistory=binding["wireHistory"], scope=binding["scope"],
                   intervalMs=500, graceMs=5000, electionQuietMs=15000)
    install_hydra(kube1, "scaler", {"managedWarmScaler": options}, timeout, ["deployment/" + scaler_deployment])
    kubectl("rollout", "status", "deployment/" + scaler_deployment, "--timeout=100s")
    pair = {name: pod_identity(item) for name, item in scaler_pods().items()}
    assert len(pair) == 2 and {p[1] for p in pair.values()} == {"kube1", "kube2"}


def zero_probe(meta):
    # A live charge prevents a real zero command. Probe the Kubernetes
    # precondition without submitting a mutating contraction.
    return {"metadata": {"uid": meta["uid"], "resourceVersion": meta["resourceVersion"],
                         "labels": {scale_revision: "stale-probe"}}, "spec": {"replicas": 0}}


def during_build():
    global survivor, returning, pending_uid, progress_after_cut
    retry(lambda _: any(running_turn in kubectl("logs", name) for name in pair), timeout=timeout)
    owner, = [name for name in pair if running_turn in kubectl("logs", name)]
    survivor, = set(pair) - {owner}
    retry(lambda _: standby_line in kubectl("logs", survivor), timeout=timeout)
    assert running_turn not in kubectl("logs", survivor)
    assert {name: pod_identity(item) for name, item in scaler_pods().items()} == pair
    initial_epoch, pulse = scaler_progress()
    assert initial_epoch == 1 and pulse > 1
    sandbox = sandbox_identity()
    gate = gate_version()
    target = "deployment/" + worker
    node = pair[owner][1]
    kubectl("cordon", node)
    original = get(target)
    prior = original["metadata"]
    assert prior["uid"] == deployment and prior["labels"][scale_owner] == "1"
    request = ["patch", target, "--type=merge", "--dry-run=server", "-o=json", "-p"]
    old = json.dumps(zero_probe(prior))
    assert json.loads(kubectl(*request, old))["spec"]["replicas"] == 0
    assert get(target) == original
    kubectl("delete", "pod", owner, "--wait=true", "--timeout=60s")
    retry(lambda _: running_turn in kubectl("logs", survivor), timeout=timeout)
    new_epoch, observed = scaler_progress()
    assert new_epoch == 2 and observed > pulse
    retry(lambda _: scaler_progress()[1] > observed, timeout=timeout)
    assert scaler_progress()[0] == new_epoch
    retry(lambda _: len(scaler_pods()) == 2, timeout=timeout)
    current = scaler_pods()
    assert pod_identity(current[survivor]) == pair[survivor]
    returning, = set(current) - {survivor}
    assert current[returning]["status"]["phase"] == "Pending" and not current[returning]["spec"].get("nodeName")
    pending_uid = current[returning]["metadata"]["uid"]
    updated = get(target)
    meta = updated["metadata"]
    assert updated["spec"] == original["spec"] and meta["generation"] == prior["generation"]
    assert meta["uid"] == deployment and meta["labels"] == prior["labels"] | {scale_owner: "2"}
    assert meta["resourceVersion"] != prior["resourceVersion"]
    refusal = kube1.fail(shlex.join([*kube, *request, old]) + " 2>&1")
    assert "Error from server (Conflict)" in refusal and worker in refusal, refusal
    assert json.loads(kubectl(*request, json.dumps(zero_probe(meta))))["spec"]["replicas"] == 0
    assert get(target) == updated
    assert gate_version() == gate and sandbox_identity() == sandbox
    assert authorities() == initial_authorities and managed_grant() == active
    assert journal_state() == open_attempt and evaluation_held() == "t"
    replay_trigger()
    kubectl("uncordon", node)
    progress_after_cut = scaler_progress()[1]


def after_replay():
    kubectl("wait", "--for=condition=Ready", "pod/" + returning, "--timeout=100s")
    retry(lambda _: standby_line in kubectl("logs", returning), timeout=timeout)
    restored = scaler_pods()
    assert pod_identity(restored[survivor]) == pair[survivor]
    assert pod_identity(restored[returning])[0] == pending_uid
    assert running_turn not in kubectl("logs", returning)
    final_epoch, pulse = scaler_progress()
    assert final_epoch == 2 and pulse > progress_after_cut
    assert get("deployment/" + worker)["metadata"]["labels"][scale_owner] == "2"
    assert authorities() == initial_authorities


hooks.update(start_scaler=start_scaler, during_build=during_build, after_replay=after_replay)
