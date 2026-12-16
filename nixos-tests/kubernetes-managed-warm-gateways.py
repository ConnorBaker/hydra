
from time import monotonic


with subtest("Both original Pods read the same sender archive and independently retained receiver"):
    kube1.succeed("systemctl stop scheduled-channel")
    kube2.succeed("systemctl stop scheduled-channel receiving-store")
    archive_uid, archive_pins = serve_sender()
    bridge, = json.loads(kube2.succeed("ip -4 -j address show cni0"))
    assert replicas.bridge in [entry["local"] for entry in bridge["addr_info"]]
    allowed = " ".join(p["ip"] for p in replicas.live.values())
    rpc_bridge(kube2, f"""listen archive
    bind {replicas.bridge}:18087
    tcp-request connection reject unless {{ src {allowed} }}
    server sender {worker_ip}:18084 {archive_pins} verifyhost archive
listen receiver
    bind {replicas.bridge}:18086
    tcp-request connection reject unless {{ src {allowed} }}
    server local 127.0.0.1:{route_local["port"]}
""")
    replicas.unchanged()
    confirmed = observe()
    published, = confirmed["builds"]
    assert published["publication"]["retained"] and published["publication"]["destination"] == receiver
    assert published["outputPath"] == output and confirmed["status"] == "succeeded"
    for pod in replicas.live.values():
        direct = url.replace(web_ip, pod["ip"])
        assert http(run_path, base=direct)["run"] == confirmed
        assert http("/trigger", intent, 202, base=direct) == response | {"replayed": True}
    assert replicas.inserts() == [replicas.original_insert]
    assert trigger_row() == original and child() == receipt


with subtest("Remove the Pod that acknowledged the registration and replay through the original Service"):
    started = monotonic()
    replicas.remove_answering()
    # Probe route convergence before retrying the exact POST, once.
    kube2.wait_until_succeeds(shlex.join([tools["curl"], "-fsS", "--max-time", "10", url]), timeout=timeout)
    assert http("/trigger", saved(), 202) == response | {"replayed": True}
    assert observe() == confirmed and trigger_row() == original and child() == receipt
    assert held() == charge + "f" and grants("ledger") == grants("managed") == "1"
    print(f"Survivor replayed run {invocation} in {monotonic() - started:.2f}s after removing {replicas.answering}")
    http("/trigger", intent | {"force": False}, 409)
    assert replicas.inserts() == [replicas.original_insert]
    assert journal(attempt) == f"{invocation}|0|1|0"
    assert active_id(kube1, "sender-archive") == archive_uid
    kube1.succeed("systemctl stop sender-archive")
    hidden, = observe()["builds"]
    assert hidden["publication"] is None and hidden["status"] == "succeeded"
    serve_archive("reopened-archive")
    assert observe() == confirmed
    assert run_on(kube1, "cat", ack) == saved_ack and run_on(kube1, "cat", ack + ".publication") == first_event


with subtest("Withdraw the settled worker and restore service under a fresh supervisor identity"):
    successor = lifecycle.replace()
    assert successor != actor and observe() == confirmed
    assert child() == receipt and trigger_row() == original
    assert run_on(kube1, "cat", ack) == saved_ack and run_on(kube1, "cat", ack + ".publication") == first_event
    replicas.unchanged()


with subtest("Submit a distinct revision to the surviving Pod before starting either controller"):
    write(origin, state + "/revision", "survivor cold result\n")
    # Each cache process creates a new log with exclusive creation.
    origin.succeed(f"mv {state}/http.jsonl {state}/original-http.jsonl && systemctl start scheduled-cache")
    kube1.wait_for_open_port(tools["cachePort"], addr=evaluation_ip, timeout=timeout)
    fresh_intent = {"triggerId": secrets.token_hex(16), "force": True}
    write(kube2, state + "/fresh.json", fresh_intent)
    fresh = http("/trigger", fresh_intent, 202)
    fresh_id = fresh["runId"]
    assert not fresh["replayed"] and fresh_id > invocation
    survivor, = replicas.live.values()
    inserts = [replicas.original_insert, [fresh_id, fresh_intent["triggerId"], survivor["ip"]]]
    assert replicas.inserts() == inserts
    new_record = trigger_row(fresh_id)
    assert json.loads(new_record)["token"] == fresh_intent["triggerId"]
    fresh_epoch = json.loads(json.loads(new_record)["binding"])["producer"]["historyEpoch"]
    assert fresh_epoch != epoch
    fresh_path = f"/runs/{fresh_epoch}/{fresh_id}"
    assert http(fresh_path)["run"]["builds"] == [] and grants("ledger") == grants("managed") == "1"


def visit_fresh():
    command = [tools["reconciler"], reconcile_file, fresh_intent["triggerId"]]
    result = run_on(kube2, *command).strip()
    assert result in ("pending", "transferred")
    return result == "transferred"


with subtest("Admit a new managed execution from a second Iets report with cold input and output"):
    retry(lambda _: visit_fresh(), timeout=timeout)
    where = f" WHERE invocation='{fresh_id}'"
    assert journal(attempt + where) == f"{fresh_id}|0|1|1"
    fresh_report = json.loads(journal("SELECT CAST(report AS TEXT) FROM hydra_eval_reports" + where))
    assert fresh_report["attrPath"] == ["ci", "job"]
    new_drv, new_output = fresh_report["drvPath"], fresh_report["outputs"]["out"]
    assert new_drv != transfer.drv and new_output != output
    paths = run_on(origin, nix_store, "--store", "daemon", "--query", "--references", new_drv)
    new_input, = [p for p in paths.splitlines() if p.endswith("-scheduled-transfer-input")]
    assert new_input != transfer.input and run_on(origin, "cat", new_input) == "survivor cold result\n"
    transfer.absent(kube1, new_drv, new_input, new_output)
    transfer.absent(kube2, new_drv, new_input, new_output)
    assert grants("managed") == "1" and child(fresh_id) == ""
    assert grants("ledger") == "2"
    run_on(kube2, tools["systemdRun"], "--unit=survivor-builds", "--service-type=exec",
           tools["scheduler"], "schedule-managed-warm", schedule)
    fresh_prefix = f"{fresh_id}|0|0|81|19|f|succeeded|{successor}|retired-claimed|t|"
    retry(lambda _: child(fresh_id).startswith(fresh_prefix), timeout=timeout)
    settled = child(fresh_id)
    assert len(settled.splitlines()) == 1
    boundary, occurrence, evidence = settled.removeprefix(fresh_prefix).split("|")
    assert boundary == receipt.split("|")[10] and occurrence and occurrence != receipt.split("|")[11]
    assert evidence and evidence != receipt.split("|")[12]
    kube2.succeed("systemctl stop survivor-builds")
    assert owner() == successor and run_on(kube1, "cat", new_output) == "survivor cold result\n"
    run_on(kube1, nix_store, "--store", "daemon", "--verify-path", new_output)
    transfer.absent(origin, new_output)
    transfer.absent(kube2, new_output)
    for path in (new_input, new_drv):
        meta = run_on(origin, "cat", state + "/cache/" + narinfo(path))
        archive, = [line[5:] for line in meta.splitlines() if line.startswith("URL: nar/")]
        assert transfer.response(archive, 200)
    origin.succeed(f"""printf '%s\\n' '"release"' > {state}/release.nix""", timeout=timeout)
    retry(lambda _: journal(attempt + where) == f"{fresh_id}|0|1|0", timeout=timeout)
    retry(lambda _: visit_fresh() and admin("ledger", """
        SELECT count(*) FROM hydra_resource_reserved.slot_grants WHERE held
    """) == "0", timeout=timeout)
    retry(lambda _: http(fresh_path)["run"]["status"] == "succeeded", timeout=timeout)
    page = http(fresh_path)
    assert page["epoch"] == fresh_epoch and page["run"]["id"] == fresh_id and page["run"]["status"] == "succeeded"
    result, = page["run"]["builds"]
    assert result["status"] == "succeeded" and result["outputPath"] == new_output and result["publication"] is None
    assert http("/trigger", fresh_intent, 202) == fresh | {"replayed": True}
    assert http("/trigger", intent, 202) == response | {"replayed": True}
    # The fresh invocation displaced the first snapshot from the latest slot.
    retry(lambda _: observe()["status"] == "succeeded", timeout=timeout)
    assert observe() == confirmed and closure(kube2) == expected
    assert replicas.inserts() == inserts and trigger_row(invocation) == original and trigger_row(fresh_id) == new_record
    assert child(invocation) == receipt and child(fresh_id) == settled
    assert grants("ledger") == grants("managed") == "2"
    assert admin("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "2"
    replicas.unchanged()
    print(f"Survivor completed fresh cold run {fresh_id} after {monotonic() - started:.2f}s")
