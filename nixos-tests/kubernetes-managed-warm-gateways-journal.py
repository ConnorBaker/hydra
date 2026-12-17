
import csv


def receiver_calls():
    command = shlex.join([tools["bridgeClient"], "-", "UNIX-CONNECT:" + stats])
    rows = kube2.succeed("printf 'show stat\\n' | " + command).removeprefix("# ")
    listener, = [r for r in csv.DictReader(rows.splitlines()) if r["svname"] == "FRONTEND"]
    assert listener["pxname"] == "receiver"
    return int(listener["stot"])


def publication_rows():
    return admin("managed", """
        SELECT encode(i.slot,'hex'), encode(i.event,'hex'), encode(c.report,'hex')
        FROM hydra_named_publication.issues i LEFT JOIN hydra_named_publication.confirmations c USING (slot)
    """).split("|")


with subtest("Confirm the pending journal entry at the receiver without an archive listener"):
    kube1.succeed("systemctl stop scheduled-channel")
    kube2.succeed("systemctl stop scheduled-channel receiving-store")
    assert "archive" not in tools and set(remote["namedPublication"]) == {
        "receiver", "host", "port", "maxBytes", "deadlineMs", "journal"}
    kube2.succeed("install -d -m 0700 " + archive_dir)
    allowed = " ".join(p["ip"] for p in replicas.live.values())
    rpc_bridge(kube2, f"""listen receiver
    bind {replicas.bridge}:18086
    tcp-request connection reject unless {{ src {allowed} }}
    server local 127.0.0.1:{route_local["port"]}
""")
    slot, event, pending = publication_rows()
    assert slot and json.loads(bytes.fromhex(event)) == json.loads(first_event) and pending == ""
    without = observe()
    historical, = without["builds"]
    assert historical["publication"] is None and receiver_calls() == 0
    write(kube2, reads, pg_profile("source_ro", "ledger_ro", "managed_ro"))
    write(kube2, journal_profile, journal_policy)
    resume = [tools["issuer"], "--resume-publication", journal_profile, saved()["triggerId"]]
    assert run_on(kube2, *resume).strip() == "confirmed"
    records = publication_rows()
    assert records[:2] == [slot, event]
    report = json.loads(bytes.fromhex(records[2]))
    for field in ("reference", "closure", "roots"):
        assert report[field] == received[field]
    assert run_on(kube2, *resume).strip() == "skipped"
    confirmed = observe()
    published, = confirmed["builds"]
    assert published["publication"]["retained"] and published["publication"]["destination"] == receiver
    assert published["outputPath"] == output and confirmed["status"] == "succeeded"
    assert historical | {"message": None, "publication": published["publication"]} == published
    assert without | {"builds": [published]} == confirmed
    assert receiver_calls() > 0
    handle = json.loads(received["reference"])
    assert handle["key"] == "received-" + key and handle["directory"] == receiver_pins
    assert handle["destination"] == "received:" + issued["source"]
    binding_path = receiver_pins + "/" + handle["key"] + ".json"
    binding = run_on(kube2, "cat", binding_path)
    assert all(json.loads(binding)[field] == value for field, value in handle.items())
    replicas.unchanged()


def sender_down():
    assert not kube1.booted and sender_process is not None and sender_process.poll() is not None
    node = get("node/kube1")
    assert node["metadata"]["uid"] == sender_uid
    return any(c["type"] == "Ready" and c["status"] in ("Unknown", "False") for c in node["status"]["conditions"])


def check_gateways(expected_run):
    assert sender_down()
    kube2.succeed(f"test ! -e {ack_dir} && test ! -e {mount} && test ! -e {archive_file} && "
                  f"test ! -e {source_pins} && test ! -e {order}.issuance")
    assert replicas.identities() == replicas.live and replicas.serving(replicas.live)
    service_meta = get("service/" + gateway)
    assert (service_meta["metadata"]["uid"], service_meta["spec"]["clusterIP"]) == replicas.service
    assert observe() == expected_run
    for pod in replicas.live.values():
        direct = url.replace(web_ip, pod["ip"])
        before = receiver_calls()
        assert http(run_path, base=direct)["run"] == expected_run
        assert receiver_calls() > before
        assert http("/trigger", intent, 202, base=direct) == response | {"replayed": True}
    assert replicas.inserts() == [replicas.original_insert]
    assert trigger_row() == original and child() == receipt and held() == charge + "f"
    assert grants("managed") == grants("ledger") == "1" and journal(attempt) == f"{invocation}|0|1|0"
    assert admin("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "1"
    assert publication_rows() == records and run_on(kube2, "cat", binding_path) == binding
    assert closure(kube2) == expected and root_link(kube2) == f"{receiver_pins}/received-{key}.root-0"


with subtest("Lose the sender and its store while both original gateway Pods reuse the protected issue"):
    sender_uid = get("node/kube1")["metadata"]["uid"]
    sender_process = kube1.process
    assert kube1.booted and sender_process is not None and sender_process.poll() is None
    kube1.crash()
    retry(lambda _: sender_down(), timeout=timeout)
    assert postgres_quorum_ready(kube2) == replication.writer
    rw = get("service/hydra-db-rw")["spec"]
    assert rw["clusterIP"] == pg_host and rw["selector"] == get("service/evaluation-writer")["spec"]["selector"]
    replication.check_evaluator_route()
    replication.check_evaluator()
    run_on(kube2, nix_store, "--store", "local", "--gc")
    assert http("/trigger", saved(), 202) == response | {"replayed": True}
    check_gateways(confirmed)


with subtest("Suppress only the publication during receiver outage, then recheck the same retained reference"):
    kube2.succeed("systemctl stop scheduled-receiver")
    check_gateways(without)
    start_on(kube2, "cold-receiver", *trusted, tools["worker"], "--serve-named-receiver", listener_file, order)
    kube2.wait_for_open_port(route_local["port"], addr="127.0.0.1", timeout=timeout)
    check_gateways(confirmed)
    assert postgres_quorum_ready(kube2) == replication.writer and sender_down()
