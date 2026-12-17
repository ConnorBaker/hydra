
# Continue the stock scheduled test on the same two stores and histories.
ack_dir = "/var/lib/hydra-managed-publication"
mount = "/run/hydra-acknowledgements"
ack = ack_dir + "/ack"
order = state + "/order"
source_pins = state + "/source-pins"
receiver_pins = state + "/receiver-pins"
nix = tools["nix"]
nix_store = tools["store"]
receiver_ip = tools["database"]
receiver = "scheduled-receiver"
route_local = {"receiver": receiver, "host": "127.0.0.1", "port": 18077, "maxBytes": 4194304}
tls = "/run/scheduled-channel"
socket_path = tls + "/daemon.sock"


def run_on(machine, *args):
    return machine.succeed(shlex.join(args), timeout=timeout)


def start_on(machine, name, *args):
    run_on(machine, "systemd-run", "--unit=" + name, "--service-type=exec", *args)


def root_link(machine):
    line, = run_on(machine, nix_store, "--store", "local", "--query", "--roots", "--", output).splitlines()
    link, target = line.split(" -> ")
    assert target == output
    return link


def closure(machine):
    args = [nix, "--store", "local", "--offline"]
    run_on(machine, *args, "store", "verify", "--recursive", "--no-trust", "--", output)
    paths = json.loads(run_on(machine, *args, "path-info", "--recursive", "--json", "--json-format", "1",
                              "--", output))
    assert output in paths
    return {path: {k: row[k] for k in ("narHash", "narSize", "references")} for path, row in paths.items()}


with subtest("Issue from the original retired worker before source garbage collection"):
    assert worker_ip != receiver_ip and owner() == actor and child() == receipt
    kube1.succeed("install -d -m 0700 " + ack_dir)
    # Keep the running supervisor's original writer profile untouched.
    reads = settings + "/issuer.conf"
    write(kube1, reads, pg_profile("source_ro", "ledger_ro", "managed_ro"))
    read_history = history(True)
    for ledger in ("evaluator", "destination"):
        for role in ("registry", "ledger"):
            read_history[ledger][role]["serviceFile"] = reads
    policy = {"worker": tools["directory"] + "/worker.json", "workerInstance": actor,
              "managedWarmQueue": read_history, "project": "demo", "jobset": "scheduled",
              "registry": source_pins, "destination": {"receiver": receiver, "directory": receiver_pins}}
    file = settings + "/issuer.json"
    issue = [tools["issuer"], file, saved()["triggerId"], order]
    provisional = root_link(kube1)
    assert provisional.startswith(tools["directory"] + "/execution/")
    write(kube1, file, policy | {"workerInstance": "another-worker"})
    assert "different assigned worker instance" in kube1.fail(shlex.join(issue) + " 2>&1", timeout=timeout)
    kube1.succeed(f"test ! -e {order} && test ! -e {order}.issuance")
    assert root_link(kube1) == provisional
    write(kube1, file, policy)
    run_on(kube1, *issue)
    raw_order = run_on(kube1, "cat", order)
    issued = json.loads(raw_order)
    assert issued["history"] == fleet["wireHistory"] and issued["scope"] == fleet["scope"]
    assert (issued["operation"], issued["claimant"], issued["assignment"]) == ("81", "19", "0")
    assert issued["receiver"] == receiver and issued["directory"] == receiver_pins
    key = json.loads(issued["source"])["key"]
    assert root_link(kube1) == f"{source_pins}/{key}.root-0"
    kube1.succeed(f"test ! -L {quote(provisional)} && test ! -e {quote(provisional)}")
    first_event = run_on(kube1, "cat", order + ".issuance")
    run_on(kube1, nix_store, "--store", "local", "--gc")
    expected = closure(kube1)
    assert expected == issued["receipt"]["closure"]
    run_on(kube1, "unlink", order)
    run_on(kube1, *issue)
    assert run_on(kube1, "cat", order) == raw_order and run_on(kube1, "cat", order + ".issuance") == first_event
    assert owner() == actor and child() == receipt


with subtest("Prepare a separate receiving store and mutually authenticated delivery and store channels"):
    kube2.succeed("test ! -e " + quote(output))
    assert not run_on(kube2, nix, "config", "show", "substituters").strip()
    assert run_on(kube2, nix, "config", "show", "max-jobs").strip() == "0"
    # Pin each peer's test certificate directly. No private key leaves its guest.
    for machine, peer, identity in ((kube1, kube2, "worker"), (kube2, kube1, "receiver")):
        machine.succeed(f"install -d -m 0700 {tls} && cd {tls} && umask 077 && "
                        f"{tools['openssl']} req -new -x509 -newkey rsa:2048 -nodes -days 1 "
                        f"-subj /CN={identity} -addext subjectAltName=DNS:{identity} "
                        "-keyout identity.key -out identity.crt && cat identity.crt identity.key > identity.pem")
        peer.succeed(f"install -d -m 0700 {tls}")
        write(peer, tls + "/ca.pem", run_on(machine, "cat", tls + "/identity.crt"))
    signing = tls + "/sign"
    kube1.succeed(f"umask 077; {nix} key generate-secret --key-name scheduled > {signing}")
    public = kube1.succeed(f"{nix} key convert-secret-to-public < {signing}").strip()
    run_on(kube1, nix, "--store", "local", "store", "sign", "--recursive", "--key-file", signing, "--", output)
    run_on(kube1, "unlink", signing)
    trusted = ["/run/current-system/sw/bin/env", "NIX_CONFIG=extra-trusted-public-keys = " + public]
    start_on(kube2, "receiving-store", *trusted, nix, "--extra-experimental-features", "daemon-trust-override",
             "daemon", "--force-untrusted", "--store", "local", "--socket-path", socket_path)
    kube2.wait_until_succeeds("test -S " + socket_path, timeout=timeout)
    for machine, mode, identity in ((kube2, "receive", "worker"), (kube1, "send", "receiver")):
        start_on(machine, "scheduled-channel", tools["channel"], mode, tls, identity, receiver_ip,
                 "18081", "18082", str(route_local["port"]), socket_path)
    kube1.wait_until_succeeds("test -S " + socket_path, timeout=timeout)
    for port in (18081, 18082):
        kube1.wait_for_open_port(port, addr=receiver_ip, timeout=timeout)
    # Provision the authorized order independently of the sender RPC.
    write(kube2, order, raw_order)
    assert run_on(kube2, "cat", order) == raw_order
    listener_file = settings + "/listener.json"
    write(kube2, listener_file, route_local | {"directory": receiver_pins, "preStaged": True})
    start_on(kube2, "scheduled-receiver", *trusted, tools["worker"], "--serve-named-receiver", listener_file, order)
    kube2.wait_for_open_port(route_local["port"], addr="127.0.0.1", timeout=timeout)
    sender_file = settings + "/sender.json"
    write(kube1, sender_file, route_local | {"directory": source_pins, "deadlineMs": 60000,
                                            "directSocket": socket_path})


def publication_gateway():
    kubectl("rollout", "status", "deployment/" + gateway, "--timeout=150s")
    pods = []

    def ready(_):
        live = get("pods", "-l", "app=" + gateway)["items"]
        if len(live) != 1 or "deletionTimestamp" in live[0]["metadata"]:
            return False
        statuses = live[0]["status"].get("containerStatuses", [])
        if len(statuses) != 2 or not all(c["ready"] for c in statuses):
            return False
        assert live[0]["spec"]["nodeName"] == "kube1" and all(c["restartCount"] == 0 for c in statuses)
        pods.append(live[0]["metadata"])
        return True

    retry(ready, timeout=timeout)
    pod = pods[0]
    mounts = kubectl("exec", pod["name"], "-c", "gateway", "--", tools["curl"], "-fsS", "file:///proc/self/mountinfo")
    options, = [row.split()[5] for row in mounts.splitlines() if row.split()[4] == mount]
    assert "ro" in options.split(",") and get("service/" + gateway)["spec"]["clusterIP"] == web_ip
    kube2.wait_until_succeeds(shlex.join([tools["curl"], "-fsS", "--max-time", "10", url]), timeout=timeout)
    return pod["uid"]


def check_publication(published):
    run = observe()
    build, = run["builds"]
    assert run["status"] == build["status"] == "succeeded"
    assert build["outputPath"] == output and build["worker"] == "claimant 19"
    badge = build["publication"]
    if published and replicas is None:
        assert badge["destination"] == receiver and badge["retained"] is True
    else:
        assert badge is None
    assert child() == receipt and trigger_row() == original


if replicas is None:
    with subtest("Mount the original sender files on a replacement gateway through a read-only claim"):
        # This local volume pins the reader to kube1. It provides no node failover.
        claim = "scheduled-acks"
        capacity = {"storage": "8Mi"}
        common = {"accessModes": ["ReadWriteOnce"], "storageClassName": ""}
        node_match = {"key": "kubernetes.io/hostname", "operator": "In", "values": ["kube1"]}
        pv = {"apiVersion": "v1", "kind": "PersistentVolume", "metadata": {"name": claim},
              "spec": common | {"capacity": capacity, "persistentVolumeReclaimPolicy": "Retain",
                                "local": {"path": ack_dir}, "claimRef": {"namespace": "hydra", "name": claim},
                                "nodeAffinity": {"required": {"nodeSelectorTerms": [{"matchExpressions": [node_match]}]}}}}
        pvc = {"apiVersion": "v1", "kind": "PersistentVolumeClaim", "metadata": {"name": claim, "namespace": "hydra"},
               "spec": common | {"volumeName": claim, "resources": {"requests": capacity}}}
        for obj in (pv, pvc):
            write(kube2, settings + "/volume.json", obj)
            kubectl("create", "-f", settings + "/volume.json")
        kubectl("wait", "--for=jsonpath={.status.phase}=Bound", "pvc/" + claim, "--timeout=60s")
        # Only the local pod subnet can reach the RPC forwarder. The Nix
        # daemon socket stays private to the sender on the worker host.
        bridge, = json.loads(kube1.succeed("ip -4 -j address show cni0"))
        local_ip, = [entry["local"] for entry in bridge["addr_info"] if entry["family"] == "inet"]
        subnet = get("node/kube1")["spec"]["podCIDR"]
        start_on(kube1, "scheduled-observer", tools["web"]["socat"],
                 f"TCP4-LISTEN:18083,bind={local_ip},range={subnet},reuseaddr,fork", "TCP4:127.0.0.1:18077")
        entry = {"project": "demo", "jobset": "scheduled", "invocation": str(invocation),
                 "job": ["ci", "job"], "output": "out", "path": mount + "/ack"}
        publication = route_local | {"host": local_ip, "port": 18083, "deadlineMs": 10000, "acknowledgements": [entry]}
        write(kube2, settings + "/gateway.json", {"jobsets": [job], "remote": remote | {"namedPublication": publication}})
        gateway_values = tools["web"] | {"hostname": "kube1", "secret": "scheduled-publication",
                                         "acknowledgementClaim": claim}
        kubectl("create", "secret", "generic", gateway_values["secret"], "--from-file=" + settings + "/gateway.json",
                "--from-file=pg_service.conf=" + settings + "/web.conf")
        values = settings + "/values.json"
        write(kube2, values, {"managedWarmGateway": gateway_values})
        run_on(kube2, tools["helm"], "--kubeconfig", "/etc/rancher/k3s/k3s.yaml", "--namespace", "hydra",
               "upgrade", "scheduled", tools["chart"], "--values", values)
        before_delivery = publication_gateway()
        check_publication(False)


if "publicationDirectory" in tools:
    with subtest("Reserve the exact issued order before delivery, with a separate journal writer"):
        assert receiver_pins == tools["publicationDirectory"]
        journal_profile = settings + "/shared-publication.json"
        journal_policy = route_local | {"deadlineMs": 60000, "postgres": service("managed"),
                                        "identity": replicas.publication_id, "directory": receiver_pins,
                                        "project": "demo", "jobset": "scheduled", "managedWarmQueue": read_history}
        write(kube1, journal_profile, journal_policy)
        run_on(kube1, tools["issuer"], "--reserve-publication", journal_profile, saved()["triggerId"], order)
        check_publication(False)


with subtest("Deliver once, collect both stores and recheck the exact receiving reference"):
    kube2.succeed("test ! -e " + quote(output))
    sender_args = [sender_file, order, ack]
    received = json.loads(run_on(kube1, tools["worker"], "--deliver-named", *sender_args))
    saved_ack = run_on(kube1, "cat", ack)
    assert json.loads(saved_ack)["order"] == issued and json.loads(saved_ack)["report"] == received
    assert run_on(kube1, "cat", ack + ".publication") == first_event
    assert received["reference"] != issued["source"]
    assert received["roots"] == issued["receipt"]["roots"] and received["closure"] == expected
    check_publication(True)
    for machine in (kube1, kube2):
        run_on(machine, nix_store, "--store", "local", "--gc")
        assert closure(machine) == expected
    assert root_link(kube1) == f"{source_pins}/{key}.root-0"
    assert root_link(kube2) == f"{receiver_pins}/received-{key}.root-0"
    again = json.loads(run_on(kube1, tools["worker"], "--check-named-delivery", *sender_args))
    assert again["reference"] == received["reference"] and again["closure"] == expected
    assert run_on(kube1, "cat", ack) == saved_ack
    check_publication(True)


if replicas is None:
    with subtest("A busy sender lock or missing receiver suppresses only the publication"):
        # Exercise the actual sender inode across the mounted volume.
        marker = settings + "/locked"
        coreutils = tools["coreutils"]
        start_on(kube1, "scheduled-lock", tools["flock"], "-xn", ack + ".lock",
                 "/bin/sh", "-c", f"{coreutils}/touch {marker} && exec {coreutils}/sleep infinity")
        kube1.wait_until_succeeds("test -e " + marker, timeout=timeout)
        check_publication(False)
        kube1.succeed("systemctl stop scheduled-lock")
        check_publication(True)
        kubectl("delete", "pod", "-l", "app=" + gateway, "--timeout=90s")
        assert publication_gateway() != before_delivery
        replay()
        check_publication(True)
        kube2.succeed("systemctl stop scheduled-receiver")
        check_publication(False)
        start_on(kube2, "cold-receiver", *trusted, tools["worker"], "--serve-named-receiver", listener_file, order)
        kube2.wait_for_open_port(route_local["port"], addr="127.0.0.1", timeout=timeout)
        check_publication(True)
        assert owner() == actor and held() == charge + "f" and grants("managed") == grants("ledger") == "1"
        assert admin("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "1"
