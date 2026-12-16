
# Continue the local-volume drill. Keep the sender's protected pair on kube1.
# Trust the test's node and pod network locally. Only the selected gateway pod
# may use kube2's two RPC listeners. The cross-node hop has its own TLS pins.
import csv

archive_dir = "/run/scheduled-archive"
archive_file = archive_dir + "/archive.json"
stats = archive_dir + "/stats.sock"


def active_id(machine, service):
    uid = machine.succeed(f"systemctl is-active --quiet {service} && systemctl show -P InvocationID {service}")
    assert len(uid.strip()) == 32
    return uid


def serve_archive(name):
    start_on(kube1, name, tools["archive"], archive_file)
    kube1.wait_for_open_port(18085, addr="127.0.0.1", timeout=timeout)
    return active_id(kube1, name)


def rpc_bridge(machine, listeners):
    config = archive_dir + "/bridge.cfg"
    write(machine, config, f"""global
    nbthread 1
    maxconn 64
    stats socket {stats} mode 600 level user
    ssl-default-bind-options ssl-min-ver TLSv1.3
    ssl-default-server-options ssl-min-ver TLSv1.3
defaults
    mode tcp
    retries 0
    timeout connect 3s
    timeout client 30s
    timeout server 30s
""" + listeners)
    start_on(machine, "archive-bridge", tools["haproxy"], "-db", "-f", config)
    machine.wait_until_succeeds("test -S " + stats, timeout=timeout)


def rpc_counts():
    command = shlex.join([tools["web"]["socat"], "-", "UNIX-CONNECT:" + stats])
    rows = kube2.succeed("printf 'show stat\\n' | " + command).removeprefix("# ")
    routes = {row["pxname"]: row for row in csv.DictReader(rows.splitlines()) if row["svname"] == "FRONTEND"}
    return int(routes["archive"]["bout"]), int(routes["receiver"]["stot"])


with subtest("Retire the delivery links and serve only the original sender's protected publication over RPC"):
    local_uid = publication_gateway()
    confirmed, = observe()["builds"]
    assert confirmed["publication"]["retained"] and confirmed["publication"]["destination"] == receiver
    service_uid = get("service/" + gateway)["metadata"]["uid"]
    receiver_uid = active_id(kube2, "cold-receiver")
    handle = json.loads(received["reference"])
    assert handle["key"] == "received-" + key and handle["directory"] == receiver_pins
    assert handle["destination"] == "received:" + issued["source"]
    binding_path = receiver_pins + "/" + handle["key"] + ".json"
    binding = run_on(kube2, "cat", binding_path)
    assert all(json.loads(binding)[field] == value for field, value in handle.items())
    kube1.succeed("systemctl stop scheduled-observer scheduled-channel")
    kube2.succeed("systemctl stop scheduled-channel receiving-store")
    unavailable, = observe()["builds"]
    assert unavailable["publication"] is None
    assert unavailable | {"publication": confirmed["publication"], "message": confirmed["message"]} == confirmed

    for machine, peer, name in ((kube1, kube2, "archive"), (kube2, kube1, "reader")):
        machine.succeed(f"install -d -m 0700 {archive_dir} && cd {archive_dir} && umask 077 && "
                        f"{tools['openssl']} req -new -x509 -newkey rsa:2048 -nodes -days 1 "
                        f"-subj /CN={name} -addext subjectAltName=DNS:{name} "
                        "-keyout key -out cert && cat cert key > identity.pem")
        peer.succeed("install -d -m 0700 " + archive_dir)
        write(peer, archive_dir + "/peer.pem", run_on(machine, "cat", archive_dir + "/cert"))
    selection = json.loads(first_event)["request"]["selection"]
    assert selection["trigger"] == saved()["triggerId"] and selection["invocation"] == str(invocation)
    write(kube1, archive_file, {"receiver": receiver, "port": 18085, "maxBytes": route_local["maxBytes"],
                                "acknowledgements": [{"path": ack, "selection": selection}]})
    archive_uid = serve_archive("sender-archive")
    archive_pins = f"ssl crt {archive_dir}/identity.pem ca-file {archive_dir}/peer.pem verify required alpn hydra-archive"
    rpc_bridge(kube1, f"""listen archive
    bind {worker_ip}:18084 {archive_pins}
    tcp-request content reject unless {{ ssl_c_s_dn(CN) -m str reader }} {{ ssl_fc_alpn -m str hydra-archive }}
    server source 127.0.0.1:18085
""")


with subtest("Move the Helm gateway to kube2 without the claim or a sender path"):
    bridge, = json.loads(kube2.succeed("ip -4 -j address show cni0"))
    address, = [entry["local"] for entry in bridge["addr_info"] if entry["family"] == "inet"]
    publication = route_local | {"host": address, "port": 18086, "deadlineMs": 10000,
                                 "archive": {"host": address, "port": 18087, "maxBytes": route_local["maxBytes"]}}
    config = {"jobsets": [job], "remote": remote | {"namedPublication": publication}}
    write(kube2, settings + "/gateway.json", config)
    values_archive = tools["web"] | {"secret": "scheduled-archive"}
    kubectl("create", "secret", "generic", values_archive["secret"], "--from-file=" + settings + "/gateway.json",
            "--from-file=pg_service.conf=" + settings + "/web.conf")
    write(kube2, values, {"managedWarmGateway": values_archive})
    run_on(kube2, tools["helm"], "--kubeconfig", "/etc/rancher/k3s/k3s.yaml", "--namespace", "hydra",
           "upgrade", "scheduled", tools["chart"], "--reset-values", "--values", values)
    gateway_uid = ready_gateway()
    assert gateway_uid != local_uid
    pod, = get("pods", "-l", "app=" + gateway)["items"]
    assert pod["metadata"]["uid"] == gateway_uid
    volume, = pod["spec"]["volumes"]
    assert volume["secret"]["secretName"] == values_archive["secret"]
    fetch = ("exec", pod["metadata"]["name"], "-c", "gateway", "--", tools["curl"], "-fsS")
    assert json.loads(kubectl(*fetch, "file:///run/hydra/gateway.json")) == config
    assert mount not in kubectl(*fetch, "file:///proc/self/mountinfo")
    kube2.succeed(f"test ! -e {ack_dir} && test ! -e {mount}")
    pod_ip = pod["status"]["podIP"]
    rpc_bridge(kube2, f"""listen archive
    bind {address}:18087
    tcp-request connection reject unless {{ src {pod_ip} }}
    server sender {worker_ip}:18084 {archive_pins} verifyhost archive
listen receiver
    bind {address}:18086
    tcp-request connection reject unless {{ src {pod_ip} }}
    server local 127.0.0.1:{route_local["port"]}
""")
    kube2.wait_until_succeeds(shlex.join([tools["curl"], "-fsS", "--max-time", "10", url]), timeout=timeout)
    replay()


def archived(available, *, receiver_down=False):
    before, attempts = rpc_counts()
    run = observe()
    assert run["status"] == "succeeded" and run["builds"] == [confirmed if available else unavailable]
    # A transport error can also return bytes. Only an attributed archive
    # response permits a new call to the receiver, even if that call fails.
    after, calls = rpc_counts()
    if available or receiver_down:
        assert after > before and calls > attempts
    else:
        assert calls == attempts
    assert trigger_row() == original and child() == receipt and owner() == actor
    assert run_on(kube1, "cat", ack) == saved_ack and run_on(kube1, "cat", ack + ".publication") == first_event
    assert run_on(kube2, "cat", binding_path) == binding
    assert root_link(kube2) == f"{receiver_pins}/received-{key}.root-0" and closure(kube2) == expected
    service = get("service/" + gateway)
    assert service["metadata"]["uid"] == service_uid and service["spec"]["clusterIP"] == web_ip
    assert ready_gateway() == gateway_uid


with subtest("Reading the sender archive still requires the original acknowledgement lock"):
    archived(True)
    marker = settings + "/archive-locked"
    start_on(kube1, "archive-lock", tools["flock"], "-xn", ack + ".lock",
             "/bin/sh", "-c", f"{coreutils}/touch {marker} && exec {coreutils}/sleep infinity")
    kube1.wait_until_succeeds("test -e " + marker, timeout=timeout)
    archived(False)
    kube1.succeed("systemctl stop archive-lock")
    archived(True)


with subtest("Archive loss hides only publication while the original receiver remains up"):
    kube1.succeed("systemctl stop sender-archive")
    archived(False)
    assert active_id(kube2, "cold-receiver") == receiver_uid
    kube2.wait_for_open_port(route_local["port"], addr="127.0.0.1", timeout=timeout)
    new_archive = serve_archive("replacement-archive")
    assert new_archive != archive_uid
    archived(True)


with subtest("Receiver loss hides only publication despite a fresh reply from the archive"):
    kube2.succeed("systemctl stop cold-receiver")
    archived(False, receiver_down=True)
    assert active_id(kube1, "replacement-archive") == new_archive
    start_on(kube2, "replacement-receiver", *trusted, tools["worker"], "--serve-named-receiver", listener_file, order)
    kube2.wait_for_open_port(route_local["port"], addr="127.0.0.1", timeout=timeout)
    assert active_id(kube2, "replacement-receiver") != receiver_uid
    archived(True)
    replay()
    assert held() == charge + "f" and grants("managed") == grants("ledger") == "1"
    assert admin("managed", "SELECT count(*) FROM hydra_resource_reserved.launches") == "1"
