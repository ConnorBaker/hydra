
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


def serve_sender():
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
    return archive_uid, archive_pins
