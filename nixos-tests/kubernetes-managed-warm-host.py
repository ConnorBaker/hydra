"""Check one managed host worker behind a selectorless Service over two invocations."""

import json
import re
import shlex

timeout = timedelta(seconds=75)
short = timedelta(seconds=10)
endpoint = settings["endpoint"]
name, port = str(endpoint["name"]), int(endpoint["port"])
stock = settings["stock"]
unit, state = stock["unit"], stock["directory"]
driver_unit = "managed-warm-client.service"


def write(guest, path, data):
    guest.succeed("umask 077 && " + shlex.join(["printf", "%s", json.dumps(data)]) + " > " + quote(path))


def topology():
    def get(kind):
        return json.loads(control.succeed("k3s kubectl -n hydra get " + kind + " -o json", timeout=short))

    service = get("service/" + name)
    (listener,) = service["spec"]["ports"]
    assert not service["spec"].get("selector") and listener["port"] == port
    assert listener["protocol"] == "TCP" and listener["targetPort"] == port
    address = service["spec"]["clusterIP"]
    assert address and address not in ("None", endpoint["address"])
    (slice_,) = get("endpointslices -l kubernetes.io/service-name=" + name)["items"]
    (target,) = slice_["endpoints"]
    assert slice_["metadata"]["name"] == name + "-host" and slice_["addressType"] == "IPv4"
    assert target["nodeName"] == endpoint["node"] and target["addresses"] == [endpoint["address"]]
    assert target["conditions"]["ready"] and "targetRef" not in target
    assert slice_["ports"] == [{"name": "grpc", "protocol": "TCP", "port": port, "appProtocol": "kubernetes.io/h2c"}]
    return service["metadata"]["uid"], address, slice_["metadata"]["uid"]


def verify_owner(actor):
    props = kube1.succeed(f"systemctl show {unit} -p InvocationID -p MainPID -p ActiveState", timeout=short)
    info = dict(line.split("=", 1) for line in props.splitlines())
    pid = info["MainPID"]
    assert info["ActiveState"] == "active" and int(pid) > 0 and re.fullmatch("[0-9a-f]{32}", info["InvocationID"])
    (line,) = kube1.succeed(f"{settings['ss']} -H -4 -lntp 'sport = :{port}'", timeout=short).splitlines()
    assert line.split()[3] == f"0.0.0.0:{port}" and re.findall(r"pid=(\d+),", line) == [pid], line
    assert info["InvocationID"] == actor


def probe(config, who, expected):
    path = "/run/check-builder.json"
    write(peer, path, {"history": config["wireHistory"], "scope": config["scope"],
                        "host": address, "port": port, "claimant": who, "timeoutMs": 3000})
    check = shlex.join([settings["worker"], "--check-route", path])
    if expected:
        peer.wait_until_succeeds(check, timeout=timedelta(seconds=25))
    status, text = peer.execute(check, timeout=short)
    assert status == int(not expected) and json.loads(text) == {"claimant": who, "responded": expected}, text


def await_client(condition):
    kube1.wait_until_succeeds(f"{condition} || systemctl is-failed --quiet {driver_unit}", timeout=timedelta(seconds=120))
    kube1.succeed(condition, timeout=short)


def checkpoint(phase, original=None):
    flag = f"{state}/{phase}"
    await_client(f"test -s {flag}.ready")
    path, destination, actor = kube1.succeed(f"cat {flag}.ready").splitlines()
    assert path == f"{state}/worker.json" and destination == address
    config = json.loads(kube1.succeed("cat " + quote(path)))
    assert config["postgres"] == {"service": "fixture", "serviceFile": stock["profile"]}
    assert config["directory"] == f"{state}/execution" and config["port"] == port and config["host"] == "0.0.0.0"
    if original is not None:
        assert config == original[0] and (actor == original[1]) == (phase == "drain")
    verify_owner(actor)
    assert topology() == initial
    probe(config, str(config["claimant"]), True)
    probe(config, str(int(config["claimant"]) + 1), False)
    verify_owner(actor)
    kube1.succeed(f"touch {flag}.checked")
    await_client(f"test -s {flag}.observed")
    revision = {"register": 1, "drain": 2, "replace": 3}[phase]
    assert kube1.succeed(f"cat {flag}.observed").strip() == f"{revision} {actor}"
    return config, actor


with subtest("Route the stock client through a single Helm host Service"):
    install_backend(control, timeout)
    initial = topology()
    address = initial[1]
    if lose_writer is None:
        kube1.wait_for_unit("postgresql-setup.service", timeout=timeout)
    kube1.succeed("systemctl start " + settings["prepareUnit"], timeout=timeout)
    drv = kube1.succeed(shlex.join([settings["instantiate"], "--store", "local", settings["job"]])).strip()
    output = kube1.succeed(shlex.join([str(stock["nixStore"]), "--store", "local", "-q", "--outputs", drv])).strip()
    config_path = f"{state}/stock.json"
    write(kube1, config_path, stock | {"connectHost": address, "derivation": drv, "output": output})
    kube1.succeed(shlex.join(["systemd-run", "--unit", driver_unit, "--remain-after-exit", "--property=Type=exec",
                              "--setenv=PATH=" + settings["clientPath"], *shlex.split(settings["driver"]),
                              "stock", config_path]), timeout=short)

try:
    with subtest("Check the serving instance before registration and closed-gate Start"):
        first = checkpoint("register")
    if lose_writer is not None:
        with subtest("Recover the exact consumed Start after losing the synchronous writer host"):
            lose_writer(*first)
    with subtest("After admitted execution and settlement drain the original instance"):
        checkpoint("drain", first)
    with subtest("Register its successor at the same address and replay the original completion"):
        checkpoint("replace", first)
        await_client(f"test \"$(systemctl show -p SubState --value {driver_unit})\" = exited")
        result = kube1.succeed(f"systemctl show {driver_unit} -p Result -p ExecMainCode -p ExecMainStatus")
        assert set(result.splitlines()) == {"Result=success", "ExecMainCode=1", "ExecMainStatus=0"}, result
        driver_log = kube1.succeed(f"journalctl --sync && journalctl -q -o cat --no-pager -u {driver_unit}")
        completed = "Stock Nix and systemd completed one managed warm occurrence and replayed it after replacement"
        assert driver_log.splitlines().count(completed) == 1, driver_log
        assert topology() == initial
        kube1.wait_for_closed_port(port, timeout=timeout)
        probe(first[0], str(first[0]["claimant"]), False)
finally:
    print(kube1.succeed(f"journalctl --no-pager -u {driver_unit} -u {unit} -n 80"))
