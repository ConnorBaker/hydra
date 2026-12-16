"""Check a trusted host registration independently of permission to execute."""

import json
import re
import shlex

start_kubernetes()
timeout = timedelta(seconds=75)
short = timedelta(seconds=10)
endpoint = settings["endpoint"]
name, port = str(endpoint["name"]), int(endpoint["port"])
unit, state = settings["unit"], settings["state"]
claimant = "19"
queue = f"{state}/queue.json"
ledger = f"{state}/ledger.sqlite"


def write(guest, path, data):
    guest.succeed("umask 077 && " + shlex.join(["printf", "%s", json.dumps(data)]) + " > " + quote(path))


def topology():
    def get(kind):
        return json.loads(kube2.succeed("k3s kubectl -n hydra get " + kind + " -o json", timeout=short))

    service = get("service/" + name)
    assert not service["spec"].get("selector") and service["spec"]["ports"][0]["port"] == port
    address = service["spec"]["clusterIP"]
    assert address and address not in ("None", endpoint["address"])
    (slice_,) = get("endpointslices -l kubernetes.io/service-name=" + name)["items"]
    (target,) = slice_["endpoints"]
    assert slice_["metadata"]["name"] == name + "-host" and slice_["addressType"] == "IPv4"
    assert target["nodeName"] == endpoint["node"] and target["addresses"] == [endpoint["address"]]
    assert target["conditions"]["ready"] and "targetRef" not in target
    assert slice_["ports"] == [{"name": "grpc", "protocol": "TCP", "port": port, "appProtocol": "kubernetes.io/h2c"}]
    return service["metadata"]["uid"], address, slice_["metadata"]["uid"]


def command(*args):
    return shlex.join([settings["scheduler"], "directory", queue, *args])


def directory(*args):
    return kube1.succeed(command(*args), timeout=short)


def current_pins():
    return json.loads(kube1.succeed(shlex.join([settings["scheduler"], "named-pins", queue]), timeout=short))


with subtest("Expose one static host route and provision the directory for its named queue"):
    install_backend(kube2, timeout)
    initial = topology()
    address = initial[1]
    kube1.wait_for_unit("postgresql.service", timeout=timeout)
    kube1.succeed(f"install -d -m 0700 {state}")
    pool = {"pool": "builders", "resourceLimits": [{"name": "host", "maximum": 1}]}
    base = pool | {"sqlite": settings["sqlite"], "ledger": ledger,
                   "registrations": f"{state}/registrations.sqlite", "evaluationScopes": []}
    write(kube1, queue, base)
    kube1.succeed(shlex.join([settings["scheduler"], "reconcile", queue, "--once"]), timeout=timeout)
    pins = current_pins()
    route = {"host": address, "port": port, "claimant": claimant, "timeoutMs": 3000}
    write(kube1, queue, base | {"realizationWorkers": [route], "executorDirectory": {"psql": settings["psql"]}})
    directory("provision")
    drv = kube1.succeed(shlex.join([settings["instantiate"], "--store", "local", settings["job"]])).strip()
    output = kube1.succeed(shlex.join([settings["nixStore"], "--store", "local", "-q", "--outputs", drv])).strip()
    write(kube1, f"{state}/worker.json", {
        "nix": settings["nix"], "nixStore": settings["nixStore"], "enableRouteCheck": True,
        "ledger": pool | {"backend": "named-sqlite", "executable": settings["sqlite"], "database": ledger,
                          "durableLaunches": True, "claimant": claimant},
        "managedNix": {"directory": f"{state}/execution", "systemdRun": settings["systemdRun"]},
        "profiles": [{"key": "fixture", "originStore": "local", "targetStore": "local",
                      "derivationPath": drv, "outputName": "out", "outputPath": output}],
    })


def observe(revision, instance=None, draining=False):
    role = ["realization", claimant]
    entry = None if instance is None else {"host": address, "port": port, "instance": instance, "draining": draining}
    actual = json.loads(directory("show", *role))
    assert actual == pins | {"role": role, "revision": str(revision), "entry": entry}, actual
    path = f"{state}/observed-{revision}.json"
    write(kube1, path, actual)
    return path


def owner():
    props = kube1.succeed(f"systemctl show {unit} -p InvocationID -p MainPID -p ActiveState", timeout=short)
    info = dict(line.split("=", 1) for line in props.splitlines())
    pid = info["MainPID"]
    assert info["ActiveState"] == "active" and int(pid) > 0 and re.fullmatch("[0-9a-f]{32}", info["InvocationID"])
    (line,) = kube1.succeed(f"{settings['ss']} -H -4 -lntp 'sport = :{port}'", timeout=short).splitlines()
    assert line.split()[3] == f"0.0.0.0:{port}" and re.findall(r"pid=(\d+),", line) == [pid], line
    return info["InvocationID"]


def probe(expected, who=claimant):
    path = "/run/check-builder.json"
    write(kube2, path, pins | route | {"claimant": who})
    check = shlex.join([settings["worker"], "--check-route", path])
    if expected:
        kube2.wait_until_succeeds(check, timeout=timeout)
    status, text = kube2.execute(check, timeout=short)
    assert status == int(not expected) and json.loads(text) == {"claimant": who, "responded": expected}, text


def start():
    kube1.succeed(f"systemctl start {unit}", timeout=timeout)
    kube1.wait_for_open_port(port, timeout=timeout)
    instance = owner()
    probe(True)
    probe(False, "20")
    assert topology() == initial and owner() == instance and current_pins() == pins
    scope = kube1.succeed(f"cat {state}/execution/boundary.json")
    binding = json.loads(kube1.succeed(f"cat {state}/execution/ledger.json"))
    assert binding == [scope, ["hydra_resource_reserved", pins["history"]]], binding
    return instance, scope


def ungranted():
    work = "hydra-realization:1:" + json.dumps({
        "profile": "fixture", "derivationPath": drv, "outputName": "out", "outputPath": output,
        "originStore": "local", "targetStore": "local", "storeDir": "/nix/store",
    }, separators=(",", ":"), sort_keys=True)
    descriptor = json.dumps({"demand": [{"name": "host", "units": 1}], "work": work}, separators=(",", ":"))
    dispatch = {"request": str(2**63), "generation": "0", "operation": "1", "assignment": "0",
                "claimant": claimant, "profile": descriptor}
    for operation in ("BIND", "START"):
        request = {"dispatch": dispatch, "operation": operation, "reservationScope": pins["scope"]}
        result = kube2.succeed(shlex.join([
            settings["grpcurl"], "-plaintext", "-max-time", "5", "-import-path", settings["proto"],
            "-proto", "control.proto", "-d", json.dumps(request), f"{address}:{port}",
            "hydra.worker.v1.RealizationWorker/Control",
        ]), timeout=short)
        assert json.loads(result) == request | {"result": "UNAVAILABLE"}, result
    query = "SELECT count(*) FROM hydra_resource_reserved_grants; SELECT count(*) FROM hydra_resource_worker_launches"
    counts = kube1.succeed(shlex.join([settings["sqlite"], "-readonly", ledger, query]), timeout=short)
    assert counts.splitlines() == ["0", "0"]
    kube1.fail("test -e " + quote(output))


with subtest("A reachable supervisor has neither a registration nor a launch permission"):
    first, boundary = start()
    empty = observe(0)
    ungranted()
    directory("register", empty, first, address, str(port))
    active = observe(1, first)
    ungranted()
    directory("drain", active)
    drained = observe(2, first, True)
    kube1.succeed(f"systemctl stop {unit}", timeout=timeout)
    kube1.wait_for_closed_port(port, timeout=timeout)
    assert topology() == initial
    probe(False)


with subtest("Replace the host supervisor on the retained boundary before explicit re-enrollment"):
    replacement, retained = start()
    assert replacement != first and retained == boundary
    observe(2, first, True)
    ungranted()
    stale = command("register", active, first, address, str(port))
    wrong = command("register", drained, replacement, endpoint["address"], str(port))
    assert "stale or inconsistent directory observation" in kube1.fail(stale + " 2>&1", timeout=short)
    assert "registration must match the configured executor role and address" in kube1.fail(wrong + " 2>&1",
                                                                                           timeout=short)
    observe(2, first, True)
    assert owner() == replacement
    directory("register", drained, replacement, address, str(port))
    kube1.succeed("systemctl restart postgresql.service", timeout=timeout)
    observe(3, replacement)
    assert owner() == replacement and topology() == initial
    probe(True)
    ungranted()
