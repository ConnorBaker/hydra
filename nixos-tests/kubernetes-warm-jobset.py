# The first two forms evaluate the same expression on separate hosts.
# Only the baseline worker receives the third derivation.
labels = ("job", "job", "fresh")
sources = [source_for(tools["jobs"])] * 2 + [source_for(tools["freshJobs"])]
profiles = ("jobs", "jobs", "fresh")
primary, standby = hosts
journals = (primary, standby, primary)
route_index = (0, 1, 0)


def start_evaluator(guest, address):
    number = tools["evaluatorPort"]
    endpoint = f"{address}:{number}"
    socket_filter = quote(f"sport = :{number}")
    short = timedelta(seconds=5)
    probe = shlex.join([tools["health"], f"-addr={endpoint}", "-connect-timeout=2s", "-rpc-timeout=2s"])

    def owner():
        props = guest.succeed("systemctl show scheduled-evaluator -p MainPID -p ActiveState", timeout=short)
        unit = dict(line.split("=", 1) for line in props.splitlines())
        assert unit["ActiveState"] == "active" and int(unit["MainPID"]) > 0, unit
        return unit["MainPID"]

    try:
        low, high = map(int, guest.succeed("cat /proc/sys/net/ipv4/ip_local_port_range", timeout=short).split())
        reserved = guest.succeed("cat /proc/sys/net/ipv4/ip_local_reserved_ports", timeout=short).strip()
        assert number < low <= high and str(number) in reserved.split(","), (endpoint, low, high, reserved)
        guest.succeed("systemctl start scheduled-evaluator", timeout=timedelta(seconds=30))
        pid = owner()
        last = "no listener"
        deadline = monotonic() + 30
        while monotonic() < deadline:
            assert owner() == pid
            listeners = guest.succeed(f"{tools['ss']} -H -4 -lntp {socket_filter}", timeout=short).splitlines()
            if listeners:
                listener, = listeners
                assert listener.split()[3] == f"0.0.0.0:{number}", listener
                assert re.findall(r"pid=(\d+),", listener) == [pid], listener
                status, last = queue_host.execute(probe, timeout=short)
                if status == 0:
                    assert owner() == pid
                    print(f"scheduled-evaluator PID {pid} owns the healthy listener at {endpoint}")
                    return
            sleep(0.5)
        raise AssertionError(f"evaluator unavailable at {endpoint}: {last}")
    except Exception:
        for command in (f"{tools['ss']} -H -antp {socket_filter}",
                        "journalctl -b --no-pager -n 20 -u scheduled-evaluator"):
            print(guest.execute(command, timeout=short))
        raise


def provision(guest, address):
    path = f"{directory}/evaluator.json"
    settings = {"journal": f"{directory}/reports.sqlite", "iets": tools["iets"], "sqlite": tools["sqlite"],
                "profiles": [sources[0] | {"key": "jobs"}, sources[2] | {"key": "fresh"}]}

    def write():
        guest.succeed("umask 077; " + shlex.join(["printf", "%s", json.dumps(settings)]) + " > " + path)

    guest.succeed(f"install -d -m 0700 {directory} && mkfifo -m 0666 {gates}/job")
    write()
    authority = guest.succeed(shlex.join([tools["evaluator"], "--provision-journal", path])).strip()
    settings["prelaunchAuthority"] = authority
    write()
    start_evaluator(guest, address)
    inventory(guest)
    return {"authority": authority, "host": address, "port": tools["evaluatorPort"]}


with subtest("Connect both journals and the two worker Services to the browser and scheduler"):
    addresses = ([tools["nodeAddresses"][node] for node in worker_nodes] if "nodeAddresses" in tools
                 else [tools["agentA"], tools["agentB"]])
    evaluators = [provision(guest, ip) for guest, ip in zip(hosts, addresses, strict=True)]
    assert evaluators[0]["authority"] != evaluators[1]["authority"]
    primary.succeed(f"mkfifo {gate} && mkfifo -m 0666 {gates}/fresh")
    standby.succeed(f"""printf '%s\\n' '"release"' > {gate}""")
    offers, choices = connect()
    if enroll_directory is not None:
        enroll_directory()


def open_first():
    assert journal(0, attempt) == "1|0|1|1"
    assert evaluation(0) == "17|7|0|eval|1|1|pending"


with subtest("A gets a grant from its own positive report before the first evaluation seals"):
    first = submit("first")
    drv, output = materialize(0)
    grant(0)
    for agent in hosts:
        for path in (drv, output):
            code, _ = agent.execute(f"grep -Fx {quote(path)} /run/before /run/paths")
            assert code == 1, path
    assert missing(primary, drv, output) == {output}
    open_first()


with subtest("A single named authority outage leaves the first grant held and unclaimed"):
    check_routes()
    authority_port = tools["authorityPort"]
    authority_file = "/run/authority-0.json"
    saved = queue_host.succeed("cat " + authority_file)
    assert all(json.loads(saved)[key] == value for key, value in pins.items())
    before = snapshot()
    queue_host.succeed("systemctl stop authority-0.service")
    queue_host.wait_for_closed_port(authority_port, timeout=timeout)
    queue_host.wait_for_open_port(port, addr=services[0], timeout=timeout)
    command = shlex.join([tools["scheduler"], "execute-realizations", queue_file, "--once"])
    code, error = queue_host.execute(command + " 2>&1", timeout=timeout)
    anchor = f"{2**63}:0:{placements[0][0]['operation']}"
    failure = f"hydra-scheduler: held realization {anchor}: unconfirmed realization worker command"
    assert code != 0 and failure in error.splitlines(), error
    check_routes()
    assert snapshot() == before
    expect(0, "pending|1|")
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "0"
    assert missing(primary, drv, output) == {output}
    primary.succeed(f"test ! -s {gates}/started")
    open_first()


with subtest("The same Pod retries the saved grant after the authority reopens the same SQLite ledger"):
    assert queue_host.succeed("cat " + authority_file) == saved
    queue_host.succeed(shlex.join(["systemd-run", "--unit=authority-0-recovered", tools["authority"],
                              "--serve-named-authority", authority_file, f"0.0.0.0:{authority_port}"]))
    queue_host.wait_for_open_port(authority_port, timeout=timeout)
    assert json.loads(queue_host.succeed(shlex.join([tools["scheduler"], "named-pins", queue_file]))) == pins
    assert snapshot() == before
    check_routes()
    launch(0)
    check_routes()
    assert primary.succeed(f"cat {gates}/started") == "job\n"
    pending = json.loads(queue_host.succeed(curl("first", "-H", "Accept: application/json")))["latest"]
    assert pending["id"] == 1 and pending["evaluation"]["status"] == "pending"
    early, = pending["builds"]
    assert early["derivationPath"] == drv and early["selection"] == selection
    assert early["status"] == "pending" and "claimed launch permission" in early["message"]
    assert early["reportedPath"] is None and early["outputPath"] is None and early["worker"] is None
    open_first()
    assert missing(standby, drv, output) == {drv, output}
    standby.succeed(f"test ! -e {quote(drv)} && test ! -e {quote(output)} && test ! -s {gates}/started")
    assert cold()


if recover_queue is not None:
    recover_queue(first, output)


directory_recovery = None
if lose_writer is not None:
    with subtest("Recover the enrolled routes after losing the directory writer while A is charged"):
        directory_recovery = lose_writer()


with subtest("A remains occupied while the second evaluation supplies the same derivation to B"):
    second = submit("second")
    assert second != first
    assert materialize(1) == (drv, output)
    if enroll_standby is not None:
        assert directory_recovery is not None
        enroll_standby(directory_recovery)
    grant(1)
    expect(0, "pending|1|claimed")
    assert cold() and identity(0) == baseline
    assert missing(primary, drv, output) == missing(standby, drv, output) == {output}
    assert missing(queue_host, drv, output) == {drv, output}


def unit_identity(name="warm-consumer"):
    props = queue_host.succeed(f"systemctl show {name}.service -p ActiveState -p MainPID -p InvocationID -p NRestarts")
    unit = dict(line.split("=", 1) for line in props.splitlines())
    assert unit["ActiveState"] == "active" and unit["NRestarts"] == "0", unit
    assert int(unit["MainPID"]) > 0 and unit["InvocationID"], unit
    return unit["MainPID"], unit["InvocationID"]


def standby_endpoints():
    service = get("service/" + names[1])
    assert service["metadata"]["uid"] == service_ids[1] and service["spec"]["clusterIP"] == services[1]
    assert [entry["port"] for entry in service["spec"]["ports"]] == [port]
    slices = get("endpointslices", "-l", "kubernetes.io/service-name=" + names[1])
    return [e["targetRef"]["uid"] if e["conditions"].get("ready") else None
            for s in slices["items"] for e in (s.get("endpoints") or [])]


with subtest("The continuous consumer retries the same grant through B's cold Service"):
    # Hold the scaler back until the continuous consumer revisits this exact assignment.
    assert not standby_endpoints()
    assert json.loads(queue_host.succeed("cat " + queue_file))["realizationWorkers"] == routes
    queue_host.succeed(shlex.join(["systemd-run", "--unit=warm-consumer", "--service-type=exec",
                             tools["scheduler"], "execute-realizations", queue_file]))
    consumer = unit_identity()
    anchor = f"{2**63 + 1}:0:{placements[1][1]['operation']}"
    failure = f"hydra-scheduler: held realization {anchor}: unconfirmed realization worker command"

    def retried():
        events = queue_host.succeed("journalctl -b --no-pager -o cat _SYSTEMD_INVOCATION_ID=" + consumer[1])
        return events.splitlines().count(failure) >= 2

    until(retried)
    assert cold() and not standby_endpoints() and unit_identity() == consumer
    expect(0, "pending|1|claimed")
    expect(1, "pending|1|")
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "1"
    standby.succeed(f"test ! -s {gates}/started")


def check_unclaimed():
    assert unit_identity() == consumer and identity(0) == baseline
    open_first()
    expect(0, "pending|1|claimed")
    expect(1, "pending|1|")
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "1"
    assert sql("SELECT count(*) FROM hydra_resource_reserved_grants") == "4"
    assert missing(standby, drv, output) == {output}
    standby.succeed(f"test ! -s {gates}/started")


with subtest("Replace the admitted standby before it can claim the second browser grant"):
    # Pause only the driver. A worker needs its authority even at startup.
    # Leave any in-flight SQLite subprocess free to finish its transaction.
    queue_host.succeed(f"kill -STOP {consumer[0]}")
    queue_host.wait_until_succeeds(f"grep -Eq '^State:[[:space:]]+T' /proc/{consumer[0]}/status", timeout=timeout)
    queue_host.succeed(shlex.join(["systemd-run", "--unit=scaler", *scaler]))
    until(lambda: ready(1))
    original = identity(1)
    until(lambda: standby_endpoints() == [original[0]])
    queue_host.succeed("systemctl stop scaler")
    check_unclaimed()
    (old,) = pods(1)
    assert old["metadata"]["uid"] == original[0]
    queue_host.succeed(shlex.join(["k3s", "kubectl", "-n", "hydra", "delete", "pod",
                              old["metadata"]["name"], "--timeout=90s"]), timeout=timeout)
    until(lambda: ready_pod(1) is not None)
    elastic = pod_identity(1)
    assert original[0] != elastic[0] and original[1] != elastic[1]
    until(lambda: standby_endpoints() == [elastic[0]])
    assert admitted_uid(1) == original[0].encode() and not ready(1)
    check_unclaimed()


with subtest("A Ready replacement cannot start the held grant until the scaler admits its UID"):
    queue_host.wait_for_open_port(port, addr=services[1], timeout=timeout)
    # Require an application refusal. The consumer's transport diagnostics
    # alone cannot distinguish a closed gate from an unavailable authority.
    held = {
        "request": str(2**63 + 1), "generation": "0", "operation": placements[1][1]["operation"],
        "claimant": claimants[1], "assignment": "0",
        "profile": sql("SELECT CAST(descriptor AS TEXT) FROM hydra_resource_reserved_grants "
                       f"WHERE request_id='{2**63 + 1}' AND generation='0'"),
    }
    for operation, expected_result in (("BIND", "BOUND"), ("START", "UNAVAILABLE")):
        request = {"dispatch": held, "operation": operation, "reservationScope": pins["scope"]}
        reply = json.loads(queue_host.succeed(shlex.join([
            tools["grpcurl"], "-plaintext", "-connect-timeout", "5", "-max-time", "30",
            "-import-path", tools["authorityProto"], "-proto", "authority.proto",
            "-d", json.dumps(request), f"{services[1]}:{port}", "hydra.worker.v1.RealizationWorker/Control",
        ]), timeout=timeout))
        assert reply == request | {"result": expected_result}, reply
    assert admitted_uid(1) == original[0].encode() and standby_endpoints() == [elastic[0]]
    check_unclaimed()

    queue_host.succeed(f"kill -CONT {consumer[0]}")
    rejected = f"hydra-scheduler: held realization {anchor}: realization unavailable or without an accepted decision"

    def revisited():
        events = queue_host.succeed("journalctl -b --no-pager -o cat _SYSTEMD_INVOCATION_ID=" + consumer[1])
        return rejected in events.splitlines()

    until(revisited)
    check_unclaimed()
    queue_host.succeed(shlex.join(["systemd-run", "--unit=scaler-replacement", *scaler]))
    until(lambda: ready(1))
    assert identity(1) == elastic and standby_endpoints() == [elastic[0]]
    standby.wait_until_succeeds(f"grep -Fx job {gates}/started", timeout=timeout)
    expect(1, "pending|1|claimed")
    assert unit_identity() == consumer
    open_first()
    expect(0, "pending|1|claimed")
    assert identity(0) == baseline and identity(1) == elastic


with subtest("A settles while B remains charged after both journals seal"):
    primary.succeed(f"""printf '%s\\n' '"release"' > {gate}""", timeout=timeout)

    def sealed():
        once("execute-evaluations")
        return all(evaluation(i).endswith("|0|succeeded") for i in range(2))

    until(sealed)
    for idx in range(2):
        assert journal(idx, attempt) == f"{idx+1}|0|1|0"

    # The continuous consumer is the only realization driver through settlement.
    def finish(index):
        agent = hosts[index]
        agent.succeed(f"printf 'release\\n' > {gates}/job", timeout=timeout)
        until(lambda: state(index).endswith("|succeeded|0|retired-claimed"))
        expect(index, "succeeded|0|retired-claimed")
        agent.succeed(shlex.join([tools["nixStore"], "--store", "daemon", "--verify-path", output]))
        assert agent.succeed("cat " + quote(output)) == "job\n"

    finish(0)
    assert missing(standby, drv, output) == {output}
    expect(1, "pending|1|claimed")
    result(0, drv, output)


def fleet_epoch():
    rows = sql("SELECT claimant,epoch FROM hydra_resource_worker_scaler ORDER BY claimant").splitlines()
    epoch = int(rows[0].split("|")[1])
    assert epoch > 0 and rows == [f"{key}|{epoch}" for key in ("", *claimants)], rows
    return epoch


def standby_actions(invocation):
    events = queue_host.succeed("journalctl -b --no-pager -o cat _SYSTEMD_INVOCATION_ID=" + invocation)
    rows = [json.loads(line) for line in events.splitlines() if line.startswith("{")]
    return [row["action"] for row in rows if row["name"] == names[1] and row["claimant"] == claimants[1]]


with subtest("A new scaler keeps the same claimed standby running beyond idle grace"):
    previous_epoch = fleet_epoch()
    previous = unit_identity("scaler-replacement")
    charged = snapshot()
    queue_host.succeed(f"kill -KILL {previous[0]}")
    queue_host.wait_until_succeeds("systemctl is-failed --quiet scaler-replacement", timeout=timeout)
    assert fleet_epoch() == previous_epoch and snapshot() == charged
    queue_host.succeed(shlex.join(["systemd-run", "--unit=scaler-recovered", "--service-type=exec", *scaler]))
    recovered = unit_identity("scaler-recovered")
    assert recovered[1] != previous[1]
    until(lambda: "running" in standby_actions(recovered[1]))
    assert fleet_epoch() == previous_epoch + 1
    # Require a successful reconciliation after a full grace interval.
    # Neither the scaler PID nor an old log message implies continued demand.
    queue_host.succeed(f"sleep {grace}", timeout=timeout)
    turns = len(standby_actions(recovered[1]))
    until(lambda: "running" in standby_actions(recovered[1])[turns:])
    assert set(standby_actions(recovered[1])) == {"running"}
    assert unit_identity("scaler-recovered") == recovered and unit_identity() == consumer
    assert identity(0) == baseline and identity(1) == elastic
    assert standby_endpoints() == [elastic[0]]
    assert snapshot() == charged
    expect(1, "pending|1|claimed")
    assert missing(standby, drv, output) == {output}


with subtest("The same consumer settles B before the new scaler contracts it"):
    before_release = float(queue_host.succeed("cat /proc/uptime").split()[0])
    finish(1)
    assert unit_identity() == consumer
    queue_host.succeed("systemctl stop warm-consumer.service")
    result(1, drv, output)
    assert identity(0) == baseline and identity(1) == elastic
    assert missing(queue_host, drv, output) == {drv, output}
    assert sql("SELECT count(*),sum(slot_held) FROM hydra_resource_reserved_grants") == "4|0"
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "2"


with subtest("Replay preserves both runs after B contracts, leaving its reported path visible"):
    settled_history = snapshot()
    replay(first, second, before_release)
    assert snapshot() == settled_history
    actions = standby_actions(recovered[1])
    assert "waiting" in actions and actions.count("scaledDown") == 1, actions
    assert actions.index("waiting") < actions.index("scaledDown")
    assert unit_identity("scaler-recovered") == recovered and fleet_epoch() == previous_epoch + 1
    result(1, drv, output, available=False)
    result(0, drv, output)
    check_routes()
    for agent in hosts:
        assert not missing(agent, drv, output)
        assert agent.succeed(f"cat {gates}/started") == "job\n"


with subtest("A fresh browser request builds on A after the standby contracts"):
    third = submit("third")
    assert third not in (first, second)
    fresh_drv, fresh_output = materialize(2)
    assert fresh_drv != drv and fresh_output != output
    assert missing(primary, fresh_drv, fresh_output) == {fresh_output}
    assert missing(standby, fresh_drv, fresh_output) == {fresh_drv, fresh_output}

    def fresh_sealed():
        once("execute-evaluations")
        return evaluation(2) == "17|7|0|eval|1|0|succeeded"

    until(fresh_sealed)
    grant(2)
    launch(2)
    release(2, fresh_output)
    result(2, fresh_drv, fresh_output)
    assert journal(0, attempt + " ORDER BY invocation") == "1|0|1|0\n3|0|1|0"
    assert journal(1, attempt) == "2|0|1|0"
    assert sql("SELECT count(*),sum(slot_held) FROM hydra_resource_reserved_grants") == "6|0"
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "3"
    replay(first, second, before_release, third)
    result(0, drv, output)
    result(1, drv, output, available=False)
    result(2, fresh_drv, fresh_output)
    assert primary.succeed(f"cat {gates}/started").splitlines() == ["job", "fresh"]
    assert standby.succeed(f"cat {gates}/started").splitlines() == ["job"]
    check_routes()
