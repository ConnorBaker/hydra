# Both agents evaluate the same expression in their own host daemon.
# By the second report, both workers have the derivation.
labels = ("job", "job")
sources = [source_for(tools["jobs"])] * 2
profiles = ("jobs", "jobs")
journals = hosts
route_index = (0, 1)


def provision(guest, address):
    path = f"{directory}/evaluator.json"
    settings = {"journal": f"{directory}/reports.sqlite", "iets": tools["iets"], "sqlite": tools["sqlite"],
                "profiles": [sources[0] | {"key": "jobs"}]}

    def write():
        guest.succeed("umask 077; " + shlex.join(["printf", "%s", json.dumps(settings)]) + " > " + path)

    guest.succeed(f"install -d -m 0700 {directory} && mkfifo -m 0666 {gates}/job")
    write()
    authority = guest.succeed(shlex.join([tools["evaluator"], "--provision-journal", path])).strip()
    settings["prelaunchAuthority"] = authority
    write()
    guest.succeed("systemctl start scheduled-evaluator")
    guest.wait_for_open_port(tools["evaluatorPort"], timeout=timeout)
    inventory(guest)
    return {"authority": authority, "host": address, "port": tools["evaluatorPort"]}


with subtest("Connect both journals and the two worker Services to the browser and scheduler"):
    evaluators = [provision(guest, ip) for guest, ip in zip(hosts, [tools["agentA"], tools["agentB"]])]
    assert evaluators[0]["authority"] != evaluators[1]["authority"]
    kube1.succeed("mkfifo " + gate)
    kube3.succeed(f"""printf '%s\\n' '"release"' > {gate}""")
    offers, choices = connect()


def open_first():
    assert journal(0, attempt) == "1|0|1|1"
    assert evaluation(0) == "17|7|0|eval|1|1|pending"


with subtest("A starts from its own positive report before the first evaluation seals"):
    first = submit("first")
    drv, output = materialize(0)
    grant(0)
    for agent in hosts:
        for path in (drv, output):
            code, _ = agent.execute(f"grep -Fx {quote(path)} /run/before /run/paths")
            assert code == 1, path
    assert missing(kube1, drv, output) == {output}
    open_first()
    launch(0)
    pending = json.loads(kube2.succeed(curl("first", "-H", "Accept: application/json")))["latest"]
    assert pending["id"] == 1 and pending["evaluation"]["status"] == "pending"
    early, = pending["builds"]
    assert early["derivationPath"] == drv and early["selection"] == selection
    assert early["status"] == "pending" and "claimed launch permission" in early["message"]
    assert early["reportedPath"] is None and early["outputPath"] is None and early["worker"] is None
    open_first()
    assert missing(kube3, drv, output) == {drv, output}
    kube3.succeed(f"test ! -e {quote(drv)} && test ! -e {quote(output)} && test ! -s {gates}/started")
    assert cold()


with subtest("A remains occupied while the second evaluation supplies the same derivation to B"):
    second = submit("second")
    assert second != first
    assert materialize(1) == (drv, output)
    grant(1)
    expect(0, "pending|1|claimed")
    assert cold() and identity(0) == baseline
    assert missing(kube1, drv, output) == missing(kube3, drv, output) == {output}
    assert missing(kube2, drv, output) == {drv, output}
    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler", *scaler]))
    until(lambda: ready(1))
    elastic = identity(1)
    expect(1, "pending|1|")
    kube3.succeed(f"test ! -s {gates}/started")
    launch(1)
    open_first()
    expect(0, "pending|1|claimed")
    assert identity(0) == baseline and identity(1) == elastic


with subtest("Both outputs become visible through their own workers before B contracts"):
    kube1.succeed(f"""printf '%s\\n' '"release"' > {gate}""", timeout=timeout)

    def sealed():
        once("execute-evaluations")
        return all(evaluation(i).endswith("|0|succeeded") for i in range(2))

    until(sealed)
    for idx in range(2):
        assert journal(idx, attempt) == f"{idx+1}|0|1|0"
    release(0, output)
    assert missing(kube3, drv, output) == {output}
    expect(1, "pending|1|claimed")
    result(0, drv, output)
    before_release = float(kube2.succeed("cat /proc/uptime").split()[0])
    release(1, output)
    result(1, drv, output)
    assert identity(0) == baseline and identity(1) == elastic
    assert missing(kube2, drv, output) == {drv, output}
    assert sql("SELECT count(*),sum(slot_held) FROM hydra_resource_reserved_grants") == "4|0"
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "2"


with subtest("Replay preserves both runs after B contracts, leaving its reported path visible"):
    replay(first, second, before_release)
    result(1, drv, output, available=False)
    result(0, drv, output)
    check_routes()
    for agent in hosts:
        assert not missing(agent, drv, output)
        assert agent.succeed(f"cat {gates}/started") == "job\n"
