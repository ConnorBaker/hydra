# Both agents evaluate the same expression in their own host daemon.
# By the second report, both workers have the derivation.
import re

jobs = ("first", "second")
labels = ("job", "job")
placements: list[list[dict]] = []
source = {"source": tools["jobs"],
          "evaluationArgs": ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"]}
selection = {"name": ["ci", "job"], "output": "out"}
directory = "/var/lib/hydra-evaluator"
gate = f"{directory}/release.nix"
origin = tools["origin"]


def journal(index, query):
    return hosts[index].succeed(shlex.join([
        tools["sqlite"], "-readonly", "-cmd", ".timeout 5000", f"{directory}/reports.sqlite", query,
    ])).strip()


def provision(guest, address):
    path = f"{directory}/evaluator.json"
    settings = {"journal": f"{directory}/reports.sqlite", "iets": tools["iets"], "sqlite": tools["sqlite"],
                "profiles": [source | {"key": "jobs"}]}

    def write():
        guest.succeed("umask 077; " + shlex.join(["printf", "%s", json.dumps(settings)]) + " > " + path)

    guest.succeed(f"install -d -m 0700 {directory} && mkfifo -m 0666 {gates}/job")
    write()
    authority = guest.succeed(shlex.join([tools["evaluator"], "--provision-journal", path])).strip()
    settings["prelaunchAuthority"] = authority
    write()
    guest.succeed("systemctl start scheduled-evaluator")
    guest.wait_for_open_port(tools["evaluatorPort"], timeout=timeout)
    inventory = shlex.join([tools["nix"], "--extra-experimental-features", "nix-command",
                            "--store", "daemon", "path-info", "--all"])
    guest.succeed(f"{inventory} > /run/before && grep -Fx {quote(tools['bash'])} /run/before && "
                  "printf '%s\\n' /nix/store/* > /run/paths", timeout=timeout)
    return {"authority": authority, "host": address, "port": tools["evaluatorPort"]}


def curl(name, *args):
    return shlex.join([tools["curl"], "-fsS", "--max-time", "10", f"{origin}/jobset/demo/{name}", *args])


def submit(name, token=None):
    url = f"{origin}/jobset/demo/{name}"
    if token is None:
        page = kube2.succeed(curl(name, "-H", "Accept: text/html"))
        form = re.search(r'<form method="post"\s+action="([^"]+)">(.*?)</form>', page, re.S)
        assert form is not None and form[1] == url
        field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})"', form[2])
        assert field is not None and 'type="submit"' in form[2] and "Evaluate jobset" in form[2], page
        token = field[1]
    post = curl(name, "-H", "Accept: text/html", "-H", f"Origin: {origin}", "--referer", url,
                "--data-urlencode", f"triggerId={token}", "-o", "/dev/null", "-w", "%{http_code} %{redirect_url}")
    assert kube2.succeed(post).strip() == f"303 {url}"
    row = sql("SELECT CAST(scope AS TEXT),CAST(trigger AS TEXT) FROM hydra_jobset_runs "
              f"WHERE invocation={jobs.index(name)+1}", registrations)
    assert row == f'["demo","{name}"]|{token}', row
    return token


with subtest("Connect both journals and the two worker Services to the browser and scheduler"):
    evaluators = [provision(guest, ip) for guest, ip in zip(hosts, [tools["agentA"], tools["agentB"]])]
    assert evaluators[0]["authority"] != evaluators[1]["authority"]
    kube1.succeed("mkfifo " + gate)
    kube3.succeed(f"""printf '%s\\n' '"release"' > {gate}""")
    offers = [{"authority": route["authority"], "worker": jobs[i], "claimant": str(7 + i),
               "operation": str(17 + i), "demand": [{"name": resource, "units": 1}]}
              for i, (route, resource) in enumerate(zip(evaluators, ("eval", "eval2")))]
    builds = [{"id": name, "worker": name, "claimant": claimants[i], "operation": str(73 + i),
               "profile": "builder", "targetStore": daemon, "demand": [{"name": name, "units": 1}]}
              for i, name in enumerate(names)]
    config("/run/gateway.json", {
        "tools": {"store": "daemon"},
        "jobsets": [source | {"project": "demo", "name": job, "selections": [selection]} for job in jobs],
        "remote": {
            "evaluator": evaluators[0] | {"iets": tools["iets"]},
            "retainedEvaluators": [evaluators[1] | {"iets": tools["iets"]}],
            "profiles": [{"project": "demo", "jobset": job, "profile": "jobs"} for job in jobs],
            "registry": {"backend": "sqlite", "database": registrations, "executable": tools["sqlite"]},
            "namedQueue": capacity | {"ledger": ledger, "evaluationPlacements": offers, "resultWorkers": routes},
        },
    })
    config(queue_file, queue | {
        "evaluators": [route | {"claimant": offer["claimant"], "trustDirectSuccess": True, "enablePrelaunch": True}
                       for route, offer in zip(evaluators, offers)],
        "materialization": {"reportPage": 1, "selections": [selection | {
            "authority": route["authority"], "profile": "jobs", "originStore": daemon,
            "storeDir": "/nix/store", "placements": builds[:i+1],
        } for i, route in enumerate(evaluators)]},
        "realizationWorkers": routes,
    })
    kube2.succeed("systemctl start scheduled-web")
    kube2.wait_until_succeeds(curl("first", "-H", "Accept: application/json"), timeout=timeout)
    assert json.loads(kube2.succeed(shlex.join([tools["scheduler"], "named-pins", queue_file]))) == pins
    assert sql("SELECT lower(hex(identity)) FROM hydra_queue_ledger_pin", registrations) == pins["scope"]


attempt = "SELECT invocation, number, next_ordinal, outcome IS NULL FROM hydra_eval_attempts"


def evaluation(index):
    return sql(f"""
        SELECT g.operation,g.claimant,g.assignment,CAST(c.resource AS TEXT),c.units,g.slot_held,r.state
        FROM hydra_resource_reserved_grants g JOIN hydra_resource_reserved_charges c
          USING(request_id,generation,operation)
        JOIN hydra_resource_reserved_requests r USING(request_id,generation)
        WHERE g.request_id='{index+1}' AND g.generation='0' AND r.winning_operation=g.operation
    """)


def open_first():
    assert journal(0, attempt) == "1|0|1|1"
    assert evaluation(0) == "17|7|0|eval|1|1|pending"


def materialize(index):
    invocation = index + 1
    once()
    expected = ("17|7|0|eval|1", "18|8|0|eval2|1")[index]
    assert evaluation(index) == expected + "|1|pending"

    def selected():
        once("execute-evaluations")
        return sql("SELECT count(*) FROM hydra_realization_intents", registrations) == str(invocation)

    until(selected)
    report = json.loads(journal(index, "SELECT CAST(report AS TEXT) FROM hydra_eval_reports"))
    drv = report["drvPath"]
    output = report["outputs"]["out"]
    assert report["attrPath"] == selection["name"] and report["outputs"] == {"out": output}
    binding = journal(index, "SELECT lower(hex(source)) FROM hydra_eval_attempts")
    admitted = json.loads(sql(f"SELECT CAST(binding AS TEXT) FROM hydra_jobset_runs WHERE invocation={invocation}",
                              registrations))
    assert admitted["evaluationPlacements"] == offers and admitted["producer"]["authority"] is None
    assert admitted["source"] == source["source"] and admitted["selections"] == [selection]
    assert admitted["arguments"] == [*source["evaluationArgs"], source["source"]]
    linked = admitted["producer"]
    assert binding == (b"\0hydra.jobset-operation.v1" + bytes(linked["operation"] + linked["journalSource"])).hex()
    intent = json.loads(sql(f"""
        SELECT CAST(evidence AS TEXT) FROM hydra_realization_intents WHERE request_id={index}
        AND invocation='{invocation}' AND attempt_number='0' AND ordinal='0'
        AND CAST(job_name AS TEXT)='["ci","job"]' AND CAST(selection AS TEXT)='out'
    """, registrations))
    assert intent["headlessReport"] == selection | {
        "authority": evaluators[index]["authority"], "invocation": str(invocation), "attempt": "0",
        "binding": binding, "operation": offers[index]["operation"], "assignment": "0", "ordinal": "0",
        "derivation": drv, "outputs": [["out", output]], "originStore": daemon,
    }
    for offer, chosen in zip(builds[:invocation], intent["placements"], strict=True):
        assert all(chosen[k] == offer[k] for k in ("id", "worker", "operation", "claimant", "demand"))
        assert chosen["descriptor"].startswith("hydra-realization:1:")
        assert json.loads(chosen["descriptor"].removeprefix("hydra-realization:1:")) == selector | {
            "profile": "builder", "derivationPath": drv, "outputName": "out", "outputPath": output,
        }
    placements.append(intent["placements"])
    once()
    expect(index, "pending|1|")
    return drv, output


def missing(guest):
    return set(guest.succeed(shlex.join([
        tools["nixStore"], "--store", "daemon", "--check-validity", "--print-invalid", "--", drv, output,
    ])).splitlines())


with subtest("A starts from its own positive report before the first evaluation seals"):
    first = submit("first")
    drv, output = materialize(0)
    for agent in hosts:
        for path in (drv, output):
            code, _ = agent.execute(f"grep -Fx {quote(path)} /run/before /run/paths")
            assert code == 1, path
    assert missing(kube1) == {output}
    open_first()
    launch(0)
    pending = json.loads(kube2.succeed(curl("first", "-H", "Accept: application/json")))["latest"]
    assert pending["id"] == 1 and pending["evaluation"]["status"] == "pending"
    early, = pending["builds"]
    assert early["derivationPath"] == drv and early["selection"] == selection
    assert early["status"] == "pending" and "claimed launch permission" in early["message"]
    assert early["reportedPath"] is None and early["outputPath"] is None and early["worker"] is None
    open_first()
    assert missing(kube3) == {drv, output}
    kube3.succeed(f"test ! -e {quote(drv)} && test ! -e {quote(output)} && test ! -s {gates}/started")
    assert cold()


with subtest("A remains occupied while the second evaluation supplies the same derivation to B"):
    second = submit("second")
    assert second != first
    assert materialize(1) == (drv, output)
    expect(0, "pending|1|claimed")
    assert cold() and identity(0) == baseline
    assert missing(kube1) == missing(kube3) == {output}
    assert missing(kube2) == {drv, output}
    kube2.succeed(shlex.join(["systemd-run", "--unit=scaler", *scaler]))
    until(lambda: ready(1))
    elastic = identity(1)
    expect(1, "pending|1|")
    kube3.succeed(f"test ! -s {gates}/started")
    launch(1)
    open_first()
    expect(0, "pending|1|claimed")
    assert identity(0) == baseline and identity(1) == elastic


def result(index, available=True):
    def observed():
        run = json.loads(kube2.succeed(curl(jobs[index], "-H", "Accept: application/json")))["latest"]
        assert run["id"] == index + 1, run
        if run["status"] == "pending":  # First sealed read starts asynchronous report accounting.
            return False
        assert run["status"] == "succeeded" and run["evaluation"]["status"] == "succeeded", run
        build, = run["builds"]
        assert build["status"] == "succeeded" and build["selection"] == selection, build
        assert build["derivationPath"] == drv and build["reportedPath"] == output, build
        assert build["publication"] is None
        if available and build["worker"] is None:
            assert not (index == 1 and cold()), "B contracted before its live result was observed"
            return False
        assert build["worker"] == ("claimant " + claimants[index] if available else None), build
        assert build["outputPath"] == (output if available else None), build
        html = kube2.succeed(curl(jobs[index], "-H", "Accept: text/html"))
        assert f"Run {index+1}</h3>" in html and output in html
        if available:
            return "claimant " + claimants[index] in html
        assert "Evaluator-reported path" in html and "claimant " not in html
        return True

    until(observed)


def snapshot():
    return [
        sql(".dump hydra_jobset_runs", registrations),
        sql(".dump hydra_realization_intents", registrations),
        *(sql(".dump hydra_resource_reserved_" + table) for table in ("requests", "grants", "charges")),
        sql(".dump hydra_resource_worker_launches"),
        *(journal(i, ".dump") for i in range(2)),
    ]


with subtest("Both outputs become visible through their own workers before B contracts"):
    kube1.succeed(f"""printf '%s\\n' '"release"' > {gate}""", timeout=timeout)

    def sealed():
        once("execute-evaluations")
        return all(evaluation(i).endswith("|0|succeeded") for i in range(2))

    until(sealed)
    for idx in range(2):
        assert journal(idx, attempt) == f"{idx+1}|0|1|0"
    release(0, output)
    assert missing(kube3) == {output}
    expect(1, "pending|1|claimed")
    result(0)
    before_release = float(kube2.succeed("cat /proc/uptime").split()[0])
    release(1, output)
    result(1)
    assert identity(0) == baseline and identity(1) == elastic
    assert missing(kube2) == {drv, output}
    assert sql("SELECT count(*),sum(slot_held) FROM hydra_resource_reserved_grants") == "4|0"
    assert sql("SELECT count(*) FROM hydra_resource_worker_launches") == "2"


with subtest("Replay preserves both runs after B contracts, leaving its reported path visible"):
    until(cold)
    assert float(kube2.succeed("cat /proc/uptime").split()[0]) - before_release >= grace - 0.1
    before = snapshot()
    submit("first", first)
    submit("second", second)
    for role in ("reconcile", "execute-evaluations", "execute-realizations"):
        once(role)
    assert snapshot() == before
    result(1, available=False)
    result(0)
    assert cold() and identity(0) == baseline
    assert service_ids == [get("service/" + name)["metadata"]["uid"] for name in names]
    assert deployments == [get("deployment/" + name)["metadata"]["uid"] for name in names]
    for agent in hosts:
        assert not missing(agent)
        assert agent.succeed(f"cat {gates}/started") == "job\n"
