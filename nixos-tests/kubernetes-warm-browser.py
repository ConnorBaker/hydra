import re

jobs = ("first", "second", "third")
placements: list[list[dict]] = []


def source_for(path):
    return {"source": path,
            "evaluationArgs": ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"]}


selection = {"name": ["ci", "job"], "output": "out"}
directory = "/var/lib/hydra-evaluator"
gate = f"{directory}/release.nix"
origin = tools["origin"]


def journal(index, query):
    return journals[index].succeed(shlex.join([
        tools["sqlite"], "-readonly", "-cmd", ".timeout 5000", f"{directory}/reports.sqlite", query,
    ])).strip()


def inventory(guest):
    inventory = shlex.join([tools["nix"], "--extra-experimental-features", "nix-command",
                            "--store", "daemon", "path-info", "--all"])
    guest.succeed(f"{inventory} > /run/before && grep -Fx {quote(tools['bash'])} /run/before && "
                  "printf '%s\\n' /nix/store/* > /run/paths", timeout=timeout)


def curl(name, *args):
    return shlex.join([tools["curl"], "-fsS", "--max-time", "10", f"{origin}/jobset/demo/{name}", *args])


def submit(name, token=None):
    url = f"{origin}/jobset/demo/{name}"
    if token is None:
        page = queue_host.succeed(curl(name, "-H", "Accept: text/html"))
        form = re.search(r'<form method="post"\s+action="([^"]+)">(.*?)</form>', page, re.S)
        assert form is not None and form[1] == url
        field = re.search(r'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})"', form[2])
        assert field is not None and 'type="submit"' in form[2] and "Evaluate jobset" in form[2], page
        token = field[1]
    post = curl(name, "-H", "Accept: text/html", "-H", f"Origin: {origin}", "--referer", url,
                "--data-urlencode", f"triggerId={token}", "-o", "/dev/null", "-w", "%{http_code} %{redirect_url}")
    assert queue_host.succeed(post).strip() == f"303 {url}"
    row = sql("SELECT CAST(scope AS TEXT),CAST(trigger AS TEXT) FROM hydra_jobset_runs "
              f"WHERE invocation={jobs.index(name)+1}", registrations)
    assert row == f'["demo","{name}"]|{token}', row
    return token


def connect(*, published=None):
    managed = published is not None
    offers = [{"authority": route["authority"], "worker": jobs[i], "claimant": str(7 + i),
               "operation": str(17 + i), "demand": [{"name": resource, "units": 1}]}
              for i, (route, resource) in enumerate(zip(evaluators, ("eval", "eval2")))]
    builds = [{"id": name, "worker": name, "claimant": claimants[i], "operation": str(73 + i),
               "profile": "builder", "targetStore": daemon, "demand": [{"name": name, "units": 1}]}
              for i, name in enumerate(names)]
    # Both remote offers are usable through the cache. Without transfer,
    # only A has the first and third derivations at their initial grants.
    choices = [builds for _ in jobs] if managed else [builds[:1], builds, builds[:1]]
    config("/run/gateway.json", {
        "tools": {"store": "daemon"},
        "jobsets": [src | {"project": "demo", "name": job, "selections": [selection]}
                    for src, job in zip(sources, jobs, strict=True)],
        "remote": {
            "evaluator": evaluators[0] | {"iets": tools["iets"]},
            "retainedEvaluators": [route | {"iets": tools["iets"]} for route in evaluators[1:]],
            "profiles": [{"project": "demo", "jobset": job, "profile": profile, "managedExecution": managed}
                         for job, profile in zip(jobs, profiles, strict=True)],
            "registry": {"backend": "sqlite", "database": registrations, "executable": tools["sqlite"]},
            "namedQueue": capacity | {"ledger": ledger, "evaluationPlacements": offers, "resultWorkers": routes},
        },
    })
    plan = queue.copy()
    if "directoryPsql" in tools:
        plan["executorDirectory"] = {"psql": tools["directoryPsql"]}
    if managed:
        policy = selector | {"key": "builder", "systems": [tools["system"]], "metadataStore": "file://" + published}
        plan["reportAuthority"] = "warm-transfer"
        plan["realizationEligibility"] = {
            "nix": tools["nix"], "nixStore": tools["nixStore"],
            "workers": [route | {"launchScopes": [policy], "footprintScope": f"daemon-{route['claimant']}"}
                        for route in routes],
        }
    config(queue_file, plan | {
        "evaluators": [route | {"claimant": offer["claimant"], "trustDirectSuccess": not managed, "enablePrelaunch": True}
                       for route, offer in zip(evaluators, offers)],
        "materialization": {"reportPage": 1, "selections": [selection | {
            "authority": evaluators[route_index[i]]["authority"], "profile": profile, "originStore": daemon,
            "storeDir": "/nix/store", "placements": choices[i],
        } for i, profile in enumerate(profiles)]},
        "realizationWorkers": routes,
    })
    queue_host.succeed("systemctl start scheduled-web")
    queue_host.wait_until_succeeds(curl("first", "-H", "Accept: application/json"), timeout=timeout)
    assert json.loads(queue_host.succeed(shlex.join([tools["scheduler"], "named-pins", queue_file]))) == pins
    assert sql("SELECT lower(hex(identity)) FROM hydra_queue_ledger_pin", registrations) == pins["scope"]
    return offers, choices


attempt = "SELECT invocation, number, next_ordinal, outcome IS NULL FROM hydra_eval_attempts"


def evaluation(index):
    return sql(f"""
        SELECT g.operation,g.claimant,g.assignment,CAST(c.resource AS TEXT),c.units,g.slot_held,r.state
        FROM hydra_resource_reserved_grants g JOIN hydra_resource_reserved_charges c
          USING(request_id,generation,operation)
        JOIN hydra_resource_reserved_requests r USING(request_id,generation)
        WHERE g.request_id='{index+1}' AND g.generation='0' AND r.winning_operation=g.operation
    """)


def materialize(index):
    invocation = index + 1
    once()
    route = route_index[index]
    source = sources[index]
    expected = ("17|7|0|eval|1", "18|8|0|eval2|1")[route]
    assert evaluation(index) == expected + "|1|pending"

    def selected():
        once("execute-evaluations")
        return sql("SELECT count(*) FROM hydra_realization_intents", registrations) == str(invocation)

    until(selected)
    where = f" WHERE invocation='{invocation}' AND number='0'"
    report = json.loads(journal(index, "SELECT CAST(report AS TEXT) FROM hydra_eval_reports" + where))
    drv = report["drvPath"]
    output = report["outputs"]["out"]
    assert report["attrPath"] == selection["name"] and report["outputs"] == {"out": output}
    binding = journal(index, "SELECT lower(hex(source)) FROM hydra_eval_attempts" + where)
    admitted = json.loads(sql(f"SELECT CAST(binding AS TEXT) FROM hydra_jobset_runs WHERE invocation={invocation}",
                              registrations))
    assert admitted["evaluationPlacements"] == offers and admitted["producer"]["authority"] is None
    assert admitted["source"] == source["source"] and admitted["selections"] == [selection]
    assert admitted["arguments"] == [*source["evaluationArgs"], source["source"]]
    linked = admitted["producer"]
    assert linked["profile"] == profiles[index]
    assert binding == (b"\0hydra.jobset-operation.v1" + bytes(linked["operation"] + linked["journalSource"])).hex()
    intent = json.loads(sql(f"""
        SELECT CAST(evidence AS TEXT) FROM hydra_realization_intents WHERE request_id={index}
        AND invocation='{invocation}' AND attempt_number='0' AND ordinal='0'
        AND CAST(job_name AS TEXT)='["ci","job"]' AND CAST(selection AS TEXT)='out'
    """, registrations))
    assert intent["headlessReport"] == selection | {
        "authority": evaluators[route]["authority"], "invocation": str(invocation), "attempt": "0",
        "binding": binding, "operation": offers[route]["operation"], "assignment": "0", "ordinal": "0",
        "derivation": drv, "outputs": [["out", output]], "originStore": daemon,
    }
    for offer, chosen in zip(choices[index], intent["placements"], strict=True):
        assert all(chosen[k] == offer[k] for k in ("id", "worker", "operation", "claimant", "demand"))
        assert chosen["descriptor"].startswith("hydra-realization:1:")
        assert json.loads(chosen["descriptor"].removeprefix("hydra-realization:1:")) == selector | {
            "profile": "builder", "derivationPath": drv, "outputName": "out", "outputPath": output,
        }
    placements.append(intent["placements"])
    return drv, output


def grant(index):
    events = once()
    expect(index, "pending|1|")
    return events


def missing(guest, *paths):
    return set(guest.succeed(shlex.join([
        tools["nixStore"], "--store", "daemon", "--check-validity", "--print-invalid", "--", *paths,
    ])).splitlines())


def result(index, drv, output, available=True):
    worker = expected_worker(index)

    def observed():
        run = json.loads(queue_host.succeed(curl(jobs[index], "-H", "Accept: application/json")))["latest"]
        assert run["id"] == index + 1, run
        if run["status"] == "pending":  # First sealed read starts asynchronous report accounting.
            return False
        assert run["status"] == "succeeded" and run["evaluation"]["status"] == "succeeded", run
        build, = run["builds"]
        assert build["status"] == "succeeded" and build["selection"] == selection, build
        assert build["derivationPath"] == drv and build["reportedPath"] == output, build
        assert build["publication"] is None
        if available and build["worker"] is None:
            assert not (worker == 1 and cold()), "B contracted before its live result was observed"
            return False
        assert build["worker"] == ("claimant " + claimants[worker] if available else None), build
        assert build["outputPath"] == (output if available else None), build
        html = queue_host.succeed(curl(jobs[index], "-H", "Accept: text/html"))
        assert f"Run {index+1}</h3>" in html and output in html
        if available:
            return "claimant " + claimants[worker] in html
        assert "Evaluator-reported path" in html and "claimant " not in html
        return True

    until(observed)


def snapshot():
    return [
        sql(".dump hydra_jobset_runs", registrations),
        sql(".dump hydra_realization_intents", registrations),
        *(sql(".dump hydra_resource_reserved_" + table) for table in ("requests", "grants", "charges")),
        sql(".dump hydra_resource_worker_launches"),
        *(journal(i, ".dump") for i in range(len(evaluators))),
    ]


def replay(first, second, before_release, third=None):
    until(cold)
    assert float(queue_host.succeed("cat /proc/uptime").split()[0]) - before_release >= grace - 0.1
    before = snapshot()
    submit("first", first)
    submit("second", second)
    if third is not None:
        submit("third", third)
    for role in ("reconcile", "execute-evaluations", "execute-realizations"):
        once(role)
    assert snapshot() == before


def check_routes():
    assert cold() and identity(0) == baseline
    assert service_ids == [get("service/" + name)["metadata"]["uid"] for name in names]
    assert deployments == [get("deployment/" + name)["metadata"]["uid"] for name in names]
