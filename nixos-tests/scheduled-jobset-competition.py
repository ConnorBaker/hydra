# Two jobsets use the same profile and output. Each preferred destination
# shares a guest with the other role's alternate. Only the controller has
# SQLite queue access. All three guests trust the isolated test network.
names = ["first", "second"]
hosts = [producer, alternateproducer]
addresses = [tools["producer"], tools["alternateProducer"]]
source = {
    "source": tools["jobs"],
    "evaluationArgs": ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"],
}
selection = {"name": ["ci", "job"], "output": "out"}
gate = f"{state}/release.nix"
capacity = {"pool": "competition", "resourceLimits": [
    {"name": label, "maximum": 1} for label in ("eval", "eval2", "build", "build2")
]}


def sql(machine, database, statement):
    return machine.succeed(query(database, statement), timeout=timeout).strip()


def provision(machine, address):
    settings = {"journal": journal, "iets": tools["iets"], "sqlite": sqlite,
                "profiles": [source | {"key": "jobs"}]}
    configure(machine, evaluator_config, settings)
    identity = machine.succeed(shlex.join([tools["evaluator"], "--provision-journal", evaluator_config])).strip()
    configure(machine, evaluator_config, settings | {"prelaunchAuthority": identity})
    machine.succeed("systemctl start scheduled-evaluator")
    machine.wait_for_open_port(tools["evaluatorPort"], timeout=timeout)
    return {"authority": identity, "host": address, "port": tools["evaluatorPort"]}


def serve(index, machine, route, history, scope):
    # Trust successful returns only for these synchronous test builders.
    systemd_run = str(builder["systemdRun"])
    worker_program = str(tools["worker"])
    authority = {"ledger": capacity | {
        "backend": "named-sqlite", "database": ledger, "executable": sqlite,
        "claimant": route["claimant"], "durableLaunches": True,
    }, "history": history, "scope": scope}
    port = tools["authorityPort"] + index
    path = f"{state}/authority-{index}.json"
    configure(controller, path, authority)
    controller.succeed(shlex.join([
        systemd_run, f"--unit=authority-{index}", worker_program,
        "--serve-named-authority", path, f"0.0.0.0:{port}",
    ]))
    controller.wait_for_open_port(port, timeout=timeout)
    worker = {
        "nix": nix, "nixStore": nix_store,
        "namedAuthority": {"host": tools["controller"], "port": port, "claimant": route["claimant"],
                           "history": history, "scope": scope, "trustDirectSuccess": True},
        "launchScopes": [{"key": "builder", "originStore": "daemon", "targetStore": "daemon",
                          "storeDir": "/nix/store", "systems": [tools["system"]]}],
    }
    configure(machine, f"{state}/worker.json", worker)
    machine.succeed(shlex.join([
        systemd_run, "--unit=placed-worker", worker_program, f"{state}/worker.json",
        f"0.0.0.0:{route['port']}",
    ]))
    machine.wait_for_open_port(route["port"], timeout=timeout)


def once(command):
    return controller.succeed(scheduler(command), timeout=timeout)


def decisions():
    return [json.loads(line) for line in controller.succeed(f"cat {state}/highs.log").splitlines()
            if line.startswith("{")]


def placed(kind, offer):
    # Fresh --once processes can reuse a snapshot ID. Isolate this call's
    # planner diagnostic, then follow the scheduler's selection into SQLite.
    previous = len(decisions())
    rows = [json.loads(line) for line in once("reconcile").splitlines() if line.startswith("{")]
    (decision,) = decisions()[previous:]
    (plan,) = [row for row in rows if row["event"] == "planning"]
    assert plan["authority"] == plan["pool"] == "competition" and plan["mode"] == "remote", plan
    assert plan["status"] == "proposed" and plan["readyRequests"] == 1, plan
    assert decision["snapshot"] == plan["snapshot"] + "/remote-window", decision
    assert type(decision["selected"]) is int and decision["selected"] == 1, decision
    assert decision["optimalityVerified"] is False, decision
    resources = plan["resources"]
    held = {r["name"]: r["held"] for r in resources}
    (demand,) = offer["demand"]
    assert held["eval"] == held["build"] == "1" and held[demand["name"]] == "0", plan
    assert all(r["limit"] == "1" for r in resources), plan
    (choice,) = plan["selections"]
    assert choice["kind"] == kind and choice["machine"] == offer["worker"], plan
    assert choice["operation"] == offer["operation"] and choice["alternative"] == offer.get("id", offer["worker"])
    assert choice["charges"] == [str(int(r["name"] == demand["name"])) for r in resources], plan
    (receipt,) = [row for row in rows if row["event"] == "admission" and row["status"] == "grantReceipt"]
    assert receipt["stage"] == "submission" and receipt["source"] == "authority" and receipt["assignment"] == "0"
    assert all(receipt[k] == plan[k] for k in ("authority", "pool", "session", "sweep")), receipt
    assert all(receipt[k] == choice[k] for k in ("request", "generation", "operation")), receipt
    grant = sql(controller, ledger, f"""
        SELECT request_id, generation, claimant, assignment, slot_held
        FROM hydra_resource_reserved_grants WHERE operation='{offer["operation"]}'""")
    expected = [choice["request"], choice["generation"], offer["claimant"], receipt["assignment"], "1"]
    assert grant == "|".join(expected), grant


def through(command, database, statement, expected):
    check = query(database, statement) + " | grep -Fx " + shlex.quote(expected)
    controller.wait_until_succeeds(scheduler(command) + " && " + check, timeout=timeout)


def grants():
    return sql(controller, ledger, """
        SELECT operation, claimant, slot_held, CAST(resource AS TEXT), units
        FROM hydra_resource_reserved_grants JOIN hydra_resource_reserved_charges
          USING(request_id, generation, operation) WHERE assignment IS NOT NULL ORDER BY operation""")


def intent(i):
    return json.loads(sql(controller, registry,
                          f"SELECT CAST(evidence AS TEXT) FROM hydra_realization_intents WHERE invocation='{i}'"))


def result(index, available=True):
    # The optional remote probe has its own one-second budget per detail read.
    deadline = time.monotonic() + timeout.total_seconds()
    while True:
        run = json.loads(controller.succeed(curl(names[index], "-H", "Accept: application/json")))["latest"]
        if run["status"] == "succeeded":
            build, = run["builds"]
            if not available or build["worker"] is not None:
                break
        assert time.monotonic() < deadline, run
        time.sleep(0.2)
    assert run["id"] == index + 1 and run["evaluation"]["status"] == "succeeded", run
    assert build["status"] == "succeeded" and build["derivationPath"] == drv and build["reportedPath"] == output
    assert build["selection"] == selection and build["publication"] is None, build
    assert build["outputPath"] == (output if available else None), build
    assert build["worker"] == ("claimant " + workers[index]["claimant"] if available else None), build


start_all()
for guest in [controller, *hosts]:
    guest.wait_for_unit("nix-daemon.socket", timeout=timeout)
    guest.succeed(f"install -d -m 0700 {state}")
producer.succeed(f"mkfifo -m 0600 {gate}")
alternateproducer.succeed(f"""printf '%s\\n' '"release"' > {gate}""")
routes = [provision(machine, ip) for machine, ip in zip(hosts, addresses)]
assert routes[0]["authority"] != routes[1]["authority"]
offers = [
    evaluation | {"authority": routes[0]["authority"]},
    {"authority": routes[1]["authority"], "worker": "second-producer", "claimant": "8", "operation": "18",
     "demand": [{"name": "eval2", "units": 1}]},
]
builds = [
    placement | {"targetStore": "daemon"},
    placement | {"targetStore": "daemon", "id": "two", "worker": "second-builder", "claimant": "20",
                 "operation": "30", "demand": [{"name": "build2", "units": 1}]},
]
workers = [{"host": address, "port": builder["port"], "claimant": offer["claimant"], "timeoutMs": 60000}
           for address, offer in zip(reversed(addresses), builds)]
configure(controller, f"{state}/gateway.json", {
    "tools": {"store": "daemon"},
    "jobsets": [source | {"project": "demo", "name": job, "selections": [selection]} for job in names],
    "remote": {
        "evaluator": routes[0] | {"iets": tools["iets"]},
        "retainedEvaluators": [routes[1] | {"iets": tools["iets"]}],
        "profiles": [{"project": "demo", "jobset": job, "profile": "jobs"} for job in names],
        "registry": {"backend": "sqlite", "database": registry, "executable": sqlite},
        "namedQueue": capacity | {"ledger": ledger, "evaluationPlacements": offers, "resultWorkers": workers},
    },
})
queue = capacity | {
    "sqlite": sqlite, "ledger": ledger, "registrations": registry,
    "evaluationScopes": [f'["demo","{job}"]' for job in names],
    "evaluators": [route | {"claimant": offer["claimant"], "trustDirectSuccess": True, "enablePrelaunch": True}
                   for route, offer in zip(routes, offers)],
    "materialization": {"reportPage": 1, "selections": [selection | {
        "authority": route["authority"], "profile": "jobs", "originStore": "daemon",
        "storeDir": "/nix/store", "placements": builds,
    } for route in routes]},
    "realizationWorkers": workers, "realizationBatch": 1,
}
configure(controller, f"{state}/queue.json", queue)
controller.succeed("systemctl start scheduled-web")
controller.wait_until_succeeds(curl("first", "-H", "Accept: application/json"), timeout=timeout)
once("reconcile")
lineage, scope_id = sql(controller, ledger, """
    SELECT lower(hex(l.identity)), lower(hex(r.identity))
    FROM hydra_resource_reserved_lineage l JOIN hydra_resource_worker_scope r USING(singleton)
    WHERE singleton=1""").split("|")
for idx, site in enumerate(reversed(hosts)):
    serve(idx, site, workers[idx], lineage, scope_id)

intents = "SELECT count(*) FROM hydra_realization_intents"
attempt = "SELECT invocation, number, next_ordinal, outcome IS NULL FROM hydra_eval_attempts"
succeeded = """SELECT count(*) FROM hydra_resource_reserved_requests
               JOIN hydra_resource_reserved_grants USING(request_id, generation)
               WHERE state='succeeded' AND winning_operation=operation AND slot_held=0"""

with subtest("An early positive report reserves the preferred builder while the producer stays open"):
    first = submit("first")
    once("reconcile")
    through("execute-evaluations", registry, intents, "1")
    once("reconcile")
    assert sql(producer, journal, attempt) == "1|0|1|1"
    assert grants() == "17|7|1|eval|1\n29|19|1|build|1"

with subtest("HiGHS selects the other evaluator and builder while both preferred slots are held"):
    controller.succeed("systemctl start scheduled-highs")
    controller.wait_for_open_port(tools["plannerPort"], addr="127.0.0.1", timeout=timeout)
    configure(controller, f"{state}/queue.json", queue | {
        "reportAuthority": "competition",
        "remotePlanner": {"host": "127.0.0.1", "port": tools["plannerPort"]},
    })
    second = submit("second")
    placed("evaluation", offers[1])
    assert grants() == "17|7|1|eval|1\n18|8|1|eval2|1\n29|19|1|build|1"
    through("execute-evaluations", registry, intents, "2")
    placed("realization", builds[1])
    assert sql(producer, journal, attempt) == "1|0|1|1"
    assert grants().splitlines()[-2:] == ["29|19|1|build|1", "30|20|1|build2|1"]
    producer.succeed(f"""printf '%s\\n' '"release"' > {gate}""", timeout=timeout)
    through("execute-evaluations", ledger, succeeded, "2")
    drv = intent(1)["headlessReport"]["derivation"]
    output = intent(1)["headlessReport"]["outputs"][0][1]
    for i, guest in enumerate(hosts, 1):
        assert sql(guest, journal, attempt) == f"{i}|0|1|0"
        binding = sql(guest, journal, "SELECT lower(hex(source)) FROM hydra_eval_attempts")
        admitted = json.loads(sql(controller, registry,
                                  f"SELECT CAST(binding AS TEXT) FROM hydra_jobset_runs WHERE invocation={i}"))
        assert admitted["evaluationPlacements"] == offers and admitted["producer"]["authority"] is None
        linked = admitted["producer"]
        assert binding == (b"\0hydra.jobset-operation.v1" + bytes(linked["operation"] + linked["journalSource"])).hex()
        report = json.loads(sql(guest, journal, "SELECT CAST(report AS TEXT) FROM hydra_eval_reports"))
        assert report["attrPath"] == selection["name"] and report["drvPath"] == drv
        assert report["outputs"] == {"out": output}
        selected = intent(i)
        for reported, offered in zip(selected["placements"], builds, strict=True):
            assert all(reported[k] == offered[k] for k in ("id", "worker", "operation", "claimant", "demand"))
            assert reported["descriptor"].startswith("hydra-realization:1:")
            assert json.loads(reported["descriptor"].removeprefix("hydra-realization:1:")) == {
                "originStore": "daemon", "targetStore": offered["targetStore"], "storeDir": "/nix/store",
                "profile": offered["profile"], "derivationPath": drv, "outputName": "out", "outputPath": output,
            }
        assert selected["headlessReport"] == selection | {
            "authority": routes[i - 1]["authority"], "invocation": str(i), "attempt": "0",
            "binding": binding, "operation": offers[i - 1]["operation"], "assignment": "0", "ordinal": "0",
            "derivation": drv, "outputs": [["out", output]], "originStore": "daemon",
        }
        assert _worker_invalid(guest, builder, drv, output) == {output}

with subtest("Each physical build appears only when its own worker is dispatched"):
    assert _worker_invalid(controller, builder, output) == {output}
    once("execute-realizations")  # One row per visit, first registered request first.
    verify = shlex.join([nix_store, "--store", "local", "--verify-path", output])
    alternateproducer.wait_until_succeeds(verify, timeout=timeout)
    assert _worker_invalid(producer, builder, output) == {output}
    through("execute-realizations", ledger, succeeded, "4")
    producer.succeed(verify)
    for guest in hosts:
        assert guest.succeed(f"cat {output}").strip() == "from the evaluator"
    assert _worker_invalid(controller, builder, output) == {output}
    assert grants().splitlines() == [
        "17|7|0|eval|1", "18|8|0|eval2|1", "29|19|0|build|1", "30|20|0|build2|1",
    ]
    assert sql(controller, ledger, "SELECT state FROM hydra_resource_worker_launches").splitlines() == [
        "retired-claimed", "retired-claimed",
    ]
    result(0)
    result(1)


def snapshot():
    return [
        sql(controller, registry, ".dump hydra_jobset_runs"),
        sql(controller, registry, ".dump hydra_realization_intents"),
        sql(controller, ledger, ".dump hydra_resource_reserved_grants"),
        sql(controller, ledger, ".dump hydra_resource_worker_launches"),
        *(sql(machine, journal, ".dump") for machine in hosts),
    ]


with subtest("Replaying both form tokens with all capacity free preserves grants, journals and worker results"):
    before = snapshot()
    submit("first", first)
    submit("second", second)
    for role in ("reconcile", "execute-evaluations", "execute-realizations"):
        once(role)
    assert snapshot() == before
    result(0)
    result(1)
    # Both stores have the path. The wrong worker cannot supply the observation.
    producer.succeed("systemctl stop placed-worker")
    result(1, available=False)
    result(0)
