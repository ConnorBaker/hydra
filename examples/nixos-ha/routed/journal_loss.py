import re

journal = "/run/reports.sqlite"
args = ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"]
profile = dict(key="source", source=tools["jobs"], evaluationArgs=args)
settings = dict(iets=tools["gatedIets"], sqlite=tools["sqlite"], journal=journal, profiles=[profile])
endpoint = address("evaluator")
probe = f"timeout 5 bash -c 'exec 3<>/dev/tcp/{endpoint}/20060'"


def provision():
    evaluator.succeed("test -z \"$(find /run -maxdepth 1 -name 'reports.sqlite*')\"")
    config = save(evaluator, "evaluator", settings)
    identity = evaluator.succeed(shlex.join([tools["evaluator"], "--provision-journal", config])).strip()
    assert re.fullmatch("hydra-journal-v1:[a-f0-9]{64}", identity)
    save(evaluator, "evaluator", settings | dict(prelaunchAuthority=identity))
    evaluator.succeed("systemctl start evaluator")
    evaluator.wait_for_open_port(20060, timeout=deadline)
    controller.succeed(probe)
    return identity


def call(name, post=False):
    request = curl.copy()
    if post:
        request.extend(["-H", "Content-Type: application/json", "--data-binary",
                        json.dumps(dict(force=False, triggerId=name))])
    request.append(url.removesuffix("build") + name + ("/trigger" if post else ""))
    reply = json.loads(controller.succeed(shlex.join(request)))
    return reply if post else reply["jobset"]["latest"]


def active(node, unit):
    node.succeed(f"systemctl is-active {unit}")
    value = node.succeed(f"systemctl show -P InvocationID {unit}").strip()
    assert value
    return node.succeed("cat /proc/sys/kernel/random/boot_id").strip(), value


def survivors():
    return [active(node, unit) for node, unit in (
        (controller, "listener"), (controller, "hydra-reconciler"),
        (controller, "postgresql"), (routes, "postgresql"), (worker, "worker"),
    )]


def histories():
    def table(relation, node=controller):
        return json.loads(sql(f"SELECT json_agg(t ORDER BY to_jsonb(t)) FROM {relation} t", node))

    return {
        "routes": table("hydra_promotion_route.routes", routes),
        "runs": table("hydra_jobset_run_registry.runs"),
        "bindings": table("hydra_realization_registration.bindings"),
        **{f"{schema}.{name}": table(f"hydra_reserved_{schema}.{name}")
           for schema in ("evaluation", "evidenced")
           for name in ("recoverable_requests", "recoverable_grants", "slot_grants")},
        "launches": table("hydra_reserved_evidenced.launches"),
        "publications": table("hydra_reserved_evidenced.publications"),
    }


with subtest("Provision a protected evaluator and publish one real build"):
    original = provision()
    quota = dict(pool="builds", slots=1)
    dynamic = dict(key="dynamic", originStore="local", targetStore="local", systems=[tools["system"]])
    boundary = f"{state}/execution"
    save(worker, "worker", dict(
        nix=nix, nixStore=nix_store,
        ledger=registry | quota | dict(durableLaunches=True, evidencedResults=True),
        managedNix=dict(directory=boundary, systemdRun=tools["systemdRun"]),
        launchScopes=[dynamic | dict(derivationCache=inputs, storeDir="/nix/store")],
    ))
    worker.succeed(shlex.join([tools["worker"], "--init-managed-nix", boundary]))
    publication = dict(sourceStore=origin, destination="verified", store=destination,
                       rootDirectory=roots, authority=81)
    # The open report must not cause a second realization before the power cut.
    selections = {"build": ["ci", "job"], "held": ["unselected"], "fresh": ["ci", "job"]}
    save(controller, "gateway", dict(
        tools=dict(iets=tools["gatedIets"], nix=nix, nixStore=nix_store, store="local", storeDir="/nix/store"),
        jobsets=[dict(project="demo", name=name, source=tools["jobs"], evaluationArgs=args,
                      selections=[dict(name=selection, output="out")]) for name, selection in selections.items()],
        remote=dict(
            headlessReconciliation=True, registry=registry,
            evaluator=dict(authority=original, host=endpoint, port=20060, iets=tools["gatedIets"]),
            profiles=[dict(project="demo", jobset=name, profile="source") for name in selections],
            evaluationAdmission=dict(pool="evaluations", slots=1), reservations=quota,
            realizationWorker=dict(name="managed", host=address("worker"), port=20070,
                                   dynamicScope=dynamic, publication=publication),
        ),
    ))
    worker.succeed("systemctl start worker")
    worker.wait_for_open_port(20070, timeout=deadline)
    controller.succeed("systemctl start listener")
    controller.wait_for_open_port(18090, timeout=deadline)
    completed = call("build", True)
    controller.succeed("systemctl start hydra-reconciler")
    controller.wait_until_succeeds(shlex.join(curl + [url]) + " | " + shlex.join([
        tools["jq"], "-e", '.jobset.latest | .status == "succeeded" and .builds[0].publication.retained',
    ]), timeout=deadline)
    for schema in ("evaluation", "evidenced"):
        controller.wait_until_succeeds(shlex.join([
            tools["pgAdmin"], "-u", "postgres", "--", tools["psql"], "-XAtq", "hydra", "-c",
            f"SELECT held FROM hydra_reserved_{schema}.slot_grants",
        ]) + " | grep -Fx f", timeout=deadline)
    assert detail()["builds"][0]["outputPath"] == output
    assert not invalid(controller, dependency, output, store=destination)

with subtest("Hold the only evaluator slot after an Iets report and before the terminal marker"):
    evaluator.succeed(f"touch {state}/hold")
    held = call("held", True)
    invocation = held["runId"]
    read = [tools["sqlite"], "-readonly", journal]
    report = f"""
        SELECT hex(report) FROM hydra_eval_attempts JOIN hydra_eval_reports USING (invocation, number)
        WHERE invocation='{invocation}' AND number='0' AND ordinal='0' AND outcome IS NULL
    """
    evaluator.wait_until_succeeds(shlex.join(read + [report]) + " | grep -E '^[0-9A-F]+$'", timeout=deadline)
    job = json.loads(bytes.fromhex(evaluator.succeed(shlex.join(read + [report]))))
    assert job["drvPath"] == drv and job["outputs"]["out"] == output
    assert call("held")["evaluation"]["status"] == "pending"
    before = histories()
    bound, = before["routes"]
    assert bytes.fromhex(bound["scope"][2:]).decode() == scope and bound["pending_operation"] is None
    assert json.loads(bytes.fromhex(bound["current_route"][2:])) == {"writer": "writer", "epoch": 0}
    assert {r["request_id"]: r["held"] for r in before["evaluation.slot_grants"]} == {
        completed["runId"]: False, invocation: True,
    }
    grant, = [g for g in before["evaluation.recoverable_grants"] if g["request_id"] == invocation]
    descriptor = json.loads(bytes.fromhex(grant["descriptor"][2:]))
    assert descriptor["authority"] == original and descriptor["requiresAuthority"] is True
    assert descriptor["invocation"] == str(invocation) and descriptor["attempt"] == "0"
    assert len(before["bindings"]) == len(before["publications"]) == 1
    unchanged = survivors()
    boot, _ = active(evaluator, "evaluator")

with subtest("Power loss destroys the journal on tmpfs while the registered work survives"):
    controller.succeed(probe)
    evaluator.crash()
    controller.fail(probe)
    assert survivors() == unchanged and histories() == before
    evaluator.start()
    evaluator.wait_for_unit("multi-user.target", timeout=deadline)
    assert address("evaluator") == endpoint
    assert provision() != original
    assert active(evaluator, "evaluator")[0] != boot
    assert survivors() == unchanged


def unavailable(name, receipt):
    assert receipt["durable"] and not receipt["replayed"]
    assert call(name, True) == receipt | {"replayed": True}
    latest = call(name)
    assert latest["id"] == receipt["runId"]
    assert latest["evaluation"]["status"] == "pending", latest
    assert "wrong evaluator authority" in latest["evaluation"]["message"], latest


with subtest("The new listener cannot confirm an old seal, release the charge or accept new work"):
    unavailable("held", held)
    unavailable("build", completed)
    assert histories() == before
    fresh = call("fresh", True)
    assert fresh["runId"] not in (completed["runId"], invocation)
    unavailable("fresh", fresh)
    after = histories()
    added, = [row for row in after["runs"] if row["invocation"] == fresh["runId"]]
    after["runs"].remove(added)
    assert after == before and survivors() == unchanged
    for table in ("hydra_eval_attempts", "hydra_eval_reports"):
        assert evaluator.succeed(shlex.join(read + [f"SELECT count(*) FROM {table}"])).strip() == "0"
    assert not invalid(controller, dependency, output, store=destination)
    assert controller.succeed(f"cat {state}/receiver{output}") == worker.succeed(f"cat {output}")
