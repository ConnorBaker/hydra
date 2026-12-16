with subtest("The listener registers and replays while reconciliation is stopped"):
    args = ["--impure", "--workers", "1", "--force-recurse", "--eval-store", "daemon"]
    selection = dict(name=["ci", "job"], output="out")
    profile = dict(key="source", source=tools["jobs"], evaluationArgs=args)
    journal = f"{state}/reports.sqlite"
    save(evaluator, "evaluator", dict(iets=tools["iets"], sqlite=tools["sqlite"], journal=journal,
                                      profiles=[profile]))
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
    save(controller, "gateway", dict(
        tools=dict(iets=tools["iets"], nix=nix, nixStore=nix_store, store="local", storeDir="/nix/store"),
        jobsets=[dict(project="demo", name="build", source=tools["jobs"], evaluationArgs=args,
                      selections=[selection])],
        remote=dict(
            headlessReconciliation=True, registry=registry,
            evaluator=dict(authority="journal", host=address("evaluator"), port=20060, iets=tools["iets"]),
            profiles=[dict(project="demo", jobset="build", profile="source")],
            evaluationAdmission=dict(pool="evaluations", slots=1), reservations=quota,
            realizationWorker=dict(name="managed", host=address("worker"), port=20070,
                                   dynamicScope=dynamic, publication=publication),
        ),
    ))
    for node, service, port in ((evaluator, "evaluator", 20060), (worker, "worker", 20070),
                                (controller, "listener", 18090)):
        node.succeed(f"systemctl start {service}")
        node.wait_for_open_port(port, timeout=deadline)
    receipt = register()
    assert receipt["durable"] and not receipt["replayed"]
    replay = receipt | {"replayed": True}
    assert register() == replay
    controller.succeed("sleep 3; test $(systemctl show -P ActiveState hydra-reconciler) = inactive")
    pending = detail()
    assert pending["id"] == receipt["runId"] and pending["status"] not in ("failed", "succeeded")
    for schema in ("hydra_reserved_evaluation", "hydra_reserved_evidenced"):
        assert sql(f"SELECT count(*) FROM {schema}.slot_grants") == "0"
    assert invalid(worker, drv, dependency, output) == {drv, dependency, output}
    assert invalid(controller, dependency, output, store=destination) == {dependency, output}
