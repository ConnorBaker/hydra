import shlex
from datetime import timedelta

deadline = timedelta(seconds=90)
state = tools["state"]
nix, nix_store = tools["nix"], tools["nixStore"]
destination = f"local?root={state}/receiver&store=/nix/store"
roots = f"{state}/roots"
origin = "http://worker:5000"
inputs = "http://evaluator:5000"
curl = [tools["curl"], "--fail-with-body", "-sS", "--max-time", "10"]
url = "http://127.0.0.1:18090/api/v1/jobsets/demo/build"
trigger = {"force": False, "triggerId": "retained-once"}


def save(node, name, data):
    path = f"{state}/{name}.json"
    node.succeed("umask 077; " + shlex.join(["printf", "%s", json.dumps(data)]) + f" > {path}")
    return path


def sql(statement, node=controller):
    return node.succeed(shlex.join([
        tools["pgAdmin"], "-u", "postgres", "--", tools["psql"], "-XAtq", "-v", "ON_ERROR_STOP=1",
        "hydra", "-c", statement,
    ])).strip()


def invalid(node, *paths, store="local"):
    return set(node.succeed(shlex.join([
        nix_store, "--store", store, "--check-validity", "--print-invalid", "--", *paths,
    ])).splitlines())


def serve(node, label, endpoint):
    key = f"{state}/cache.key"
    node.succeed(f"umask 077; {nix} key generate-secret --key-name {label} > {key}")
    public = node.succeed(f"{nix} key convert-secret-to-public < {key}").strip()
    node.succeed("systemctl start nix-serve")
    controller.wait_until_succeeds(shlex.join(curl + [endpoint + "/nix-cache-info"]), timeout=deadline)
    return public


def trust(node, keys):
    text = "extra-trusted-public-keys = " + " ".join(keys)
    node.succeed(shlex.join(["printf", "%s\\n", text]) + " > /run/retained-trust.conf")


def address(host):
    return controller.succeed(f"getent ahostsv4 {host}").split()[0]


def register():
    return json.loads(controller.succeed(shlex.join(curl + [
        "-H", "Content-Type: application/json", "--data-binary", json.dumps(trigger), url + "/trigger",
    ])))


def detail():
    return json.loads(controller.succeed(shlex.join(curl + [url])))["jobset"]["latest"]


start_all()
for node in (controller, evaluator, worker):
    node.wait_for_unit("multi-user.target", timeout=deadline)
    node.wait_for_unit("nix-daemon.socket", timeout=deadline)

with subtest("Provision one writer with a separate PostgreSQL routing authority"):
    for node in (controller, routes):
        node.wait_for_unit("postgresql-setup.service", timeout=deadline)
        sql("GRANT EXECUTE ON FUNCTION pg_catalog.pg_control_system() TO hydra", node)
    identity = "SELECT system_identifier FROM pg_control_system()"
    data_id, route_id = int(sql(identity)), int(sql(identity, routes))
    assert data_id != route_id
    authority = dict(service="authority", serviceFile=tools["services"], database="hydra",
                     systemId=route_id, dataSystemId=data_id)
    scope = "retained"
    # The provision command reads only the original gate. No standby is deployed.
    plan = save(controller, "plan", dict(
        request=dict(scope=scope, operation="provision", expected=dict(writer="writer", epoch=0),
                     candidate=dict(writer="unused", epoch=1), watermark=dict(lineage=f"postgres:{data_id}", offset=0)),
        old="host=/run/postgresql dbname=hydra user=postgres", candidate="service=unused",
        systemId=data_id, sourceTimeline=1, routeAuthority=authority,
    ))
    controller.succeed(shlex.join([tools["promoter"], tools["psql"], tools["sqlite"], "provision", plan]))
    sql("GRANT USAGE ON SCHEMA hydra_authority_gate TO hydra; "
        "GRANT EXECUTE ON FUNCTION hydra_authority_gate.admit(text, text, numeric) TO hydra")
    route = dict(scope=scope, postgres=authority,
                 writers=[dict(writer="writer", service="writer", serviceFile=tools["services"])])
    registry = dict(backend="postgres", executable=tools["psql"], postgresRoute=route)

with subtest("Stage only the controller derivation and leave the managed worker cold"):
    drv = evaluator.succeed(f"{nix}-instantiate --store daemon {tools['jobs']} -A ci.job").strip()
    output = evaluator.succeed(f"{nix_store} --store local -q --outputs {drv}").strip()
    refs = evaluator.succeed(f"{nix_store} --store local -q --references {drv}").splitlines()
    dependency, = [p for p in refs if p.endswith("-routed-input")]
    assert invalid(evaluator, drv, dependency, output) == {output}
    for node in (controller, worker):
        assert invalid(node, drv, dependency, output) == {drv, dependency, output}

    input_key = serve(evaluator, "input-1", inputs)
    output_key = serve(worker, "output-1", origin)
    trust(worker, cache_keys(worker, nix, state, "worker-base", input_key))
    trust(controller, [output_key])
    controller.succeed(shlex.join([nix, "copy", "--derivation", "--from", inputs, "--to", "local",
                                   "--option", "extra-trusted-public-keys", input_key, drv]), timeout=deadline)
    assert invalid(controller, drv, dependency, output) == {output}
    assert invalid(controller, dependency, output, store=destination) == {dependency, output}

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


def snapshot():
    return json.loads(sql("""
        SELECT json_build_array(
          (SELECT row_to_json(r) FROM hydra_jobset_run_registry.runs r),
          (SELECT row_to_json(b) FROM hydra_realization_registration.bindings b),
          (SELECT row_to_json(e) FROM hydra_reserved_evaluation.recoverable_grants e),
          (SELECT row_to_json(g) FROM hydra_reserved_evidenced.recoverable_grants g),
          (SELECT row_to_json(l) FROM hydra_reserved_evidenced.launches l),
          (SELECT row_to_json(q) FROM hydra_reserved_evidenced.recoverable_requests q),
          (SELECT row_to_json(p) FROM hydra_reserved_evidenced.publications p))
    """))


def blob(column):
    assert column.startswith("\\x")
    return bytes.fromhex(column[2:])


def closure(node, store):
    paths = json.loads(node.succeed(shlex.join([
        nix, "--store", store, "path-info", "--recursive", "--json", "--json-format", "1", output,
    ])))
    return {path: (data["narHash"], data["narSize"], data["references"]) for path, data in paths.items()}


with subtest("Reconcile one remote report and one granted managed build into the empty receiver"):
    controller.succeed("systemctl start hydra-reconciler")
    controller.wait_until_succeeds(
        "journalctl -u hydra-reconciler -o cat | grep -Fx 'Hydra reconciliation started'", timeout=deadline)
    controller.wait_until_succeeds(shlex.join(curl + [url]) + " | " + shlex.join([
        tools["jq"], "-e", '.jobset.latest.builds[0].publication.retained == true',
    ]), timeout=deadline)
    for schema in ("hydra_reserved_evaluation", "hydra_reserved_evidenced"):
        controller.wait_until_succeeds(shlex.join([
            tools["pgAdmin"], "-u", "postgres", "--", tools["psql"], "-XAtq", "hydra", "-c",
            f"SELECT held FROM {schema}.slot_grants",
        ]) + " | grep -Fx f", timeout=deadline)
        assert sql(f"SELECT held FROM {schema}.slot_grants") == "f"
    controller.succeed("systemctl stop hydra-reconciler")
    original = snapshot()
    run, intent, evaluation, grant, launch, request, link = original
    assert blob(run["trigger_id"]).decode() == trigger["triggerId"]
    assert intent["invocation"] == run["invocation"] == receipt["runId"] == evaluation["request_id"]
    assert int(intent["attempt"]) == evaluation["generation"] == 0 and int(intent["ordinal"]) == 0
    assert json.loads(blob(intent["name"])) == selection["name"] and blob(intent["selection"]) == b"out"
    producer = json.loads(blob(run["binding"]))["producer"]
    source = bytes(producer["journalSource"])
    assert json.loads(blob(evaluation["descriptor"])) == dict(
        invocation=str(run["invocation"]), attempt="0", authority="journal",
        profile="source", profileBinding=source.decode(), operation=producer["operation"])
    row, = json.loads(evaluator.succeed(shlex.join([tools["sqlite"], "-json", journal, """
        SELECT invocation, number, ordinal, hex(source) AS source, hex(report) AS report, hex(outcome) AS outcome
        FROM hydra_eval_attempts JOIN hydra_eval_reports USING (invocation, number)
    """])))
    assert int(row["invocation"]) == run["invocation"] and int(row["number"]) == int(row["ordinal"]) == 0
    assert bytes.fromhex(row["source"]) == b"\\0hydra.jobset-operation.v1" + bytes(producer["operation"]) + source
    assert json.loads(bytes.fromhex(row["outcome"])) == "completed"
    job = json.loads(bytes.fromhex(row["report"]))
    assert job["attrPath"] == selection["name"] and job["drvPath"] == drv and job["outputs"]["out"] == output
    assert json.loads(blob(intent["evidence"])) == {"derivationPath": drv, "outputs": [["out", output]]}

    for entry in (grant, launch, request, link):
        assert entry["request_id"] == intent["request_id"] and entry["generation"] == 0
    assert request["state"] == "succeeded" and request["winning_operation"] == grant["operation"] == 0
    assert launch["assignment"] == grant["assignment"] == 0 and launch["state"] == "retired-claimed"
    assert blob(launch["quiet_evidence"]) == b"whole-action-joined"
    assert request["success_reference"] == link["native_result"]
    native = json.loads(blob(link["native_result"]))
    descriptor = blob(grant["descriptor"]).decode()
    assert native["binding"] == dict(
        request=str(grant["request_id"]), generation="0", operation="0", claimant=str(grant["claimant"]),
        assignment=0, descriptor=descriptor)
    assert json.loads(descriptor.removeprefix("hydra-realization:1:")) == dict(
        profile="dynamic", originStore="local", targetStore="local", storeDir="/nix/store",
        derivationPath=drv, outputName="out", outputPath=output)
    result = native["result"]
    assert (result["derivationPath"], result["outputName"], result["path"]) == (drv, "out", output)
    expected = closure(worker, "local")
    assert set(expected) == {dependency, output}
    assert expected[output][:2] == (result["narHash"], result["narSize"])
    assert closure(controller, destination) == expected
    assert invalid(controller, output) == invalid(evaluator, output) == {output}
    assert not invalid(worker, drv, dependency, output)
    # Only the controller trusts this signer. Check the input-addressed output,
    # since Nix can trust a content-addressed prerequisite without a signature.
    verify = shlex.join([nix, "--store", origin, "store", "verify", "--no-contents", "--", output])
    assert "untrusted" in evaluator.fail(verify + " 2>&1")
    assert invalid(evaluator, output) == {output}
    controller.succeed(verify)
    for path in expected:
        info = controller.succeed(shlex.join(curl + [f"{origin}/{narinfo(path)}"]))
        assert "Sig: output-1:" in info
        assert controller.succeed(f"cat {state}/receiver{path}") == worker.succeed(f"cat {path}")


with subtest("Replay with origin offline, then withhold the path after loss of the original root"):
    reference = json.loads(blob(link["retention_reference"]))
    key = f"native-publication-81-{grant['request_id']}-0-0"
    assert reference["directory"] == roots and reference["destination"] == "verified" and reference["key"] == key
    manifest = json.loads(controller.succeed(f"cat {roots}/{key}.json"))
    assert reference["identity"] == manifest["identity"] and manifest["rootPaths"] == [output]
    pin = f"{roots}/{key}.root-0"
    inode = controller.succeed(f"stat -c %i {pin}")
    current = detail()
    build, = current["builds"]
    assert current["id"] == run["invocation"] and current["status"] == "succeeded"
    assert build["worker"] == "managed" and build["status"] == "succeeded" and build["outputPath"] == output
    assert build["publication"]["destination"] == "verified" and build["publication"]["retained"]

    worker.succeed("systemctl stop worker nix-serve")
    evaluator.succeed("systemctl stop nix-serve")
    controller.succeed("systemctl stop listener")
    controller.succeed(shlex.join([nix_store, "--store", destination, "--gc"]))
    assert closure(controller, destination) == expected
    controller.succeed("systemctl start listener")
    controller.wait_for_open_port(18090, timeout=deadline)
    assert register() == replay
    assert detail()["builds"] == current["builds"] and snapshot() == original
    assert controller.succeed(f"stat -c %i {pin}") == inode
    controller.succeed(f"unlink {pin}")
    missing = detail()
    hidden, = missing["builds"]
    assert hidden["status"] == "succeeded" and not hidden["publication"]["retained"]
    assert hidden.get("outputPath") is None
    assert closure(controller, destination) == expected and register() == replay and snapshot() == original
