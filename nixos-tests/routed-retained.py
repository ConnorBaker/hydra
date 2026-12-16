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
    assert bytes.fromhex(row["source"]) == b"\0hydra.jobset-operation.v1" + bytes(producer["operation"]) + source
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
