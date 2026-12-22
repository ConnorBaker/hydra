"""Assertions for fixed and routed PostgreSQL managed evidence workers in the NixOS guest."""

import hashlib
import json
from pathlib import Path
import sqlite3
import subprocess
from contextlib import closing

import grpc
import control_pb2 as wire
from control_pb2_grpc import RealizationWorkerStub


def configure(work, system, worker, remote):
    scope = {"key": "dynamic", "originStore": "local", "targetStore": "local", "systems": [system]}
    del worker["profiles"], remote["profiles"]
    worker["launchScopes"] = [scope | {"storeDir": "/nix/store"}]
    worker["ledger"]["evidencedResults"] = True
    receiver = f"local?root={work / 'receiver'}&store=/nix/store"
    remote["dynamicScope"] = scope
    remote["publication"] = {
        "sourceStore": "local", "destination": "verified-receiver", "store": receiver,
        "rootDirectory": str(work / "publication-roots"), "authority": 81,
    }
    return receiver


def reject_command(port, binding, scope, code, message):
    fields = {key: str(value) for key, value in binding.items() if key != "descriptor"}
    dispatch = wire.HeldDispatch(**fields, profile=binding["descriptor"])
    request = wire.ControlRequest(dispatch=dispatch, operation=wire.OBSERVE, reservation_scope=scope)
    with grpc.insecure_channel(f"127.0.0.1:{port}") as channel:
        try:
            RealizationWorkerStub(channel).Control(request, timeout=5)
        except grpc.RpcError as error:
            assert error.code() == code and error.details() == message, error
        else:
            raise AssertionError("worker accepted an unauthorized dispatch")


def check_inactive(port):
    binding = dict(request=1, generation=0, operation=0, claimant=0, assignment=0, descriptor="probe")
    reject_command(port, binding, "", grpc.StatusCode.UNAVAILABLE, "worker reservation scope could not be read")


def reject_execution(worker, env, payload, message):
    result = subprocess.run([worker, "--execute-managed-nix", json.dumps(payload)], env=env,
                            capture_output=True, text=True, timeout=10)
    assert result.returncode not in (0, 75) and message in result.stderr, result


def grant_binding(grant):
    # Lean encodes UInt64 as strings, but the unbounded assignment as a JSON number.
    return dict(request=str(grant["request_id"]), generation=str(grant["generation"]),
                operation=str(grant["operation"]), claimant=str(grant["claimant"]), assignment=grant["assignment"],
                descriptor=bytes.fromhex(grant["descriptor"][2:]).decode())


def check_dispatch(query, port, worker, env, systemctl, occurrence, grant, checked):
    lineage, scope = query("""SELECT encode(uuid_send(lineage), 'hex'), encode(identity, 'hex')
        FROM hydra_reserved_evidenced.worker_scope JOIN hydra_reserved_evidenced.slot_pool
        USING (singleton, lineage)""").split("|")
    assert len(lineage) == 32 and len(scope) == 64
    wrong_scope = ("1" if scope[0] == "0" else "0") + scope[1:]
    binding = grant_binding(grant)
    assert binding["claimant"] == "0"
    for submitted, claimant in (("", 0), (wrong_scope, 0), (scope, 1)):
        reject_command(port, binding | {"claimant": claimant}, submitted, grpc.StatusCode.FAILED_PRECONDITION,
                       "worker reservation scope or claimant did not match")

    # Replay the exact serialized request from the running packaged executor.
    unit, = checked([systemctl, "list-units", "--plain", "--no-legend", "--state=running",
                     f"hydra-executor-*-{occurrence}.service"]).splitlines()
    pid = checked([systemctl, "show", "--property=MainPID", "--value", unit.split()[0]])
    args = Path(f"/proc/{pid}/cmdline").read_bytes().split(b"\0")
    payload = json.loads(args[args.index(b"--execute-managed-nix") + 1])
    handoff = payload.get("handoff", payload)
    assert handoff["origin"] == ["hydra_reserved_evidenced", lineage]
    assert {key: handoff[key] for key in binding} == binding
    for mutation, error in (({"claimant": "1"}, "launch permission missing or ineligible"),
                            ({"origin": None}, "execution boundary belongs to another ledger")):
        changed = handoff | mutation
        reject_execution(worker, env, payload | {"handoff": changed} if "handoff" in payload else changed, error)
    return payload


def await_join(boundary, occurrence, payload, output, until):
    handoff = payload.get("handoff", payload)
    record = boundary / f"{occurrence}.quiescence"
    until(record.exists, "detached executor to record the whole action with no worker")
    joined = json.loads(record.read_bytes())
    assert joined["version"] == 2 and joined["scope"] == handoff["scope"] and joined["result"]
    assert joined["admission"] == (boundary / f"{occurrence}.decision").read_text()
    transcript = json.loads(joined["result"])
    assert transcript["work"] == handoff["work"] and transcript["derivation"] and transcript["report"]
    dependency = Path(output).read_text().splitlines()[-1]
    assert dependency.startswith("/nix/store/") and Path(dependency).read_text() == "dependency bytes"
    return dependency


def evaluation_snapshot(query, held, work):
    # Follow the producer retained by this trigger to its own grant and
    # cited journal row. The realization key belongs to a different pool.
    run, intent = held[:2]
    producer = json.loads(bytes.fromhex(run["binding"][2:]))["producer"]
    assert producer["authority"] == "fixed-writer-evaluator" and producer["profile"] == "source"
    profile = bytes(producer["journalSource"])
    decision, grant, slot = json.loads(query("""
        SELECT json_build_array(
          (SELECT row_to_json(r) FROM hydra_reserved_evaluation.recoverable_requests r),
          (SELECT row_to_json(g) FROM hydra_reserved_evaluation.recoverable_grants g),
          (SELECT row_to_json(s) FROM hydra_reserved_evaluation.slot_grants s))
    """))
    assert decision["state"] == "succeeded"
    assert decision["request_id"] == grant["request_id"] == slot["request_id"] == run["invocation"]
    assert decision["generation"] == grant["generation"] == slot["generation"] == intent["attempt"]
    assert decision["winning_operation"] == grant["operation"] == slot["operation"] == 0
    assert grant["claimant"] == 0 and grant["expected"] is None
    assert grant["assignment"] == 0 and not slot["held"]
    assert json.loads(bytes.fromhex(grant["descriptor"][2:])) == {
        "invocation": str(run["invocation"]), "attempt": str(intent["attempt"]),
        "authority": producer["authority"], "profile": producer["profile"],
        "operation": producer["operation"], "profileBinding": profile.decode(), "requiresAuthority": False,
    }
    with closing(sqlite3.connect((work / "reports.sqlite").as_uri() + "?mode=ro", uri=True)) as journal:
        (source, report, outcome), = journal.execute(
            "SELECT source, report, outcome FROM hydra_eval_attempts JOIN hydra_eval_reports USING (invocation, number) "
            "WHERE invocation = ? AND number = ? AND ordinal = ?",
            (str(run["invocation"]), str(intent["attempt"]), str(intent["ordinal"])))
    assert source == b"\0hydra.jobset-operation.v1" + bytes(producer["operation"]) + profile
    assert json.loads(outcome) == "completed"
    job = json.loads(report)
    assert job["attrPath"] == json.loads(bytes.fromhex(intent["name"][2:]))
    assert json.loads(bytes.fromhex(intent["evidence"][2:])) == {
        "derivationPath": job["drvPath"], "outputs": [["out", job["outputs"]["out"]]],
    }
    return decision, grant, slot, source, report, outcome


def publication(query):
    data = query("""SELECT row_to_json(p) FROM hydra_reserved_evidenced.publications p""")
    if data:
        return json.loads(data)


def observe_releases(query):
    # Replicate the observer with the grant. A final held=false alone could
    # hide a release followed by another charge and release.
    query("""
        CREATE TABLE public.slot_releases (prior json);
        CREATE FUNCTION public.record_release() RETURNS trigger LANGUAGE plpgsql AS $$
        BEGIN
          INSERT INTO public.slot_releases VALUES (row_to_json(OLD));
          RETURN NULL;
        END;
        $$;
        CREATE TRIGGER record_release AFTER UPDATE OF held ON hydra_reserved_evidenced.slot_grants
          FOR EACH ROW WHEN (OLD.held AND NOT NEW.held) EXECUTE FUNCTION public.record_release();
    """)


def releases(query):
    return [json.loads(row) for row in query("SELECT prior FROM public.slot_releases").splitlines()]


def check_settlement(held, completed, publication, output, work, receiver, nix, nix_store, env, checked):
    run, intent, request, grant, slot, launch = held
    assert publication["request_id"] == grant["request_id"] and publication["generation"] == grant["generation"]
    assert publication["retention_reference"][2:]
    reference = publication["native_result"]
    assert completed == [
        run, intent, request | {"state": "succeeded", "success_reference": reference}, grant, slot | {"held": False},
        launch | {"state": "retired-claimed", "quiet_evidence": "\\x" + b"whole-action-joined".hex()},
    ]
    receipt = json.loads(bytes.fromhex(reference[2:]))
    assert receipt["binding"] == grant_binding(grant)

    def closure(store):
        paths = json.loads(checked([nix, "--store", store, "path-info", "--recursive", "--json",
                                    "--json-format", "1", output], env=env))
        return {path: (data["narHash"], data["narSize"], data["references"]) for path, data in paths.items()}

    source = closure("local")
    rows = [[path, {"narHash": digest, "narSize": size, "references": sorted(set(refs))}]
            for path, (digest, size, refs) in sorted(source.items())]
    encoded = json.dumps(rows, sort_keys=True, separators=(",", ":")).encode()
    assert receipt["version"] == 2 and receipt["closureSha256"] == hashlib.sha256(encoded).hexdigest()
    assert set(source) == {output, Path(output).read_text().splitlines()[-1]}
    result = receipt["result"]
    assert result["path"] == output and result["outputName"] == "out" and result["targetStore"] == "local"
    assert result["storeDir"] == "/nix/store"
    assert result["derivationPath"] == json.loads(bytes.fromhex(intent["evidence"][2:]))["derivationPath"]
    assert (result["narHash"], result["narSize"]) == source[output][:2]
    checked([nix_store, "--store", receiver, "--gc"], env=env)
    assert closure(receiver) == source
    for path in source:
        received = work / "receiver" / path.lstrip("/")
        assert received.read_bytes() == Path(path).read_bytes()
