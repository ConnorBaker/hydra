"""Independent evaluator and builder placement through the gateway's HTTP API."""

import json
from pathlib import Path
import runpy
import sys


def configure(config, queue, authority, producer, builder):
    """Two eligible journal authorities, two eligible worker claimants, one store."""
    remote = config["remote"]
    scheduled = remote["namedQueue"]
    first = scheduled.pop("evaluationPlacement")
    queue["evaluators"].append(queue["evaluators"][0] | {"authority": authority, "port": producer, "claimant": "8"})
    remote["retainedEvaluators"] = [{"authority": authority, "host": "127.0.0.1", "port": producer}]
    scheduled["evaluationPlacements"] = [
        first | {"authority": remote["evaluator"]["authority"]},
        {"authority": authority, "claimant": "8", "operation": "18", "worker": "second-evaluator",
         "demand": [{"name": "eval2", "units": 1}]},
    ]
    queue["resourceLimits"].extend([{"name": "eval2", "maximum": 1}, {"name": "build2", "maximum": 1}])
    rules = queue["materialization"]["selections"]
    placements = rules[0]["placements"]
    placements.append(placements[0] | {"id": "two", "worker": "second-builder", "operation": "30",
                                       "claimant": "20", "demand": [{"name": "build2", "units": 1}]})
    rules.append(rules[0] | {"authority": authority})
    queue["realizationWorkers"].append({"host": "127.0.0.1", "port": builder, "claimant": "20"})
    scheduled["resultWorkers"] = queue["realizationWorkers"]


def exercise(config, queue, journals, drv, output, rows, once, wait_for, request, stop_worker):
    ledger, registry = queue["ledger"], queue["registrations"]
    job = config["jobsets"][0]
    selection, = job["selections"]
    evaluations = config["remote"]["namedQueue"]["evaluationPlacements"]
    builders = queue["materialization"]["selections"][0]["placements"]
    alternate = config["remote"]["profiles"][0].get("nixEvalJobs")
    profile = {"profile": "jobs", "source": job["source"], "evaluationArgs": job["evaluationArgs"],
               "executable": alternate or config["tools"]["iets"]}
    if alternate:
        profile["bindingDescriptor"] = {"nixEvalJobs": alternate}

    def latest():
        return request()["jobset"]["latest"]

    def grant(key, offer, held):
        (row,) = rows(ledger, f"""
            SELECT operation, claimant, assignment, slot_held, CAST(resource AS TEXT), units, descriptor
            FROM hydra_resource_reserved_grants JOIN hydra_resource_reserved_charges
            USING(request_id, generation, operation)
            JOIN hydra_grant_proposals USING(request_id, generation, operation, claimant, descriptor)
            WHERE scope=CAST('queue' AS BLOB) AND hydra_grant_proposals.expected IS NULL
              AND hydra_resource_reserved_grants.expected IS NULL AND receipt=assignment
              AND request_id='{key}' AND generation='0'""")
        assert row[:6] == (offer["operation"], offer["claimant"], "0", held, offer["demand"][0]["name"], 1), row
        envelope = json.loads(row[6])
        assert envelope["demand"] == offer["demand"]
        return envelope["work"]

    def binding(i):
        (row,) = rows(registry, f"SELECT scope,trigger,submission,binding FROM hydra_jobset_runs WHERE invocation={i}")
        assert row[:3] == (b'["demo","native"]', f"place-{i}".encode(), b"false")
        launch = json.loads(row[3])
        assert launch["evaluationPlacements"] == evaluations and "evaluationPlacement" not in launch
        assert launch["arguments"] == [*job["evaluationArgs"], job["source"]] and launch["selections"] == [selection]
        producer = launch["producer"]
        assert producer["authority"] is None and len(producer["operation"]) == 32
        assert json.loads(bytes(producer["journalSource"])) == profile
        return producer

    def post(i, replay=False):
        got = request(f"place-{i}")
        assert isinstance(got.get("epoch"), str) and got["epoch"], got
        assert {k: v for k, v in got.items() if k != "epoch"} == {
            "accepted": True, "durable": True, "replayed": replay, "runId": i,
        }

    def reserve(i, winner):
        post(i)
        run = latest()
        assert run["id"] == i and run["evaluation"]["status"] == "pending", run
        assert "Awaiting an evaluator grant" in run["evaluation"]["message"], run
        once("reconcile")
        producer = binding(i)
        offer = evaluations[winner]
        assert json.loads(grant(i, offer, 1)) == {
            "invocation": str(i), "attempt": "0", "authority": offer["authority"], "requiresAuthority": True,
            "profile": "jobs", "profileBinding": bytes(producer["journalSource"]).decode(),
            "operation": producer["operation"],
        }
        for journal in journals:
            assert not rows(journal, f"SELECT 1 FROM hydra_eval_attempts WHERE invocation='{i}'")

    def settle(kind, ids):
        def done():
            once("execute-" + kind)
            return all(rows(ledger, f"""SELECT state,slot_held FROM hydra_resource_reserved_requests
                JOIN hydra_resource_reserved_grants USING(request_id,generation)
                WHERE request_id='{key}' AND winning_operation=operation""") == [("succeeded", 0)] for key in ids)
        wait_for(done, f"{kind} released {ids}")

    def materialize(*ids):
        settle("evaluations", ids)

        def selected():
            if all(rows(registry, f"SELECT 1 FROM hydra_realization_intents WHERE invocation='{i}'") for i in ids):
                return True
            once("execute-evaluations")
            return False
        wait_for(selected, f"selected reports for {ids}")
        once("reconcile")

    def inspect(i, winner):
        producer = binding(i)
        source = b"\0hydra.jobset-operation.v1" + bytes(producer["operation"] + producer["journalSource"])
        attempt = f"WHERE invocation='{i}'"
        assert not rows(journals[1 - winner], f"SELECT 1 FROM hydra_eval_attempts {attempt}")
        (row,) = rows(journals[winner], f"""SELECT number,source,next_ordinal,outcome IS NOT NULL,ordinal,report
            FROM hydra_eval_attempts JOIN hydra_eval_reports USING(invocation,number) {attempt}""")
        assert row[:5] == ("0", source, "1", 1, "0")
        report = json.loads(row[5])
        assert report["attrPath"] == ["job"] and report["drvPath"] == drv and report["outputs"] == {"out": str(output)}
        ((encoded, evidence),) = rows(registry, f"SELECT request_id,evidence FROM hydra_realization_intents {attempt}")
        intent = json.loads(evidence)
        offer = evaluations[winner]
        grant(i, offer, 0)
        assert intent["headlessReport"] == selection | {
            "authority": offer["authority"], "invocation": str(i), "attempt": "0", "binding": source.hex(),
            "operation": offer["operation"], "assignment": "0", "ordinal": "0", "derivation": drv,
            "outputs": [["out", str(output)]], "originStore": config["tools"]["store"],
        }
        key = str(2**63 + encoded)
        for actual, expected in zip(intent["placements"], builders, strict=True):
            assert all(actual[k] == expected[k] for k in ("id", "worker", "operation", "claimant", "demand"))
            assert actual["descriptor"].startswith("hydra-realization:1:")
            assert json.loads(actual["descriptor"].removeprefix("hydra-realization:1:")) == {
                "derivationPath": drv, "outputName": "out", "outputPath": str(output), "profile": expected["profile"],
                "originStore": config["tools"]["store"], "targetStore": expected["targetStore"],
                "storeDir": config["tools"]["storeDir"],
            }
        return key, intent["placements"]

    def check_result(i, claimant):
        run = latest()
        assert run["id"] == i and run["status"] == "succeeded" and run["evaluation"]["status"] == "succeeded", run
        result, = run["builds"]
        assert result["status"] == "succeeded" and result["selection"] == selection and result["derivationPath"] == drv
        assert result["reportedPath"] == str(output) and result["publication"] is None
        assert result["worker"] == (f"claimant {claimant}" if claimant else None), result
        assert result["outputPath"] == (str(output) if claimant else None), result

    # Pause between real scheduler commands to hold the preferred resource.
    reserve(1, 0)
    reserve(2, 1)
    grant(1, evaluations[0], 1)
    materialize(1, 2)
    pair = [inspect(1, 0), inspect(2, 1)]
    settle("realizations", [key for key, _ in pair])
    assert output.read_text() == "realized"
    wait_for(lambda: latest()["status"] == "succeeded", "second evaluation accounted")
    wins = []
    for key, offers in pair:
        ((claimant,),) = rows(ledger, f"SELECT claimant FROM hydra_resource_reserved_grants WHERE request_id='{key}'")
        offer, = [o for o in offers if o["claimant"] == claimant]
        assert grant(key, offer, 0) == offer["descriptor"]
        wins.append(claimant)
    assert sorted(wins) == ["19", "20"]
    check_result(2, wins[1])
    post(2, replay=True)
    once("reconcile")
    assert inspect(2, 1) == pair[1]
    check_result(2, wins[1])

    # Hold only the preferred realization. Both new evaluations can use the first journal.
    reserve(3, 0)
    materialize(3)
    third, first = inspect(3, 0)
    assert grant(third, first[0], 1) == first[0]["descriptor"]
    reserve(4, 0)
    materialize(4)
    fourth, second = inspect(4, 0)
    assert grant(third, first[0], 1) == first[0]["descriptor"]
    assert grant(fourth, second[1], 1) == second[1]["descriptor"]
    settle("realizations", [third, fourth])
    wait_for(lambda: latest()["status"] == "succeeded", "fourth evaluation accounted")
    check_result(4, "20")
    stop_worker("20")
    check_result(4, None)

    def snapshot():
        return [rows(db, f"SELECT * FROM {table} ORDER BY request_id") for db, table in (
            (registry, "hydra_realization_intents"), (ledger, "hydra_resource_reserved_grants"),
            (ledger, "hydra_resource_worker_launches"))] + [
            rows(registry, "SELECT * FROM hydra_jobset_runs ORDER BY invocation"),
            *(rows(journal, "SELECT * FROM hydra_eval_attempts ORDER BY invocation") for journal in journals)]
    before = snapshot()
    assert list(map(len, before)) == [4, 8, 4, 4, 3, 1]
    for i in range(1, 5):
        post(i, replay=True)
    once("reconcile")
    assert snapshot() == before
    check_result(4, None)
    print("Named placements", profile["executable"], "evaluators 7 8 7 7, builders", *wins, "19 20", flush=True)


if __name__ == "__main__":
    fixture = runpy.run_path(sys.argv[1])["fixture"]
    for name, alternate in (("iets", None), ("nej", sys.argv[-2])):
        work = Path(sys.argv[-1]) / f"placements-{name}"
        work.mkdir()
        fixture(*sys.argv[2:-2], work, competition=(configure, exercise), alternate=alternate)
