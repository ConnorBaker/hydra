"""Paired local placements with independent queue state and shared guest caches."""
from contextlib import ExitStack, closing
import hashlib
import json
import os
from pathlib import Path
import resource
import socket
import sqlite3
import subprocess
import sys
import time


def meter(argv):
    # A fresh wrapper for each launch. Record duplicates even if the child fails.
    root = Path(os.environ["HOME"])
    with (root / "launches").open("a") as log:
        print(json.dumps(argv), file=log)
    start = time.monotonic_ns()
    child = subprocess.run(argv)
    elapsed = time.monotonic_ns() - start
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    with (root / "cost.json").open("x") as log:
        json.dump({"wallNs": elapsed, "userSeconds": usage.ru_utime,
                   "systemSeconds": usage.ru_stime, "maxRssKiB": usage.ru_maxrss}, log)
    return child.returncode


def write(path, content):
    path.write_text(json.dumps(content))
    return path


def rows(database, sql):
    with closing(sqlite3.connect(f"file:{database}?mode=ro", uri=True)) as db:
        return db.execute(sql).fetchall()


def serve(stack, root, port, command):
    root.mkdir()
    env = os.environ | {"HOME": str(root), "XDG_CACHE_HOME": str(root / "cache"),
                        "IETS_CACHE": "false", "IETS_PROGRESS": "false", "IETS_OFFLINE": "1"}
    log = stack.enter_context((root / "service.log").open("w"))
    process = stack.enter_context(subprocess.Popen(
        [*command, f"127.0.0.1:{port}"], env=env, stdout=log, stderr=subprocess.STDOUT))
    stack.callback(process.kill)
    deadline = time.monotonic() + 15
    while process.poll() is None and time.monotonic() < deadline:
        try:
            with socket.create_connection(("127.0.0.1", port), timeout=0.2):
                return
        except OSError:
            time.sleep(0.05)
    raise RuntimeError((root / "service.log").read_text())


def trial(stack, tools, profile, root, advised, forecast):
    registry, ledger = root / "registry", root / "ledger"
    [(binding,)] = rows(registry, "SELECT binding FROM hydra_jobset_runs")
    offers = json.loads(binding)["placements"]
    assert [o["worker"] for o in offers] == ["A", "B"]
    chosen, other = (offers[1], offers[0]) if advised else offers
    worker = chosen["worker"]
    routes = []
    serve(stack, root / "planner", 50056, [tools["scheduler"]])
    for port, offer in enumerate(offers, 50060):
        name = offer["worker"]
        config = write(root / f"{name}.json", {
            "sqlite": tools["sqlite"], "iets": tools["producer"],
            "journal": str(root / name / "journal"), "profiles": [profile],
        })
        serve(stack, root / name, port, [tools["evaluator"], config])
        # This closed workload waits for Iets and launches no builds.
        routes.append({"host": "127.0.0.1", "port": port, "authority": name,
                       "claimant": offer["claimant"], "trustDirectSuccess": True})
    queue = {
        "pool": "measurement", "sqlite": tools["sqlite"], "ledger": str(ledger),
        "resourceLimits": [{"name": "eval", "maximum": 1}],
        "registrations": str(registry), "evaluationScopes": ["jobs"], "evaluators": routes,
        "reportAuthority": root.name,
        "remotePlanner": {"host": "127.0.0.1", "port": 50056, "timeoutMs": 10000},
    }
    if advised:
        queue["forecast"] = str(write(root / "forecast.json", forecast))
    schedule = write(root / "queue.json", queue)

    def once(action):
        return subprocess.check_output([tools["scheduler"], action, schedule, "--once"],
                                       timeout=30, text=True)

    def grant(held):
        [(request, generation, operation, claimant, assignment, charged, descriptor)] = rows(
            ledger, "SELECT request_id,generation,operation,claimant,assignment,slot_held,descriptor "
                    "FROM hydra_resource_reserved_grants")
        assert (request, generation, operation, claimant, assignment, charged) == (
            "1", "0", chosen["operation"], chosen["claimant"], "0", held)
        assert json.loads(descriptor) == {"work": chosen["descriptor"], "demand": [{"name": "eval", "units": 1}]}

    journal = root / worker / "journal"
    assert not ledger.exists()
    start = time.monotonic_ns()
    lines = once("reconcile")
    reconciled = time.monotonic_ns()
    grant(1)
    observed = time.monotonic_ns()
    once("execute-evaluations")
    deadline = time.monotonic() + 45
    while not rows(journal, "SELECT 1 FROM hydra_eval_attempts WHERE outcome IS NOT NULL"):
        if time.monotonic() >= deadline:
            raise TimeoutError((root / worker / "service.log").read_text())
        time.sleep(0.01)
    sealed = time.monotonic_ns()

    events = [json.loads(line) for line in lines.splitlines()]
    [plan] = [e for e in events if e["event"] == "planning" and e["readyRequests"]]
    assert plan["mode"] == "remote" and plan["status"] == "proposed", plan
    assert plan.get("phaseAdvice") == ("changed" if advised else None), plan
    assert plan["resources"] == [{"name": "eval", "limit": "1", "held": "0"}], plan
    assert plan["selections"] == [{"machine": worker, "alternative": worker, "request": "1",
                                   "generation": "0", "operation": chosen["operation"],
                                   "kind": "evaluation", "charges": ["1"]}], plan
    [receipt] = [e for e in events if e.get("stage") == "submission"]
    assert receipt["status"] == "grantReceipt" and receipt["source"] == "authority"
    assert (receipt["request"], receipt["generation"], receipt["operation"], receipt["assignment"]) == (
        "1", "0", chosen["operation"], "0")
    once("execute-evaluations")  # Observe completion and settle.
    grant(0)
    once("reconcile")  # An idle sweep after settlement must preserve the one grant and launch.
    once("execute-evaluations")
    grant(0)
    assert rows(ledger, "SELECT state,winning_operation FROM hydra_resource_reserved_requests") == [
        ("succeeded", chosen["operation"])]
    assert not rows(root / other["worker"] / "journal", "SELECT * FROM hydra_eval_attempts")
    assert not (root / other["worker"] / "launches").exists()
    [command] = (root / worker / "launches").read_text().splitlines()
    assert json.loads(command) == [tools["iets"], "eval-jobs", *profile["evaluationArgs"], profile["source"]]
    work = json.loads(chosen["descriptor"])
    assert work["authority"] == worker
    source = b"\0hydra.jobset-operation.v1" + bytes(work["operation"]) + work["profileBinding"].encode()
    assert rows(journal, "SELECT invocation,number,source,next_ordinal,outcome FROM hydra_eval_attempts") == [
        ("1", "0", source, "1", b'"completed"')]
    [(ordinal, raw)] = rows(journal, "SELECT ordinal,report FROM hydra_eval_reports")
    result = json.loads(raw)
    assert ordinal == "0" and result["attrPath"] == ["job"] and result["system"] == tools["system"]
    assert result["drvPath"] and result["outputs"]["out"]
    return binding, {key: result[key] for key in ("attrPath", "name", "system", "drvPath", "outputs")}, {
        "trial": root.name, "forecast": advised, "worker": worker, "operation": chosen["operation"],
        "assignment": 0, "phaseAdvice": plan.get("phaseAdvice"), "planningMs": plan["elapsedMs"],
        "reconcileNs": reconciled - start, "observedGrantToSealNs": sealed - observed,
        "producer": json.loads((root / worker / "cost.json").read_text()),
    }


def main(tools, root):
    if not __debug__:
        raise RuntimeError("measurement requires Python assertions")
    root.mkdir()
    order = [False, True, True, False]
    paths = [root / str(i) for i in range(len(order))]
    for path in paths:
        path.mkdir()
    profile = {"key": "hash", "source": tools["source"],
               "evaluationArgs": ["--workers", "1", "--max-memory-size", "1024", "--no-instantiate"]}
    subprocess.run([tools["lean"], "-DwarningAsError=true", "--run", tools["seed"],
                    tools["sqlite"], tools["producer"], write(root / "profile.json", profile),
                    *(path / "registry" for path in paths)], check=True, timeout=60)
    forecast = {
        "resources": [{"name": "load A", "limit": 1, "held": 1}, {"name": "load B", "limit": 1, "held": 0}],
        "offers": [{"request": "1/0", "kind": "evaluation", "machine": name,
                    "alternative": name, "charges": vector} for name, vector in [("A", [1, 0]), ("B", [0, 1])]],
    }
    digest = "seed"
    for _ in range(tools["iterations"]):
        digest = hashlib.sha256(digest.encode()).hexdigest()
    trials = []
    for path, advised in zip(paths, order):
        with ExitStack() as stack:
            binding, result, sample = trial(stack, tools, profile, path, advised, forecast)
        assert result["name"] == "measured-" + digest
        if not trials:
            original = binding, result
        assert (binding, result) == original
        trials.append(sample)
    print(json.dumps({
        "tools": tools, "profile": profile, "result": result, "forecast": forecast, "trials": trials,
        "offerOrder": ["A", "B"],
        "conditions": "Off/on then on/off. Fresh processes, registry, ledger, journals and homes. Shared guest OS caches.",
        "scope": "Two logical workers on one VM. Synthetic forecast, no measured contention. Evaluation only.",
        "limits": "Worker choice varies with advice. Costs cannot isolate advice overhead or establish a speedup.",
        "timing": "Planning includes validation. Reconcile includes CLI startup. Grant read to observed seal includes dispatch and polling.",
        "producerCost": "Child wall time and RUSAGE_CHILDREN including waited descendants. Linux max RSS is not aggregate memory.",
    }))


if __name__ == "__main__":
    if sys.argv[1] == "--meter":
        sys.exit(meter(sys.argv[2:]))
    main(json.loads(Path(sys.argv[1]).read_text()), Path(sys.argv[2]))
