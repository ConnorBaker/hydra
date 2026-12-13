"""Initialize a new, local two-evaluator comparison from the scheduled example."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess


def write(path, value):
    path.write_text(json.dumps(value, indent=2) + "\n")


def provision(evaluator, path, settings):
    write(path, settings)
    authority = subprocess.check_output([evaluator, "--provision-journal", path], text=True).strip()
    if not re.fullmatch(r"hydra-journal-v1:[0-9a-f]{64}", authority):
        raise ValueError("unexpected journal authority from the evaluator")
    write(path, settings | {"prelaunchAuthority": authority})
    return authority


def initialize(templates, evaluator, directory, two_builders=False):
    def read(role):
        return json.loads((templates / f"scheduled-{role}.json").read_text())

    gateway, producer, worker, queue = map(read, ["gateway", "evaluator", "worker", "queue"])
    example = Path("examples/evaluator-comparison")
    # The new deployment has a different working directory. Preserve the
    # checked-out greeting and the exact same source string on both sides.
    for entry in gateway["jobsets"] + producer["profiles"]:
        entry["source"] = str((example / entry["source"]).resolve(strict=True))

    # Never adopt an earlier deployment, including an interrupted setup.
    directory.mkdir(mode=0o700, parents=True)
    state = directory.resolve(strict=True) / "state"
    state.mkdir(mode=0o700)
    files = ["evaluator-1.json", "evaluator-2.json"]
    primary, secondary = (
        provision(evaluator, directory / name, producer | {"journal": str(state / f"{Path(name).stem}.sqlite")})
        for name in files
    )
    if primary == secondary:
        raise ValueError("distinct evaluator journals required")

    remote = gateway["remote"]
    named = remote["namedQueue"]
    remote["registry"]["database"] = queue["registrations"] = "state/registry.sqlite"
    named["ledger"] = queue["ledger"] = worker["ledger"]["database"] = "state/ledger.sqlite"
    limits = queue["resourceLimits"] + [{"name": "eval2", "maximum": 1}]
    if two_builders:
        limits.append({"name": "build2", "maximum": 1})
    for owner in [queue, named, worker["ledger"]]:
        owner["resourceLimits"] = limits

    first = remote["evaluator"] | {"authority": primary}
    second = first | {"authority": secondary, "port": 50063}
    remote["evaluator"] = first
    remote["retainedEvaluators"] = [second]
    placement = named.pop("evaluationPlacement")
    named["evaluationPlacements"] = [
        placement | {"authority": primary},
        {"authority": secondary, "worker": "second-producer", "operation": "18",
         "claimant": "8", "demand": [{"name": "eval2", "units": 1}]},
    ]
    route, = queue["evaluators"]
    queue["evaluators"] = [
        route | endpoint | {"claimant": offer["claimant"], "enablePrelaunch": True}
        for endpoint, offer in zip([first, second], named["evaluationPlacements"], strict=True)
    ]
    rules = queue["materialization"]["selections"]
    deployment = {
        "stateDirectory": "state",
        "gateway": "scheduled-gateway.json",
        "evaluators": files,
        "scheduler": "scheduled-queue.json",
        "allowUnsettledWorker": True,
        "webPort": 3002,
        "gatewayPort": 8091,
    }
    if two_builders:
        for rule in rules:
            first_build, = rule["placements"]
            rule["placements"].append(first_build | {
                "id": "two", "worker": "second-builder", "operation": "30", "claimant": "20",
                "demand": [{"name": "build2", "units": 1}],
            })
        first_route, = queue["realizationWorkers"]
        queue["realizationWorkers"].append(first_route | {"port": 50073, "claimant": "20"})
        named.update(readCapacity=True, readActivities=True,
                     resultWorkers=[r | {"timeoutMs": 1000} for r in queue["realizationWorkers"]])
        endpoint = {"host": "127.0.0.1", "port": 50080}
        queue.update(remotePlanner=endpoint, reportAuthority=queue["pool"])
        deployment.update(planner=endpoint | {"backend": "highs"}, readSchedulerRoster=True,
                          workers=["scheduled-worker.json", "second-worker.json"])
        worker["recordActivities"] = True
        write(directory / "second-worker.json", worker | {"ledger": worker["ledger"] | {"claimant": "20"}})
    else:
        deployment["worker"] = "scheduled-worker.json"

    queue["materialization"]["selections"] = [
        rule | {"authority": authority} for authority in [primary, secondary] for rule in rules
    ]

    write(directory / "scheduled-gateway.json", gateway)
    write(directory / "scheduled-worker.json", worker)
    write(directory / "scheduled-queue.json", queue)
    path = directory / "deployment.json"
    write(path, deployment)
    print(path)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(prog="hydra-init-evaluator-comparison")
    parser.add_argument("templates", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("evaluator", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("directory", type=Path, help="new private directory for configuration and state")
    parser.add_argument("--two-builders", action="store_true", help="use HiGHS and two local realization workers")
    args = parser.parse_args()
    os.umask(0o077)
    try:
        initialize(args.templates, args.evaluator, args.directory, args.two_builders)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
