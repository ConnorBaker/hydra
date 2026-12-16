"""Write private configuration for one workstation and one evaluation/build host."""

import argparse
from ipaddress import IPv4Address, IPv4Network
import json
import os
from pathlib import Path
import re
import subprocess


def address(value):
    ip = IPv4Address(value)
    if not any(ip in IPv4Network(block) for block in ("10.0.0.0/8", "172.16.0.0/12", "192.168.0.0/16", "127.0.0.0/8")):
        raise ValueError("use a private IPv4 or loopback address")
    return str(ip)


def write(file, value):
    with file.open("x") as output:
        json.dump(value, output, indent=2)
        output.write("\n")


def journal(value):
    if not re.fullmatch("hydra-journal-v1:[0-9a-f]{64}", value):
        raise ValueError("invalid evaluator journal identity")
    return value


def evaluator(root, source, executable):
    config = {"journal": str(root / "reports.sqlite"), "profiles": [source | {"key": "jobs"}]}
    setup = root / "provision.json"
    write(setup, config)
    identity = journal(subprocess.check_output([executable, "--provision-journal", setup], text=True).strip())
    write(root / "evaluator.json", config | {"prelaunchAuthority": identity})
    setup.unlink()
    print(identity)


def controller(root, source, host, identity):
    selection = {"name": ["greeting"], "output": "out"}
    capacity = {
        "pool": "demo",
        "resourceLimits": [{"name": name, "maximum": 1} for name in ("eval", "build")],
        "ledger": str(root / "ledger.sqlite"),
    }
    registry = str(root / "registry.sqlite")
    producer = {"host": host, "port": 18060, "authority": identity}
    worker = {"host": host, "port": 18070, "claimant": "19", "timeoutMs": 60000}
    evaluation = {
        "worker": "producer", "claimant": "7", "operation": "17",
        "demand": [{"name": "eval", "units": 1}],
    }
    placement = {
        "id": "one", "worker": "native", "claimant": worker["claimant"], "operation": "29",
        "profile": "builder", "targetStore": "daemon", "demand": [{"name": "build", "units": 1}],
    }
    write(root / "gateway.json", {
        "tools": {"store": "daemon"},
        "jobsets": [source | {"project": "demo", "name": "hello", "selections": [selection]}],
        "remote": {
            "evaluator": producer,
            "profiles": [{"project": "demo", "jobset": "hello", "profile": "jobs"}],
            "registry": {"backend": "sqlite", "database": registry},
            "namedQueue": capacity | {"evaluationPlacement": evaluation, "resultWorkers": [worker],
                                      "readRouteChecks": True, "readCapacity": True},
        },
    })
    write(root / "queue.json", capacity | {
        "registrations": registry,
        "evaluationScopes": ['["demo","hello"]'],
        "evaluators": [producer | {
            "claimant": evaluation["claimant"], "trustDirectSuccess": True, "enablePrelaunch": True,
        }],
        "materialization": {"selections": [selection | {
            "authority": identity, "profile": "jobs", "originStore": "daemon",
            "storeDir": "/nix/store", "placements": [placement],
        }]},
        "realizationWorkers": [worker],
    })
    write(root / "deployment.json", {
        "gateway": "gateway.json", "scheduler": "queue.json", "stateDirectory": ".",
        "readSchedulerRoster": True, "webPort": 3003, "gatewayPort": 8093,
    })


def authority(root, scheduler):
    config = root / "queue.json"
    pins = json.loads(subprocess.check_output([scheduler, "named-pins", config], text=True))
    queue = json.loads(config.read_text())
    write(root / "authority.json", {
        "history": pins["history"], "scope": pins["scope"],
        "ledger": {
            "backend": "named-sqlite", "database": queue["ledger"], "pool": queue["pool"],
            "resourceLimits": queue["resourceLimits"], "durableLaunches": True,
            "claimant": queue["realizationWorkers"][0]["claimant"],
        },
    })
    print(pins["history"], pins["scope"])


def worker(root, host, history, scope):
    if not all(re.fullmatch("[0-9a-f]{64}", pin) for pin in (history, scope)):
        raise ValueError("expected history and scope in hexadecimal")
    write(root / "worker.json", {
        "enableRouteCheck": True,
        "namedAuthority": {
            "host": host, "port": 18075, "claimant": "19", "history": history, "scope": scope,
            "trustDirectSuccess": True,
        },
        "launchScopes": [{
            "key": "builder", "originStore": "daemon", "targetStore": "daemon",
            "storeDir": "/nix/store", "systems": ["builtin"],
        }],
    })


def main():
    parser = argparse.ArgumentParser(prog="hydra-init-two-hosts")
    for arg in ("source", "evaluator", "scheduler"):
        parser.add_argument(arg, help=argparse.SUPPRESS)
    commands = parser.add_subparsers(dest="role", required=True)
    for role in ("evaluator", "controller", "authority", "worker"):
        command = commands.add_parser(role)
        command.add_argument("directory", type=Path)
        if role == "controller":
            command.add_argument("worker_ip", type=address)
            command.add_argument("journal", type=journal)
        if role == "worker":
            command.add_argument("controller_ip", type=address)
            command.add_argument("history")
            command.add_argument("scope")
    args = parser.parse_args()
    source = {"source": args.source, "evaluationArgs": ["--impure", "--workers", "1", "--eval-store", "daemon"]}
    os.umask(0o077)
    try:
        root = args.directory.resolve()
        if args.role in ("evaluator", "controller"):
            root.mkdir(mode=0o700, parents=True)
        if root.stat().st_uid != os.getuid() or root.stat().st_mode & 0o077:
            raise ValueError("expected a private directory owned by the current user")
        if args.role == "evaluator":
            evaluator(root, source, args.evaluator)
        elif args.role == "controller":
            controller(root, source, args.worker_ip, args.journal)
        elif args.role == "authority":
            authority(root, args.scheduler)
        else:
            worker(root, args.controller_ip, args.history, args.scope)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
