"""Supervise a local Hydra deployment using its packaged role entry points."""

import argparse
import fcntl
import http.client
import json
import os
import re
import signal
import socket
import stat
import subprocess
import sys
import time
from contextlib import ExitStack
from pathlib import Path
from tempfile import TemporaryDirectory

LOOPBACK = "127.0.0.1"
JOURNAL_PREFIX = "hydra-journal-v1:"
STARTUP_SECONDS = 30
SHUTDOWN_SECONDS = 5


class DeploymentError(Exception):
    pass


def object_value(value, field):
    if not isinstance(value, dict):
        raise DeploymentError(f"{field} requires an object")
    return value


def read_config(path):
    with path.open() as config:
        return object_value(json.load(config), str(path))


def config_path(root, value, field):
    if not isinstance(value, str) or not value:
        raise DeploymentError(f"{field} requires a path")
    return (root / value).resolve()


def absolute_role_path(root, value, field):
    resolved = config_path(root, value, field)
    if not Path(value).is_absolute():
        raise DeploymentError(f"{field} requires an absolute path")
    return resolved


def port(value, field):
    if type(value) is not int or not 0 < value < 65536:
        raise DeploymentError(f"{field} requires an integer between 1 and 65535")
    return value


def local_port(route, label):
    route = object_value(route, label)
    if route.get("host") != LOOPBACK:
        raise DeploymentError(f"{label}.host must be {LOOPBACK} for a bundled role")
    return port(route.get("port"), f"{label}.port")


def ensure_port_free(number):
    with socket.socket() as probe:
        probe.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        try:
            probe.bind((LOOPBACK, number))
        except OSError as error:
            raise DeploymentError(f"cannot claim {LOOPBACK}:{number}: {error.strerror}") from error


def scheduler_routes(queue, field):
    routes = queue.get(field)
    if not isinstance(routes, list) or not routes:
        raise DeploymentError(f"scheduler {field} requires a nonempty array")
    return [object_value(route, f"scheduler {field} entry") for route in routes]


def scheduler_route(queue, field, key, value):
    matches = [route for route in scheduler_routes(queue, field) if route.get(key) == value]
    if not isinstance(value, str) or not value or len(matches) != 1:
        raise DeploymentError(f"scheduler {field} requires one route for {key} {value!r}")
    return matches[0]


def named_capacity(config):
    limits = config.get("resourceLimits")
    if not isinstance(limits, list) or not limits:
        raise DeploymentError("named capacity requires nonempty resourceLimits")
    # Limit order has no significance to the shared ledger.
    return config.get("pool"), sorted(json.dumps(item, sort_keys=True) for item in limits)


def resolve_databases(root, config, *fields):
    # Role commands require absolute SQLite paths. Resolve relative references
    # against the deployment, even when its role files are Nix store symlinks.
    changed = False
    for field in fields:
        owner = config
        *keys, leaf = field.split(".")
        for key in keys:
            owner = object_value(owner.get(key), field)
        value = owner.get(leaf)
        path = config_path(root, value, field)
        if not Path(value).is_absolute():
            owner[leaf] = str(path)
            changed = True
    return changed


def check_scheduler(root, remote, queue):
    registry = object_value(remote.get("registry"), "gateway remote.registry")
    named = object_value(remote.get("namedQueue"), "gateway remote.namedQueue")
    registrations = absolute_role_path(root, queue.get("registrations"), "scheduler registrations")
    ledger = absolute_role_path(root, queue.get("ledger"), "scheduler ledger")
    if registry.get("backend") != "sqlite" or registrations != absolute_role_path(
        root, registry.get("database"), "gateway remote.registry.database"
    ):
        raise DeploymentError("the scheduler and gateway must share the SQLite registration database")
    if ledger != absolute_role_path(root, named.get("ledger"), "gateway remote.namedQueue.ledger") or (
        named_capacity(queue) != named_capacity(named)
    ):
        raise DeploymentError("the scheduler and gateway must share the named ledger, pool and resource limits")

    scheduler_routes(queue, "realizationWorkers")


def check_evaluator_authorities(remote, queue):
    # Both services validate all configured routes, including those outside current placements.
    routes = scheduler_routes(queue, "evaluators") if queue is not None else []
    if isinstance(remote, dict):
        if remote.get("evaluator") is not None:
            routes.append(remote["evaluator"])
        retained = remote.get("retainedEvaluators", [])
        if not isinstance(retained, list):
            raise DeploymentError("remote.retainedEvaluators requires an array")
        routes.extend(retained)
    for route in routes:
        authority = object_value(route, "evaluator route").get("authority")
        # Match Lean's trimAscii without changing the identity used for routing.
        if not isinstance(authority, str) or not authority.strip(" \t\r\n"):
            raise DeploymentError("each evaluator route requires a nonblank authority")


def evaluation_routes(remote, queue):
    named = remote["namedQueue"]
    primary = object_value(remote.get("evaluator"), "gateway remote.evaluator")
    alternatives = "evaluationPlacements" in named
    if alternatives:
        placements = named["evaluationPlacements"]
        if "evaluationPlacement" in named or not isinstance(placements, list) or not placements:
            raise DeploymentError("configure only a nonempty namedQueue.evaluationPlacements array")
        routes = [primary] + remote.get("retainedEvaluators", [])
    else:
        placement = object_value(named.get("evaluationPlacement"), "namedQueue.evaluationPlacement")
        placements = [placement | {"authority": primary.get("authority")}]
        routes = [primary]

    offered = {}
    for placement in placements:
        authority = object_value(placement, "evaluation placement").get("authority")
        route = scheduler_route(queue, "evaluators", "authority", authority)
        protected = authority.startswith(JOURNAL_PREFIX)
        if (alternatives or protected) and not re.fullmatch(JOURNAL_PREFIX + "[0-9a-f]{64}", authority):
            raise DeploymentError("expected a provisioned evaluator journal authority")
        matches = [endpoint for endpoint in routes if endpoint.get("authority") == authority]
        if authority in offered or len(matches) != 1:
            raise DeploymentError("each offered authority requires one placement and one gateway endpoint")
        endpoint = matches[0]
        claimant = placement.get("claimant")
        if not isinstance(claimant, str) or not claimant or route.get("claimant") != claimant:
            raise DeploymentError("the scheduler and gateway must agree on the evaluator claimant")
        number = port(route.get("port"), "scheduler evaluator port")
        host = route.get("host")
        if not isinstance(host, str) or not host or host != endpoint.get("host") or (
            number != port(endpoint.get("port"), "gateway evaluator port")
        ):
            raise DeploymentError("the scheduler and gateway must agree on the evaluator endpoint")
        if (route.get("enablePrelaunch") is True) != protected:
            raise DeploymentError("scheduler enablePrelaunch must match the provisioned evaluator authority")
        offered[authority] = endpoint
    return offered


def bundled_evaluators(root, config, remote, queue):
    # The gateway checks profile compatibility. Bind each local producer to
    # its own configured authority here, independently of configuration order.
    offered = evaluation_routes(remote, queue) if queue is not None else {}
    named = remote.get("namedQueue")
    alternatives = isinstance(named, dict) and "evaluationPlacements" in named
    if "evaluators" in config:
        files = config["evaluators"]
        if "evaluator" in config or not alternatives or not offered:
            raise DeploymentError("deployment.evaluators requires a scheduler and evaluationPlacements only")
        if not isinstance(files, list) or len(files) != len(offered):
            raise DeploymentError("bundle one evaluator configuration per offered authority")
        services = []
        paths = set()
        for file in files:
            path = config_path(root, file, "evaluators entry")
            producer = read_config(path)
            authority = producer.get("prelaunchAuthority")
            if not isinstance(authority, str) or authority not in offered:
                raise DeploymentError("each bundled evaluator must match a distinct offered journal authority")
            journal = absolute_role_path(root, producer.get("journal"), "evaluator journal")
            if journal.exists():
                info = journal.stat()
                journal = (info.st_dev, info.st_ino)
            if journal in paths:
                raise DeploymentError("bundled evaluators require separate journals")
            paths.add(journal)
            number = local_port(offered.pop(authority), "gateway evaluator route")
            services.append((path, number))
        return services
    if "evaluator" not in config:
        return []
    if alternatives:
        raise DeploymentError("use deployment.evaluators to bundle all evaluationPlacements")
    path = config_path(root, config["evaluator"], "evaluator")
    producer = read_config(path)
    if offered:
        (authority,) = offered
        protected = authority.startswith(JOURNAL_PREFIX)
        if producer.get("prelaunchAuthority") != (authority if protected else None):
            raise DeploymentError("the bundled evaluator must match the configured journal authority")
    return [(path, local_port(remote.get("evaluator"), "gateway remote.evaluator"))]


def worker_boundary(root, remote, config, allow_unsettled, queue):
    ledger = object_value(config.get("ledger"), "worker ledger")
    worker_ledger = absolute_role_path(root, ledger.get("database"), "worker ledger.database")
    if queue is not None:
        if (ledger.get("backend") != "named-sqlite" or worker_ledger != Path(queue["ledger"]).resolve()
                or named_capacity(queue) != named_capacity(ledger)):
            raise DeploymentError("the bundled worker must share the scheduler's named SQLite ledger, pool and limits")
        route = scheduler_route(queue, "realizationWorkers", "claimant", ledger.get("claimant"))
        number = local_port(route, "scheduler realization worker")
    else:
        number = local_port(remote.get("realizationWorker"), "gateway remote.realizationWorker")
        registry = object_value(remote.get("registry"), "gateway remote.registry")
        reservations = object_value(remote.get("reservations"), "gateway remote.reservations")
        if registry.get("backend") != "sqlite" or ledger.get("backend", "sqlite") != "sqlite":
            raise DeploymentError("the bundled realization worker requires a shared SQLite registry")
        gateway_registry = config_path(root, registry.get("database"), "gateway remote.registry.database")
        if worker_ledger != gateway_registry or any(ledger.get(key) != reservations.get(key) for key in ("pool", "slots")):
            raise DeploymentError("the gateway and bundled worker must name the same SQLite database, pool and slots")
    if ledger.get("durableLaunches") is not True:
        raise DeploymentError("the bundled realization worker requires ledger.durableLaunches")
    managed = config.get("managedNix")
    if managed is None:
        if allow_unsettled is not True:
            raise DeploymentError(
                "a bundled worker without managedNix requires allowUnsettledWorker=true; "
                "a consumed hold stays charged without settlement evidence"
            )
        return number, None
    managed = object_value(managed, "worker managedNix")
    return number, absolute_role_path(root, managed.get("directory"), "worker managedNix.directory")


def bundled_workers(root, config, remote, queue, copies):
    plural = "workers" in config
    if plural:
        files = config["workers"]
        if queue is None or "worker" in config or not isinstance(files, list) or not files:
            raise DeploymentError("deployment.workers requires a nonempty array, a scheduler and no worker field")
    else:
        files = [config["worker"]] if "worker" in config else []

    services = []
    claimants = set()
    boundaries = set()
    for index, file in enumerate(files):
        path = config_path(root, file, "workers entry" if plural else "worker")
        settings = read_config(path)
        role = f"worker-{index}" if plural else "worker"
        if queue is not None and resolve_databases(root, settings, "ledger.database"):
            copies[role] = settings
        number, boundary = worker_boundary(root, remote, settings, config.get("allowUnsettledWorker"), queue)
        if plural:
            claimant = settings["ledger"]["claimant"]
            if (not re.fullmatch(r"0|[1-9][0-9]{0,19}", claimant)
                    or int(claimant) >= 2**64 or claimant in claimants):
                raise DeploymentError("bundled workers require distinct canonical UInt64 claimants")
            claimants.add(claimant)
            if boundary is not None:
                if boundary in boundaries:
                    raise DeploymentError("bundled workers require separate managedNix directories")
                boundaries.add(boundary)
        services.append((role, path, number, boundary))
    return services


def grpc_ready(probe, number):
    try:
        result = subprocess.run(
            [probe, f"-addr={LOOPBACK}:{number}", "-connect-timeout=250ms", "-rpc-timeout=500ms"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=2,
            check=False,
        )
    except subprocess.TimeoutExpired:
        return False
    return result.returncode == 0


def web_ready(number):
    connection = http.client.HTTPConnection(LOOPBACK, number, timeout=0.75)
    try:
        connection.request("GET", "/")
        return 200 <= connection.getresponse().status < 400
    except (OSError, http.client.HTTPException):
        return False
    finally:
        connection.close()


class Supervisor:
    def __init__(self, root, environment):
        self.root = root
        self.environment = environment
        self.children = []
        self.stop_signal = None

    def request_stop(self, signum, _frame):
        self.stop_signal = signum

    def check_children(self):
        for name, process in self.children:
            status = self.exit_status(process)
            if status is not None:
                kind = "status" if status.si_code == os.CLD_EXITED else "signal"
                raise DeploymentError(f"{name} exited with {kind} {status.si_status}")

    def start(self, name, command, ready=None):
        if self.stop_signal is not None:
            return
        child = subprocess.Popen(command, cwd=self.root, env=self.environment, start_new_session=True)
        self.children.append((name, child))
        deadline = time.monotonic() + STARTUP_SECONDS
        while self.stop_signal is None:
            self.check_children()
            if ready is None or ready():
                self.check_children()
                return
            if time.monotonic() >= deadline:
                raise DeploymentError(f"{name} did not become ready within {STARTUP_SECONDS} seconds")
            time.sleep(0.1)

    def wait(self):
        while self.stop_signal is None:
            self.check_children()
            time.sleep(0.1)
        return 128 + self.stop_signal

    def close(self):
        deadline = time.monotonic() + SHUTDOWN_SECONDS
        for name, process in reversed(self.children):
            if name == "web" and self.exit_status(process) is None:
                # Give the web launcher and its prefork server their own graceful shutdown.
                try:
                    os.kill(process.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
            else:
                self.signal_group(process, signal.SIGTERM)
            while self.exit_status(process) is None and time.monotonic() < deadline:
                time.sleep(0.05)
            self.signal_group(process, signal.SIGKILL)
            process.wait()

    @staticmethod
    def exit_status(process):
        # Keep the group ID tied to this child until the final signal.
        return os.waitid(os.P_PID, process.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)

    @staticmethod
    def signal_group(process, signum):
        try:
            os.killpg(process.pid, signum)
        except ProcessLookupError:
            pass


def planner_service(value, gateway, queue, scheduler, highs):
    planner = object_value(value, "planner")
    if set(planner) != {"backend", "host", "port"} or planner.get("backend") not in ("reference", "highs"):
        raise DeploymentError("planner requires backend (reference or highs), host and port")
    number = local_port(planner, "planner")
    if queue is not None:
        if "realizationPlanner" in gateway:
            raise DeploymentError("a named queue uses scheduler remotePlanner, not gateway realizationPlanner")
        target = object_value(queue.get("remotePlanner"), "scheduler remotePlanner")
    else:
        workers = gateway.get("workers")
        if "remote" in gateway or not isinstance(workers, list) or not workers:
            raise DeploymentError("without a scheduler, planner requires direct gateway workers")
        target = object_value(gateway.get("realizationPlanner"), "gateway realizationPlanner")
    if number != local_port(target, "planner caller"):
        raise DeploymentError("the bundled planner and its caller must name the same endpoint")
    executable = scheduler if planner["backend"] == "reference" else highs
    command = [executable, f"{LOOPBACK}:{number}"]
    for field, option in (("requestBytes", "--request-bytes"), ("replyBytes", "--reply-bytes")):
        if field in target:
            if type(target[field]) is not int or not 0 < target[field] <= 4194304:
                raise DeploymentError(f"planner caller {field} requires an integer from 1 to 4194304")
            command.extend([option, str(target[field])])
    return command, number


def launch_summary(producers, workers, queue, planner_backend):
    services = []
    if producers:
        services.append("1 evaluator" if len(producers) == 1 else f"{len(producers)} evaluators")
    if workers:
        services.append("1 realization worker" if len(workers) == 1 else f"{len(workers)} realization workers")
    if queue is not None:
        services.append("the scheduler")
    if planner_backend:
        services.append({"reference": "the reference planner", "highs": "the HiGHS planner"}[planner_backend])
    if services:
        roles = ["the web UI", "the gateway", *services]
        return "Hydra will launch " + ", ".join(roles[:-1]) + " and " + roles[-1] + "."
    return "Hydra will launch the web UI and gateway without a separate evaluator, realization worker, scheduler or planner."


def run(deployment, web, evaluator, worker, probe, scheduler, highs):
    root = deployment.parent
    config = read_config(deployment)

    def require(command, field, option):
        if not command:
            raise DeploymentError(
                f"To use {field}, set {option} = true in lib.mkLocalHydra or use the full launcher "
                "(nix run .#hydra -- DEPLOYMENT)"
            )

    for field in ("evaluator", "evaluators"):
        if field in config:
            require(evaluator, field, "evaluator")
    for field in ("worker", "workers"):
        if field in config:
            require(worker, field, "worker")
    if "scheduler" in config:
        require(scheduler, "scheduler", "scheduler")
    backend = None
    if "planner" in config:
        backend = object_value(config["planner"], "planner").get("backend")
        if backend == "reference":
            require(scheduler, "reference planner", "scheduler")
        elif backend == "highs":
            require(highs, "highs planner", "highsPlanner")

    gateway = config_path(root, config.get("gateway"), "gateway")
    web_port = port(config.get("webPort", 3000), "webPort")
    gateway_port = port(config.get("gatewayPort", 8089), "gatewayPort")
    gateway_config = read_config(gateway)
    roster = config.get("readSchedulerRoster", False)
    if type(roster) is not bool or (roster and "scheduler" not in config):
        raise DeploymentError("readSchedulerRoster must be a boolean and requires a scheduler when enabled")
    configured = gateway_config.get("remote")
    named = configured.get("namedQueue") if isinstance(configured, dict) else None
    if isinstance(named, dict) and "schedulerRoster" in named:
        raise DeploymentError("set readSchedulerRoster in the deployment instead of supplying schedulerRoster")

    proposals = config.get("readProposals", False)
    if type(proposals) is not bool or (proposals and (
        "scheduler" not in config or not isinstance(named, dict) or configured.get("readGrants") is not True
    )):
        raise DeploymentError("readProposals must be a boolean and requires a named scheduler and readGrants when enabled")
    if isinstance(named, dict) and "proposalDirectory" in named:
        raise DeploymentError("set readProposals in the deployment instead of supplying proposalDirectory")

    ports = [web_port, gateway_port]
    remote = {}
    if any(field in config for field in ("evaluator", "evaluators", "worker", "workers", "scheduler")):
        remote = object_value(gateway_config.get("remote"), "gateway remote")
    queue = None
    copies = {}
    if "scheduler" in config:
        queue_file = config_path(root, config["scheduler"], "scheduler")
        queue = read_config(queue_file)
        if resolve_databases(root, queue, "ledger", "registrations"):
            copies["scheduler"] = queue
        if resolve_databases(root, remote, "registry.database", "namedQueue.ledger"):
            copies["gateway"] = gateway_config
        check_scheduler(root, remote, queue)
        if "proposalDirectory" in queue:
            raise DeploymentError("set readProposals in the deployment instead of supplying proposalDirectory")
        if proposals:
            copies["scheduler"] = queue
            copies["gateway"] = gateway_config
        if roster:
            # Give all three scheduler commands the same startup snapshot
            # as the inventory, even when the database paths were absolute.
            if "pool" not in queue:
                raise DeploymentError("scheduler roster requires a named pool")
            if (queue["ledger"] != remote["namedQueue"]["ledger"]
                    or queue["registrations"] != remote["registry"]["database"]):
                raise DeploymentError("scheduler roster requires identical gateway and scheduler database paths")
            fields = ("registrations", "pool", "ledger", "resourceLimits", "realizationWorkers")
            remote["namedQueue"]["schedulerRoster"] = {field: queue[field] for field in fields}
            copies["scheduler"] = queue
            copies["gateway"] = gateway_config
    check_evaluator_authorities(configured, queue)
    producers = bundled_evaluators(root, config, remote, queue)
    ports.extend(number for _, number in producers)
    workers = bundled_workers(root, config, remote, queue, copies)
    ports.extend(number for _, _, number, _ in workers)
    if "planner" in config:
        planner_command, planner_port = planner_service(config["planner"], gateway_config, queue, scheduler, highs)
        ports.append(planner_port)
    if len(set(ports)) != len(ports):
        raise DeploymentError("the bundled services require distinct loopback ports")

    os.umask(0o077)
    state = config_path(root, config.get("stateDirectory"), "stateDirectory")
    state.mkdir(mode=0o700, parents=True, exist_ok=True)
    details = state.stat()
    if details.st_uid != os.getuid() or stat.S_IMODE(details.st_mode) & 0o077:
        raise DeploymentError(f"{state} must be private and owned by the launcher user")
    # Serialize launcher ownership of the state independently of port selection.
    flags = os.O_WRONLY | os.O_CREAT | os.O_NOFOLLOW
    with os.fdopen(os.open(state / ".hydra.lock", flags, 0o600), "w") as lock, ExitStack() as files:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError as error:
            raise DeploymentError(f"Hydra already owns {state}") from error
        if copies:
            directory = Path(files.enter_context(TemporaryDirectory(dir=state)))
            if proposals:
                # One writer per launch. A restart cannot consume an earlier batch.
                private = directory / "proposals"
                private.mkdir(mode=0o700)
                queue["proposalDirectory"] = named["proposalDirectory"] = str(private)
            for role, settings in copies.items():
                (directory / role).write_text(json.dumps(settings))
            if "scheduler" in copies:
                queue_file = directory / "scheduler"
            if "gateway" in copies:
                gateway = directory / "gateway"
        for number in ports:
            ensure_port_free(number)
        scratch = state / "tmp"
        scratch.mkdir(mode=0o700, exist_ok=True)
        environment = os.environ | {"HYDRA_WEB_STATE_DIR": str(state), "TMPDIR": str(scratch)}
        supervisor = Supervisor(root, environment)
        signal.signal(signal.SIGINT, supervisor.request_stop)
        signal.signal(signal.SIGTERM, supervisor.request_stop)
        try:
            print(launch_summary(producers, workers, queue, backend), flush=True)
            if "planner" in config:
                supervisor.start(
                    "planner", planner_command,
                    lambda: grpc_ready(probe, planner_port),
                )
            for evaluator_config, evaluator_port in producers:
                supervisor.start(
                    f"evaluator {evaluator_port}" if len(producers) > 1 else "evaluator",
                    [evaluator, evaluator_config, f"{LOOPBACK}:{evaluator_port}"],
                    lambda number=evaluator_port: grpc_ready(probe, number),
                )
            for role, worker_config, worker_port, boundary in workers:
                if supervisor.stop_signal is not None:
                    break
                if role in copies:
                    worker_config = directory / role
                if boundary is not None and not (boundary / "boundary.json").exists():
                    boundary.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
                    result = subprocess.run(
                        [worker, "--init-managed-nix", boundary], cwd=root, env=environment,
                        timeout=15, check=False,
                    )
                    if result.returncode != 0:
                        raise DeploymentError(f"cannot provision the managed worker boundary at {boundary}")
                supervisor.start(
                    f"realization worker {worker_port}" if len(workers) > 1 else "realization worker",
                    [worker, worker_config, f"{LOOPBACK}:{worker_port}"],
                    lambda number=worker_port: grpc_ready(probe, number),
                )
            supervisor.start(
                "web", [web, gateway, str(web_port), str(gateway_port)],
                lambda: web_ready(web_port),
            )
            if supervisor.stop_signal is None:
                print(f"See Machine status at http://{LOOPBACK}:{web_port}/machines for configured roles.", flush=True)
            # The gateway opens and binds the named ledger before serving.
            # These long-lived scheduler commands have no readiness endpoint.
            if queue is not None:
                for command in ("reconcile", "execute-evaluations", "execute-realizations"):
                    supervisor.start(f"scheduler {command}", [scheduler, command, queue_file])
            return supervisor.wait()
        finally:
            supervisor.close()


def main():
    web, evaluator, worker, probe, scheduler, highs = sys.argv[1:7]
    parser = argparse.ArgumentParser(prog="hydra", description="Run the configured local Hydra services")
    parser.add_argument("deployment", type=Path, help="path to the deployment JSON file")
    arguments = parser.parse_args(sys.argv[7:])
    try:
        return run(arguments.deployment.resolve(strict=True), web, evaluator, worker, probe, scheduler, highs)
    except (DeploymentError, OSError, ValueError, subprocess.TimeoutExpired) as error:
        print(f"hydra: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
