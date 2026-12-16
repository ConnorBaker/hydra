"""Check launcher routing, readiness and shutdown without starting services."""

from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import runpy
import signal
import sys
from tempfile import TemporaryDirectory
import time
from types import SimpleNamespace
from unittest.mock import patch

launcher = runpy.run_path(sys.argv[1])
run = launcher["run"]
DeploymentError = launcher["DeploymentError"]


def check(root):
    def save(filename, data):
        (root / filename).write_text(json.dumps(data))

    a, b = ("hydra-journal-v1:" + c * 64 for c in "ab")
    primary = dict(authority=a, host="127.0.0.1", port=50100)
    second = dict(authority=b, host="127.0.0.1", port=50101)
    placements = [dict(authority=a, claimant="7"), dict(authority=b, claimant="8")]
    capacity = dict(pool="pool", resourceLimits=[dict(name="cpu", maximum=2)])
    named = dict(**capacity, ledger="ledger", evaluationPlacements=placements)
    registry = dict(backend="sqlite", database="registrations")
    remote = dict(registry=registry, namedQueue=named, evaluator=primary, retainedEvaluators=[second])
    routes = [dict(**route, claimant=p["claimant"], enablePrelaunch=True)
              for route, p in zip([primary, second], placements)]
    queue = dict(**capacity, registrations="registrations", ledger="ledger", evaluators=routes,
                 realizationWorkers=[dict(host="127.0.0.1", port=50200, claimant="19")])
    save("one", dict(journal=str(root / "a"), prelaunchAuthority=a))
    save("two", dict(journal=str(root / "b"), prelaunchAuthority=b))
    config = dict(gateway="gateway", scheduler="queue", evaluators=["two", "one"], stateDirectory="state")
    actions = []
    stopped = set()
    snapshots = {}

    def spawn(command, **kwargs):
        pid = len(actions) + 1
        actions.append(command)
        if command[0] == "worker":
            snapshots[command[2]] = launcher["read_config"](command[1])
        if command[0] == "web":
            snapshots["web"] = launcher["read_config"](command[1])
            # A later edit must not change the routes given to the scheduler.
            if "schedulerRoster" in snapshots["web"]["remote"]["namedQueue"]:
                save("queue", {})
        if command[0] == "scheduler" and command[1] in ("reconcile", "execute-evaluations", "execute-realizations"):
            snapshots[command[1]] = launcher["read_config"](command[2])
        return SimpleNamespace(pid=pid, wait=lambda: actions.append(("wait", pid)))

    interrupt = False

    def probe(command, **kwargs):
        actions.append(command[:2])
        if interrupt and actions == expected:
            stopped.add(1)
        return SimpleNamespace(returncode=0)

    def status(_, pid, flags):
        if pid in stopped:
            return SimpleNamespace(si_code=os.CLD_EXITED, si_status=1)

    def stop(pid, signum):
        stopped.add(pid)

    full = ("web", "eval", "worker", "probe", "scheduler", "highs")
    web_only = ("web", "", "", "", "", "")

    def start(settings=config, gateway=remote, evaluators=routes, commands=full):
        actions.clear()
        stopped.clear()
        snapshots.clear()
        save("deployment", settings)
        save("gateway", dict(remote=gateway))
        save("queue", queue | dict(evaluators=evaluators))
        with (
            redirect_stdout(StringIO()) as output,
            patch.dict(run.__globals__, ensure_port_free=lambda _: None, web_ready=lambda _: True),
            patch("signal.signal"), patch("subprocess.Popen", spawn), patch("subprocess.run", probe),
            patch("os.waitid", status), patch("os.killpg", stop), patch("os.kill", stop),
            patch.object(launcher["Supervisor"], "wait", lambda self: 0),
        ):
            run(root / "deployment", *commands)
        return output.getvalue().splitlines()

    def reject(**case):
        try:
            start(**case)
        except DeploymentError:
            assert not actions, actions
        else:
            raise AssertionError(case)

    local = dict(gateway="gateway", stateDirectory="local")
    for extra, option in [
        (dict(evaluator="one"), "evaluator"),
        (dict(evaluators=["one", "two"]), "evaluator"),
        (dict(worker="missing"), "worker"),
        (dict(workers=["missing"]), "worker"),
        (dict(scheduler="queue"), "scheduler"),
        (dict(planner=dict(backend="reference")), "scheduler"),
        (dict(planner=dict(backend="highs")), "highsPlanner"),
    ]:
        try:
            start(local | extra, commands=web_only)
        except DeploymentError as error:
            assert f"{option} = true" in str(error) and ".#hydra --" in str(error)
            assert not actions and not (root / "local").exists()
        else:
            raise AssertionError(extra)

    # A fully equipped launcher with no bundled roles starts the same plan.
    summary = start(local, commands=web_only)
    assert start(local) == summary
    assert summary == [
        "Hydra will launch the web UI and gateway without a separate evaluator, realization worker, scheduler or planner.",
        "See Machine status at http://127.0.0.1:3000/machines for configured roles.",
    ], summary
    assert actions == [["web", root / "gateway", "3000", "8089"], ("wait", 1)], actions

    reject(settings=local | dict(readSchedulerRoster=True))
    reject(settings=config | dict(readSchedulerRoster="true"))
    reject(gateway=remote | dict(namedQueue=named | dict(schedulerRoster={})))
    reject(settings=config | dict(evaluators=["one"]))
    reject(settings=config | dict(evaluators=["one", "one"]))
    reject(settings=config | dict(evaluator="one"))
    reject(gateway=remote | dict(retainedEvaluators=[]))
    reject(evaluators=routes[:1])
    for wrong in (dict(claimant="7"), dict(enablePrelaunch=False), dict(port=50110)):
        reject(evaluators=[routes[0], routes[1] | wrong])

    # Matching gateway and scheduler labels can still be invalid authorities.
    single = dict(**capacity, ledger="ledger", evaluationPlacement=dict(claimant="7"))
    for authority, prelaunch in [("hydra-journal-v1:bad", True), (" \t\r\n", False)]:
        endpoint = primary | dict(authority=authority)
        route = endpoint | dict(claimant="7", enablePrelaunch=prelaunch)
        reject(settings=local | dict(scheduler="queue"), evaluators=[route],
               gateway=dict(registry=registry, namedQueue=single, evaluator=endpoint))
    reject(evaluators=routes + [routes[0] | dict(authority=" ")])
    reject(settings=local, gateway=dict(retainedEvaluators=[primary | dict(authority="\t")]))
    # Lean's trimAscii leaves other whitespace intact, including vertical tab.
    legacy = primary | dict(authority="\v")
    start(local | dict(scheduler="queue"), evaluators=[legacy | dict(claimant="7")],
          gateway=dict(registry=registry, namedQueue=single, evaluator=legacy))

    # The file order differs from the offers. Each waits on its own endpoint.
    expected = [
        ["eval", root / "two", "127.0.0.1:50101"],
        ["probe", "-addr=127.0.0.1:50101"],
        ["eval", root / "one", "127.0.0.1:50100"],
        ["probe", "-addr=127.0.0.1:50100"],
    ]
    summary = start()
    assert summary[0] == "Hydra will launch the web UI, the gateway, 2 evaluators and the scheduler.", summary
    assert actions[:4] == expected and actions[4][0] == "web"
    assert [cmd[1] for cmd in actions[5:8]] == ["reconcile", "execute-evaluations", "execute-realizations"]

    assert "schedulerRoster" not in snapshots["web"]["remote"]["namedQueue"]
    assert "proposalDirectory" not in snapshots["reconcile"]
    proposal_config = config | dict(readProposals=True)
    reject(settings=proposal_config)
    reject(settings=config | dict(readProposals="true"))
    reject(gateway=remote | dict(namedQueue=named | dict(proposalDirectory="unsafe")))
    queue["proposalDirectory"] = "unsafe"
    reject()
    del queue["proposalDirectory"]
    # Opting in exposes configured routes even without a local worker.
    queue["ledger"] = str(root / "ledger")
    queue["registrations"] = str(root / "registrations")
    published = capacity | dict(ledger=queue["ledger"], registrations=queue["registrations"],
                                realizationWorkers=queue["realizationWorkers"])
    absolute = remote | dict(namedQueue=named | dict(ledger=queue["ledger"]),
                             registry=registry | dict(database=queue["registrations"]))
    enabled = config | dict(readSchedulerRoster=True)
    alias = absolute["namedQueue"] | dict(ledger=f"{root}/./ledger")
    reject(settings=enabled, gateway=absolute | dict(namedQueue=alias))
    assert start(enabled, gateway=absolute) == summary
    assert snapshots["web"]["remote"]["namedQueue"] == absolute["namedQueue"] | dict(schedulerRoster=published)
    for operation in ("reconcile", "execute-evaluations", "execute-realizations"):
        assert snapshots[operation] == queue
    assert launcher["read_config"](root / "gateway") == dict(remote=absolute)
    assert not actions[4][1].exists() and not actions[5][2].exists()

    private = []
    for _ in range(2):
        start(proposal_config, gateway=absolute | dict(readGrants=True))
        directory = Path(snapshots["reconcile"]["proposalDirectory"])
        assert str(directory) == snapshots["web"]["remote"]["namedQueue"]["proposalDirectory"]
        assert directory.parent == actions[4][1].parent and not directory.exists()
        private.append(directory)
    assert private[0] != private[1]

    # The summary describes local commands only, without authority or file names.
    save("worker", dict(ledger=dict(**capacity, database="ledger", claimant="19",
                                    backend="named-sqlite", durableLaunches=True)))
    queue["remotePlanner"] = dict(host="127.0.0.1", port=50300)
    for backend, label in [("reference", "reference"), ("highs", "HiGHS")]:
        settings = config | dict(webPort=3200, worker="worker", allowUnsettledWorker=True,
                                 planner=queue["remotePlanner"] | dict(backend=backend))
        summary = start(settings)
        assert summary == [
            "Hydra will launch the web UI, the gateway, 2 evaluators, 1 realization worker, "
            f"the scheduler and the {label} planner.",
            "See Machine status at http://127.0.0.1:3200/machines for configured roles.",
        ], summary
        assert actions[0][0] == ("scheduler" if backend == "reference" else "highs")
        assert any(command[0] == "worker" for command in actions)

    # Worker order is independent of claimant order. Other routes stay external.
    first = launcher["read_config"](root / "worker")
    second_worker = dict(ledger=first["ledger"] | dict(claimant="20"))
    save("other", second_worker)
    other_route = dict(host="127.0.0.1", port=50201, claimant="20")
    queue["realizationWorkers"].extend([other_route, dict(host="external", port=50202, claimant="21")])
    pair = enabled | dict(workers=["other", "worker"], allowUnsettledWorker=True)
    reject(settings=local | dict(workers=["worker"]))
    reject(settings=pair | dict(worker="worker"))
    reject(settings=pair | dict(allowUnsettledWorker=False))
    for bad in ([], "other", ["worker", "worker"]):
        reject(settings=pair | dict(workers=bad))
    for bad in (dict(port=50200), dict(host="external")):
        queue["realizationWorkers"][1] = other_route | bad
        reject(settings=pair)
    for claimant in ("019", str(2**64)):
        queue["realizationWorkers"][1] = other_route | dict(claimant=claimant)
        save("other", dict(ledger=second_worker["ledger"] | dict(claimant=claimant)))
        reject(settings=pair)
    queue["realizationWorkers"][1] = other_route
    save("other", dict(ledger=second_worker["ledger"] | dict(database="wrong")))
    reject(settings=pair)
    save("other", second_worker | dict(managedNix=dict(directory=str(root / "managed"))))
    save("worker", first | dict(managedNix=dict(directory=str(root / "managed"))))
    reject(settings=pair)
    save("other", second_worker)
    save("worker", first)

    assert "2 realization workers" in start(pair)[0]
    for i, (port, claimant) in enumerate([(50201, "20"), (50200, "19")]):
        endpoint = f"127.0.0.1:{port}"
        launch, probe_call = actions[4 + 2*i:6 + 2*i]
        assert launch[0] == "worker" and launch[2] == endpoint and not launch[1].exists()
        assert probe_call == ["probe", f"-addr={endpoint}"]
        assert snapshots[endpoint]["ledger"] == first["ledger"] | dict(claimant=claimant, database=queue["ledger"])
    assert actions[8][0] == "web" and actions[-4:] == [("wait", pid) for pid in (7, 5, 3, 1)]

    # Losing the first child during the second probe must prevent web startup.
    interrupt = True
    try:
        start()
    except DeploymentError:
        assert actions == expected + [("wait", 3), ("wait", 1)]
        assert stopped == {1, 3}
    else:
        raise AssertionError("launcher disregarded evaluator exit")


def check_process_group(root):
    # Exercise the host's real session, signal and wait semantics without a listener.
    supervisor = launcher["Supervisor"](root, {})
    child = """
import signal, time
signal.signal(signal.SIGTERM, signal.SIG_DFL)
open("ready", "w").close()
time.sleep(15)
"""
    try:
        supervisor.start("probe", [sys.executable, "-I", "-c", child], (root / "ready").exists)
        _, process = supervisor.children[0]
        assert os.getpgid(process.pid) == process.pid
        with patch("os.killpg", wraps=os.killpg) as signal_group:
            supervisor.signal_group(process, signal.SIGTERM)
        signal_group.assert_called_once_with(process.pid, signal.SIGTERM)
        deadline = time.monotonic() + 5
        while supervisor.exit_status(process) is None:
            if time.monotonic() >= deadline:
                raise AssertionError("probe did not exit on group SIGTERM")
            time.sleep(0.01)
        # Observing exit must leave the leader waitable until the final group signal.
        status = supervisor.exit_status(process)
        assert status.si_code == os.CLD_KILLED and status.si_status == signal.SIGTERM
    finally:
        supervisor.close()
    assert process.returncode == -signal.SIGTERM


with TemporaryDirectory() as directory:
    root = Path(directory).resolve()
    check(root)
    check_process_group(root)
