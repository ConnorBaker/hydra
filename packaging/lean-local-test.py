"""Check launcher routing, readiness and shutdown without starting services."""

import json
import os
from pathlib import Path
import runpy
import sys
from tempfile import TemporaryDirectory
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

    def spawn(command, **kwargs):
        pid = len(actions) + 1
        actions.append(command)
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
        save("deployment", settings)
        save("gateway", dict(remote=gateway))
        save("queue", queue | dict(evaluators=evaluators))
        with (
            patch.dict(run.__globals__, ensure_port_free=lambda _: None, web_ready=lambda _: True),
            patch("signal.signal"), patch("subprocess.Popen", spawn), patch("subprocess.run", probe),
            patch("os.waitid", status), patch("os.killpg", stop), patch("os.kill", stop),
            patch.object(launcher["Supervisor"], "wait", lambda self: 0),
        ):
            run(root / "deployment", *commands)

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

    start(local, commands=web_only)
    assert actions == [["web", root / "gateway", "3000", "8089"], ("wait", 1)], actions

    reject(settings=config | dict(evaluators=["one"]))
    reject(settings=config | dict(evaluators=["one", "one"]))
    reject(settings=config | dict(evaluator="one"))
    reject(gateway=remote | dict(retainedEvaluators=[]))
    reject(evaluators=routes[:1])
    for wrong in (dict(claimant="7"), dict(enablePrelaunch=False), dict(port=50110)):
        reject(evaluators=[routes[0], routes[1] | wrong])

    # The file order differs from the offers. Each waits on its own endpoint.
    expected = [
        ["eval", root / "two", "127.0.0.1:50101"],
        ["probe", "-addr=127.0.0.1:50101"],
        ["eval", root / "one", "127.0.0.1:50100"],
        ["probe", "-addr=127.0.0.1:50100"],
    ]
    start()
    assert actions[:4] == expected and actions[4][0] == "web"
    assert [cmd[1] for cmd in actions[5:8]] == ["reconcile", "execute-evaluations", "execute-realizations"]

    # Losing the first child during the second probe must prevent web startup.
    interrupt = True
    try:
        start()
    except DeploymentError:
        assert actions == expected + [("wait", 3), ("wait", 1)]
        assert stopped == {1, 3}
    else:
        raise AssertionError("launcher disregarded evaluator exit")


with TemporaryDirectory() as directory:
    check(Path(directory).resolve())
