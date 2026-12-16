"""Observe the same detached executor and gated Nix builder during listener loss."""

import json
import os
import sys
from pathlib import Path

from PostgresNativeWorkerGateway import build_gate, checked, release_builder, until


def running(prefix, occurrence):
    units = checked(["systemctl", "list-units", "--plain", "--no-legend", "--state=running",
                     f"hydra-{prefix}-*.service"]).splitlines()
    if not units and prefix == "build":
        return None
    unit, = units
    name = unit.split()[0]
    assert name.endswith(f"-{occurrence}.service")
    return name


def observe(work, occurrence, cut):
    boundary = work / "execution-boundary"
    decision = boundary / f"{occurrence}.decision"
    quiet = boundary / f"{occurrence}.quiescence"
    first = work / "detached-identity"
    if cut == "joined":
        joined = json.loads(quiet.read_bytes())
        assert joined["version"] == 2
        assert joined["admission"] == decision.read_text() == json.loads(first.read_text())[-1]
        assert joined["scope"] == (boundary / "boundary.json").read_text()
        return

    def gated():
        if not decision.exists() or not (work / "build-invocations.log").exists():
            return None
        unit = running("build", occurrence)
        return build_gate("systemctl", unit) if unit else None

    pid, marker = until(gated, "the replacement builder to open its FIFO")
    executor = running("executor", occurrence)
    unit_id = checked(["systemctl", "show", "--property=InvocationID", "--value", executor])
    main = checked(["systemctl", "show", "--property=MainPID", "--value", executor])
    assert unit_id and int(main) > 0 and not quiet.exists()
    assert json.loads(decision.read_bytes())["decision"] == "admitted-bound-join"
    assert len((work / "build-invocations.log").read_text().splitlines()) == 1
    identity = json.dumps([executor, unit_id, main, pid, marker.stat().st_ino, decision.read_text()])
    if cut == "before":
        first.write_text(identity)
    else:
        assert first.read_text() == identity
    if cut == "release":
        until(lambda: release_builder(marker), "the original gated builder to accept release")


if __name__ == "__main__":
    observe(Path(os.environ["TMPDIR"]), *sys.argv[1:])
