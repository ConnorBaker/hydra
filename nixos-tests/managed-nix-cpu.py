"""Guest-only controlled builds on three separate managed Nix boundaries."""
import json
import os
from pathlib import Path
import select
import signal
import socket
import sqlite3
import subprocess
import sys
from time import monotonic, sleep

arbiter = "fixture-arbiter.service"
occurrence = "41-0-0"


def run(*args):
    return subprocess.check_output(args, text=True, timeout=45).strip()


def props(unit):
    fields = "InvocationID,ControlGroup,MainPID,Description,ActiveState,Result,ExecMainStartTimestampMonotonic"
    output = run("systemctl", "show", "--all", "--property=" + fields, unit)
    return dict(line.split("=", 1) for line in output.splitlines())


def until(probe, seconds, label):
    deadline = monotonic() + seconds
    while monotonic() < deadline:
        value = probe()
        if value:
            return value
        sleep(0.01)
    raise TimeoutError(label)


def metric(path, key):
    return int(dict(line.split() for line in path.read_text().splitlines())[key])


def listening(port):
    try:
        with socket.create_connection(("127.0.0.1", port), timeout=1):
            return True
    except OSError:
        return False


class Job:
    def __init__(self, cfg, label, port):
        self.label = label
        self.enabled = label != "ordinary"
        root = Path(cfg["state"]) / label
        root.mkdir(mode=0o700)
        self.directory = root / "execution"
        self.db = root / "pool.sqlite"
        self.driver = cfg["driver"]
        self.port = port
        self.store = cfg["nixbin"] + "/nix-store"
        self.drv = run(cfg["nixbin"] + "/nix-instantiate", "--store", "local",
                       cfg["jobs"], "--argstr", "label", label)
        self.out = run(self.store, "--store", "local", "--query", "--outputs", self.drv)
        assert run(self.store, "--store", "local", "--check-validity", "--print-invalid", self.out) == self.out
        run(cfg["workerBin"], "--init-managed-nix", self.directory)
        self.boundary = (self.directory / "boundary.json").read_text().strip()
        scope = "-".join(map(str, json.loads(self.boundary)))
        self.unit = f"hydra-build-{scope}-{occurrence}.service"
        config = {
            "nix": cfg["nixbin"] + "/nix", "nixStore": self.store,
            "ledger": {"backend": "sqlite", "executable": cfg["sqlite"], "database": str(self.db),
                       "pool": label, "slots": 1, "durableLaunches": True},
            "managedNix": {"directory": str(self.directory),
                           "systemdRun": cfg["managedRun" if self.enabled else "systemdRun"]},
            "profiles": [{"key": "fixture", "derivationPath": self.drv, "outputName": "out",
                          "outputPath": self.out, "originStore": "local", "targetStore": "local"}],
        }
        (root / "worker.json").write_text(json.dumps(config))
        run("systemctl", "start", "fixture-" + label)
        until(lambda: listening(port), 30, self.unit)
        run(self.driver, "seed", cfg["sqlite"], self.db, label, self.drv, self.out)

    def command(self, mode):
        run(self.driver, mode, "127.0.0.1", str(self.port), self.drv, self.out)

    def builder(self):
        try:
            group = props(self.unit).get("ControlGroup")
        except subprocess.CalledProcessError:
            return None
        if not group:
            return None
        self.path = Path("/sys/fs/cgroup" + group)
        for pid in (self.path / "cgroup.procs").read_text().split():
            if Path(f"/proc/{pid}/exe").resolve().name != "bash":
                continue
            gate = Path(f"/proc/{pid}/root/build")
            if (gate / ("waiting-" + self.label)).exists():
                return gate

    def start(self):
        self.command("start")
        self.gate = until(self.builder, 25, self.unit)
        info = props(self.unit)
        self.invocation = info["InvocationID"]
        self.start_time = int(info["ExecMainStartTimestampMonotonic"])
        assert self.invocation and self.path.name == self.unit
        assert info["ControlGroup"] == str(self.path)[len("/sys/fs/cgroup"):]
        self.marker = Path("/run/hydra-cpu") / (self.unit + ".registration")
        assert self.marker.exists() == self.enabled
        if self.enabled:
            self.nonce = self.marker.read_text().strip()
            assert self.nonce and info["Description"] == "hydra-cpu-" + self.nonce
        self.conn = sqlite3.connect(f"file:{self.db}?mode=ro", timeout=0.25, uri=True)
        self.check_hold()
        self.command("busy")
        assert self.frozen_time() == 0 and not self.frozen()

    def cpu(self):
        return metric(self.path / "cpu.stat", "usage_usec")

    def frozen_time(self):
        return metric(self.path / "cgroup.stat.local", "frozen_usec")

    def frozen(self):
        return metric(self.path / "cgroup.events", "frozen") == 1

    def check_hold(self, joined=False):
        rows = self.conn.execute("""
            SELECT g.slot_held, CAST(e.quiet_evidence AS TEXT),
                   CAST(e.boundary AS TEXT), CAST(e.occurrence AS TEXT)
              FROM hydra_reserved_grants AS g JOIN hydra_worker_executions AS e
              USING (request_id, generation, assignment)
              WHERE g.request_id = '41' AND g.generation = '0' AND g.assignment = 0
        """).fetchall()
        assert rows == [(int(not joined), "whole-action-joined" if joined else None,
                         self.boundary, occurrence)], rows
        if not joined:
            assert not (self.directory / (occurrence + ".quiescence")).exists()
            assert not Path(self.out).exists()

    def finish(self):
        self.command("finish")
        self.check_hold(joined=True)
        run(self.store, "--store", "local", "--verify-path", self.out)
        assert Path(self.out).read_text() == f"built-{self.label}\n"
        self.conn.close()

    def spin(self):
        fd = os.open(self.gate / "go", os.O_WRONLY | os.O_NONBLOCK)
        try:
            assert os.write(fd, b"run\n") == 4
        finally:
            os.close(fd)
        marker = self.gate / ("busy-" + self.label)
        until(marker.exists, 10, marker)

    def unchanged(self):
        info = props(self.unit)
        assert info["InvocationID"] == self.invocation and info["ActiveState"] == "active"
        assert info["ControlGroup"] == str(self.path)[len("/sys/fs/cgroup"):]
        assert self.gate.parts[2] in (self.path / "cgroup.procs").read_text().split()
        self.check_hold()
        self.command("busy")


def exercise(pidfd, first, second, ordinary):
    jobs = (first, second, ordinary)
    assert first.start_time < second.start_time < ordinary.start_time
    first.spin()
    ordinary.spin()
    # Contention from an unregistered job does not suffice to pause an idle peer.
    sleep(6)
    assert all(not job.frozen() and job.frozen_time() == 0 for job in jobs)
    started = monotonic()
    second.spin()
    until(second.frozen, 55, "no pause of the younger eligible unit")
    paused = monotonic()
    assert paused - started >= 5, "younger payload paused before sustained demand"
    assert second.marker.read_text() == second.nonce + "+"
    assert first.marker.read_text() == first.nonce and not ordinary.marker.exists()
    assert not first.frozen() and not ordinary.frozen()
    before = [job.cpu() for job in jobs]
    window = monotonic()
    second.check_hold()
    assert int((second.path / "memory.current").read_text()) > 0

    def progress():
        delta = [job.cpu() - initial for job, initial in zip(jobs, before, strict=True)]
        assert second.frozen() and delta[1] == 0, delta
        if delta[0] > 0 and delta[2] > 0 and monotonic() - window >= 0.05:
            return delta

    delta = until(progress, 0.5, "unfrozen peers failed to advance")
    for job in jobs:
        job.check_hold()
    # The independent watchdog may thaw immediately on EOF.
    assert second.frozen() and (second.path / "cgroup.freeze").read_text().strip() == "1"
    killed = monotonic()
    signal.pidfd_send_signal(pidfd, signal.SIGKILL)
    assert select.select([pidfd], [], [], 4)[0]
    until(lambda: not second.frozen(), 4, "lost arbiter left payload frozen")
    resumed = monotonic()
    assert resumed - killed < 5, resumed - killed
    assert (second.path / "cgroup.freeze").read_text().strip() == "0"
    assert first.frozen_time() == ordinary.frozen_time() == 0
    frozen_us = second.frozen_time()
    assert 0 < frozen_us < 5_000_000, frozen_us
    after = second.cpu()
    until(lambda: second.cpu() > after, 5, "payload stopped after thaw")
    assert props(arbiter)["MainPID"] == "0"
    for job in jobs:
        job.unchanged()
    print("HYDRA_CPU_PAUSE", json.dumps({
        "unit": second.unit, "invocation": second.invocation,
        "afterSeconds": paused - started, "frozenUsec": frozen_us,
        "cpuDeltasUsec": delta, "lossToObservedThawSeconds": resumed - killed,
    }), flush=True)


def main(cfg):
    assert socket.gethostname() == "machine" and os.cpu_count() == 2
    jobs = [Job(cfg, label, cfg["roles"][label]) for label in ("first", "second", "ordinary")]
    assert len({job.boundary for job in jobs}) == 3
    assert len({job.out for job in jobs}) == 3
    for job in jobs:
        job.start()
    run("systemctl", "start", arbiter)
    identity = props(arbiter)
    assert identity["ActiveState"] == "active" and int(identity["MainPID"]) > 1
    pidfd = os.pidfd_open(int(identity["MainPID"]))
    try:
        current = props(arbiter)
        assert current["MainPID"] == identity["MainPID"]
        assert current["InvocationID"] == identity["InvocationID"]
        exercise(pidfd, *jobs)
    finally:
        os.close(pidfd)
    for job in jobs:
        (job.gate / "release").touch(exist_ok=False)
    for job in jobs:
        job.finish()
    print("All three original grants settled with verified outputs.")


if __name__ == "__main__":
    main(json.loads(Path(sys.argv[1]).read_text()))
