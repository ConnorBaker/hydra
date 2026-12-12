"""Run on Linux with python3 nixos-tests/test-lease-gate.py "$TMPDIR"."""

from contextlib import ExitStack
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import time


def run_case(root, first, case):
    directory = root / case
    command = [sys.executable, str(Path(__file__).with_name("lease-gate.py")), str(directory)]

    def call(option, success):
        result = subprocess.run([*command, option], capture_output=True, timeout=5)
        assert (result.returncode == 0) == success, (option, result.stderr)
        return result.stdout.strip()

    def child(args):
        proc = stack.enter_context(subprocess.Popen(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE))
        stack.callback(proc.kill)
        return proc

    def importer(*labels):
        return child([sys.executable, "-c",
                      "import pathlib,sys\nfor path in sys.argv[1:]:\n"
                      "    print(pathlib.Path(path).read_text().strip(), flush=True)",
                      *(str(directory / f"{label}.nix") for label in labels)])

    second = "two" if first == "one" else "one"
    with ExitStack() as stack:
        gate = child([*command, "--timeout", "1" if case == "timeout" else "15"])

        def event(name):
            line = gate.stdout.readline().decode().split()
            assert line and line[0] == name, (name, line)
            return line[1]

        assert int(event("ready")) == gate.pid
        call("--release", False)
        reader = importer(first, second)
        assert event("first") == first and event("reader") == str(reader.pid) and event("blocked") == second
        assert reader.stdout.readline() == b'"release"\n'
        assert call("--check-blocked", True) == str(reader.pid).encode()
        assert gate.poll() is None and reader.poll() is None
        if case in ("lost-reader", "replaced-reader"):
            reader.kill()
            reader.wait(timeout=3)
            call("--check-blocked", False)
            if case == "replaced-reader":
                other = importer(second)
                deadline = time.monotonic() + 3
                while f"READ {other.pid} " not in Path("/proc/locks").read_text():
                    assert time.monotonic() < deadline
                    os.sched_yield()
                call("--check-blocked", False)
            call("--release", False)
            # Even a direct write must go through the owner's final check.
            fd = os.open(directory / "control", os.O_WRONLY | os.O_NONBLOCK)
            with os.fdopen(fd, "wb") as control:
                control.write(b"R")
            assert gate.wait(timeout=4) != 0
        elif case == "lost-owner":
            gate.kill()
            gate.wait(timeout=3)
        elif case == "timeout":
            assert gate.wait(timeout=4) != 0
            assert "release timed out" in (directory / "failed").read_text()
        else:
            call("--release", True)
            assert event("done") == second
            assert gate.wait(timeout=4) == 0
            assert reader.stdout.readline() == b'"release"\n' and reader.wait(timeout=4) == 0
        assert (directory / "done").exists() == case.startswith("success")
        call("--check-blocked", False)
        call("--release", False)
    print("PASS", case, flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    with TemporaryDirectory(dir=sys.argv[1]) as tmp:
        for label, scenario in [("one", "success-one"), ("two", "success-two"), ("one", "lost-reader"),
                                ("two", "replaced-reader"), ("two", "lost-owner"), ("one", "timeout")]:
            run_case(Path(tmp), label, scenario)
