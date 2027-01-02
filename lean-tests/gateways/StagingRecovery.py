"""Linux: distinguish interrupted copy, returned refusal, and failed producer."""

import ctypes
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile


ROOT = "/nix/store/00000000000000000000000000000000-jobs.nix"
FLAGS = "--extra-experimental-features nix-command"
PRODUCER = f"eval-jobs {ROOT}"


def verify(store):
    base = f"{FLAGS} --store {store}"
    info = f"{base} path-info --recursive --json --json-format 2 -- {ROOT}"
    return [info, f"{base} store verify --stdin", info]


def copy(store):
    return f"{FLAGS} copy --from {store} --to daemon -- {ROOT}"


def provider(args):
    def log(event):
        with open("calls", "a") as out:
            print(event, file=out)

    signal.alarm(60)  # Backstop only. No timeouts select the cut.
    log(" ".join(args))
    if args == PRODUCER.split():
        if Path("fail-command").exists():
            print("producer failed", file=sys.stderr)
            sys.exit(42)
        print('{"attrPath":["fresh"],"drvPath":"/nix/store/fresh.drv","outputs":{"out":null}}')
    elif args == copy("blocked").split():
        with open("gate", "rb", buffering=0) as gate:
            with open("entered", "w") as entered:
                print(os.getpid(), file=entered)
            assert gate.read(1) == b"!"
        log("return-42")
        sys.exit(42)
    elif args == copy("healthy").split():
        return
    else:
        info, check, _ = verify(args[3])
        if args == check.split():
            assert sys.stdin.read() == ROOT + "\n"
        else:
            assert args == info.split()
            row = dict(version=2, storeDir="/nix/store", narHash="sha256-" + "A" * 43 + "=", narSize=128, references=[])
            print(json.dumps({"info": {Path(ROOT).name: row}}))


def scenario(tool, command, mode, limit):
    work = tool.parent / f"{mode}-{limit}"
    work.mkdir()
    os.mkfifo(work / "entered")
    os.mkfifo(work / "gate")

    def run(phase):
        # Keep the gate writer open across the cut. On owner loss we adopt
        # and release the copy after the owner exits. Reap even on failure.
        adopted = []
        try:
            with open(work / "gate", "r+b", buffering=0) as gate:
                result = subprocess.run([*command, tool, phase, str(limit)], cwd=work, timeout=60)
                if phase == "interrupt":
                    assert result.returncode == 75, result
                    gate.write(b"!")
                else:
                    result.check_returncode()
        finally:
            while True:
                try:
                    pid, status = os.wait()
                except ChildProcessError:
                    break
                adopted.append((pid, os.waitstatus_to_exitcode(status)))
        expected = [(int((work / "copy-pid").read_text()), 42)] if phase == "interrupt" else []
        assert adopted == expected, adopted

    healthy = verify("healthy") + [copy("healthy")] + verify("daemon") + [PRODUCER]
    if mode == "command":
        (work / "fail-command").touch()
        run("command")
        expected = healthy
    else:
        expected = verify("blocked") + [copy("blocked")]
        if mode == "lost":
            run("interrupt")
            run("recover")
            expected.append("return-42")
        else:
            run("live")
        if limit == 2:
            expected += healthy
        if mode == "live":
            expected.append("return-42")
    calls = (work / "calls").read_text().splitlines()
    assert calls == expected, calls
    print(f"staging: mode={mode} slots={limit} provider_calls={len(calls) - calls.count('return-42')}", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    if Path(__file__).name == "provider":
        sys.exit(provider(sys.argv[1:]))
    lean, fixture, sqlite = sys.argv[1:]
    if ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0):  # PR_SET_CHILD_SUBREAPER
        raise OSError(ctypes.get_errno(), "cannot adopt interrupted copy")
    with tempfile.TemporaryDirectory() as directory:
        tool = Path(directory) / "provider"
        tool.write_text(f"#!{sys.executable} -I\n" + Path(__file__).read_text())
        tool.chmod(0o700)
        command = [lean, "-DwarningAsError=true", "--run", fixture, sqlite]
        scenario(tool, command, "command", 1)
        for mode in ("lost", "live"):
            for limit in (1, 2):
                scenario(tool, command, mode, limit)
