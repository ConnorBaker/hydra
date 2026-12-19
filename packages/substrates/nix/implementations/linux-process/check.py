"""A helper can close both pipes and exit with a detached grandchild still running."""

import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time


def helper(work, exit_code):
    assert "PGPASSWORD" not in os.environ and "NIX_CONFIG" not in os.environ
    if not os.fork():
        os.setsid()
        if os.fork():
            os._exit(0)
        for fd in range(3):
            os.close(fd)
        (work / "entered").touch()
        wait_for(work / "release")
        (work / "done").touch()
        os._exit(0)
    print("report", flush=True)
    (work / "reported").touch()
    if exit_code < 0:
        os.kill(os.getpid(), -exit_code)
    os._exit(exit_code)


def wait_for(path):
    for _ in range(500):
        if path.exists():
            return
        time.sleep(0.01)
    raise TimeoutError(path)


def exercise(manager, status, interrupt=False):
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        cmd = [manager, "join", sys.executable, __file__, "helper", directory, str(status)]
        with subprocess.Popen(
            cmd, stdout=subprocess.PIPE, env={"PGPASSWORD": "test", "NIX_CONFIG": "test"}
        ) as process:
            try:
                wait_for(work / "entered")
                wait_for(work / "reported")
                try:
                    process.wait(timeout=0.2)
                except subprocess.TimeoutExpired:
                    pass
                else:
                    raise AssertionError("helper exit settled an active descendant")
                if interrupt:
                    process.kill()
                    assert process.wait(timeout=5) == -signal.SIGKILL
            finally:
                (work / "release").touch()
            stdout, _ = process.communicate(timeout=5)
            if interrupt:
                wait_for(work / "done")
            else:
                assert process.returncode == (125 if status < 0 else status)
                assert (work / "done").exists()
            assert stdout == (b"report\n" if not interrupt and not status else b"")


if sys.argv[1] == "helper":
    helper(Path(sys.argv[2]), int(sys.argv[3]))
else:
    manager = sys.argv[1]
    assert subprocess.check_output([manager, "check"]) == b"local-descendants-v1\n"
    assert subprocess.run([manager, "join", "relative"]).returncode != 0
    exercise(manager, 0)
    exercise(manager, 17)
    exercise(manager, -signal.SIGKILL)
    exercise(manager, 0, interrupt=True)
