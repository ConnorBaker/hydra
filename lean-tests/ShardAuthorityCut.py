"""Interrupt a real SQLite settlement between its writes and COMMIT."""

from contextlib import contextmanager
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import tempfile
import time


OPERATION = "settlement-to-interrupt"
CUT_SQLITE = "HYDRA_TEST_SHARD_CUT_SQLITE"
CUT_READY = "HYDRA_TEST_SHARD_CUT_READY"
interrupted = False


def sqlite_with_cut():
    command = [os.environ[CUT_SQLITE], *sys.argv[1:]]
    # The SQLite client ends its options with -- DATABASE [SQL].
    from_stdin = command[-2] == "--"
    batch = sys.stdin.buffer.read() if from_stdin else command[-1].encode()
    operation = OPERATION.encode().hex().encode()
    if operation not in batch.lower() or b"BEGIN IMMEDIATE;" not in batch:
        if from_stdin:
            return subprocess.run(command, input=batch).returncode
        os.execv(command[0], command)

    # queryLines puts its confirmation statement after the actual commit.
    if from_stdin:
        marker = b"\nSELECT 'hydra-batch-finished';\n"
        if not batch.endswith(marker):
            raise AssertionError("missing settlement batch marker")
        batch = batch.removesuffix(marker)
    commit = re.search(rb"(?i)\bCOMMIT\s*;\s*$", batch)
    if commit is None:
        raise AssertionError("missing final settlement COMMIT")

    # Completing this SELECT flushes its .once file after the preceding writes.
    # Leave the connection and transaction open without sending COMMIT.
    ready = os.environ[CUT_READY].replace("\\", "\\\\").replace('"', '\\"')
    barrier = f'\n.once "{ready}"\nSELECT \'before commit\';\n'.encode()
    with subprocess.Popen(command if from_stdin else command[:-1], stdin=subprocess.PIPE) as sqlite:
        sqlite.stdin.write(batch[: commit.start()] + barrier)
        sqlite.stdin.flush()
        return sqlite.wait()


def wait_ready(path, process, content):
    deadline = time.monotonic() + 20
    while time.monotonic() < deadline:
        check_interrupted()
        if path.exists() and path.read_text() == content:
            return
        if process.poll() is not None:
            try:
                stdout, stderr = process.communicate(timeout=0.2)
            except subprocess.TimeoutExpired:
                raise AssertionError(
                    f"process exited while awaiting {path.name}. A child still holds its output pipes"
                ) from None
            raise AssertionError(f"process exited while awaiting {path.name}\n{stdout}{stderr}")
        time.sleep(0.02)
    raise TimeoutError(f"waiting for {path.name}")


def request_stop(_signal, _frame):
    global interrupted
    interrupted = True


def check_interrupted():
    if interrupted:
        raise InterruptedError("shard settlement fixture interrupted")


def wait_for_reply(process, timeout):
    deadline = time.monotonic() + timeout
    while True:
        check_interrupted()
        remaining = deadline - time.monotonic()
        if remaining <= 0:
            raise subprocess.TimeoutExpired(process.args, timeout)
        try:
            return process.communicate(timeout=min(remaining, 0.2))
        except subprocess.TimeoutExpired:
            pass


@contextmanager
def process_group(command, **options):
    check_interrupted()
    process = subprocess.Popen(command, start_new_session=True, **options)
    try:
        yield process
    finally:
        # The process group can still contain SQLite after the Lean leader exits.
        try:
            os.killpg(process.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        try:
            process.wait(timeout=5)
        finally:
            for stream in (process.stdout, process.stderr):
                if stream is not None:
                    stream.close()


def run_lean(command):
    with process_group(command) as process:
        wait_for_reply(process, 30)
        if process.returncode:
            raise subprocess.CalledProcessError(process.returncode, process.args)


def run(lean, sqlite, fixture, directory):
    database = directory / "shards.sqlite"
    sqlite_cut = directory / "sqlite-with-cut"
    sqlite_cut.write_text(
        f"#!{sys.executable}\nimport runpy\n"
        f"runpy.run_path({str(Path(__file__).resolve())!r}, run_name='__main__')\n"
    )
    sqlite_cut.chmod(0o755)
    command = [lean, "-DwarningAsError=true", "--run", fixture]
    observer_ready = directory / "observer-ready"
    observe = directory / "observe"
    cut_ready = directory / "cut-ready"
    run_lean([*command, "seed", sqlite, database])
    with process_group(
        [*command, "observe", sqlite, database, observer_ready, observe],
        text=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    ) as observer:
        wait_ready(observer_ready, observer, "ready\n")
        with process_group(
            [*command, "settle", sqlite_cut, database, OPERATION],
            text=True,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env={**os.environ, CUT_SQLITE: sqlite, CUT_READY: str(cut_ready)},
        ) as writer:
            wait_ready(cut_ready, writer, "before commit\n")
            observe.write_text("observe\n")
            output, errors = wait_for_reply(observer, 10)
            if observer.returncode:
                raise AssertionError(output + errors)
        if writer.returncode != -signal.SIGKILL:
            raise AssertionError("settlement client did not remain at the requested cut")
    run_lean([*command, "recover", sqlite, database, OPERATION])


if __name__ == "__main__":
    if CUT_SQLITE in os.environ:
        sys.exit(sqlite_with_cut())
    # The outer timeout signals this harness. Defer unwinding to the wait loops so
    # process creation can finish and every private group has a cleanup handler.
    signal.signal(signal.SIGTERM, request_stop)
    signal.signal(signal.SIGINT, request_stop)
    with tempfile.TemporaryDirectory(prefix="shard-authority-crash-") as workspace:
        run(*sys.argv[1:], Path(workspace))
