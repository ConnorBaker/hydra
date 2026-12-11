"""Stop a plain Hydra web launcher with a live evaluator and an unrelated peer."""

import http.client
import json
import os
from pathlib import Path
import signal
import socket
import subprocess
import sys
import tempfile
import time


def request(port, method, path, body=None):
    connection = http.client.HTTPConnection("127.0.0.1", port, timeout=1)
    try:
        connection.request(method, path, body, {"Content-Type": "application/json"})
        response = connection.getresponse()
        return response.status, response.read()
    finally:
        connection.close()


def wait_for(action, description):
    deadline = time.monotonic() + 10
    while time.monotonic() < deadline:
        result = action()
        if result:
            return result
        time.sleep(0.05)
    raise TimeoutError(description)


def process_ids(path):
    if path.is_file():
        return tuple(map(int, path.read_text().split()))
    return ()


def live(pid):
    try:
        state = Path(f"/proc/{pid}/stat").read_text().rsplit(") ", 1)[1][0]
    except FileNotFoundError:
        return False
    return state not in {"Z", "X"}


def kill_group(pgid):
    try:
        os.killpg(pgid, signal.SIGKILL)
    except ProcessLookupError:
        pass


def check(launcher, directory):
    evaluator = directory / "gated-evaluator"
    evaluator.write_text(f"#!{sys.executable}\n" + """
import os
from pathlib import Path
import subprocess
import sys
import time

child = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(60)"])
marker = Path(sys.argv[-1])
ready = marker.with_suffix(".ready")
ready.write_text(f"{os.getpid()} {child.pid}")
ready.rename(marker)
time.sleep(60)
""")
    evaluator.chmod(0o755)
    owned_marker = directory / "owned"
    unrelated_marker = directory / "unrelated"
    config = directory / "jobsets.json"
    config.write_text(json.dumps({
        "tools": {"iets": str(evaluator)},
        "jobsets": [{"project": "shutdown", "name": "gated", "source": str(owned_marker),
                     "selections": [{"name": ["job"], "output": "out"}]}],
    }))
    with socket.socket() as first, socket.socket() as second:
        first.bind(("127.0.0.1", 0))
        second.bind(("127.0.0.1", 0))
        web_port, gateway_port = first.getsockname()[1], second.getsockname()[1]

    unrelated = subprocess.Popen([evaluator, unrelated_marker], start_new_session=True)
    try:
        unrelated_pids = wait_for(lambda: process_ids(unrelated_marker), "unrelated evaluator never started")
        with (directory / "launcher.log").open("w+") as log:
            app = subprocess.Popen([launcher, config, str(web_port), str(gateway_port)],
                                   env={**os.environ, "HYDRA_WEB_STATE_DIR": str(directory / "state")},
                                   start_new_session=True, stdout=log, stderr=log)
            try:
                def web_ready():
                    if app.poll() is not None:
                        raise AssertionError(f"Hydra launcher exited with status {app.returncode}")
                    try:
                        status, _ = request(web_port, "GET", "/jobset/shutdown/gated")
                        return status == 200
                    except OSError:
                        return False

                wait_for(web_ready, "Hydra web launcher did not become ready")
                status, body = request(gateway_port, "POST", "/api/v1/jobsets/shutdown/gated/trigger",
                                       b'{"force":true}')
                assert status == 202, (status, body)
                owned, child = wait_for(lambda: process_ids(owned_marker), "owned evaluator never started")
                assert os.getpgid(owned) == os.getpgid(child) == owned

                app.send_signal(signal.SIGTERM)
                assert app.wait(timeout=10) == 143
                assert not Path(f"/proc/{owned}").exists(), "gateway did not reap its evaluator"
                wait_for(lambda: not live(child), "owned evaluator subprocess remained live")
                assert all(live(pid) for pid in unrelated_pids), "shutdown reached an unrelated evaluator"
            except (AssertionError, OSError, subprocess.TimeoutExpired) as failure:
                log.seek(0)
                raise AssertionError(f"{failure}\nHydra launcher output:\n{log.read()}") from failure
            finally:
                if app.poll() is None:
                    kill_group(app.pid)
                    app.wait(timeout=5)
                if pids := process_ids(owned_marker):
                    if any(live(pid) for pid in pids):
                        kill_group(pids[0])
    finally:
        kill_group(unrelated.pid)
        unrelated.wait(timeout=5)


with tempfile.TemporaryDirectory(prefix="hydra-web-shutdown-") as workspace:
    check(sys.argv[1], Path(workspace))
