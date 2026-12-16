"""Check the packaged direct launcher against the local Nix daemon.

Run from the repository root on Linux with a running multi-user Nix installation.
    mkdir -p .lake/tmp
    export TMPDIR="$PWD/.lake/tmp"
    nix build --no-update-lock-file --out-link .lake/direct .#hydra-local-direct
    nix shell --inputs-from . --no-update-lock-file nixpkgs#python3 nixpkgs#nix --command python3 scripts/check-local-direct.py .lake/direct/bin/hydra
"""

import argparse
import http.client
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import socket
import subprocess
import tempfile
import time


def verify_run(run, marker):
    print(json.dumps(run), flush=True)
    if run["status"] != "succeeded" or run["evaluation"]["status"] != "succeeded":
        raise RuntimeError("greeting run failed")
    (build,) = run["builds"]
    if build["status"] != "succeeded" or build["selection"] != {"name": ["greeting"], "output": "out"}:
        raise RuntimeError("missing successful greeting output")
    drv, output = build["derivationPath"], build["outputPath"]
    store = ["nix-store", "--store", "daemon"]
    actual = subprocess.check_output([*store, "--query", "--outputs", drv], text=True)
    if actual.splitlines() != [output] or not output.endswith("-hydra-local-greeting"):
        raise RuntimeError("displayed output differs from the daemon result")
    subprocess.run([*store, "--verify-path", drv, output], check=True)
    if (Path(output) / "marker").read_bytes() != marker:
        raise RuntimeError("output belongs to another submission")
    if (Path(output) / "greeting.txt").read_bytes() != b"Hello from Hydra!\n":
        raise RuntimeError("unexpected greeting bytes")


def check_greeting(launcher, folder):
    # Use the example's actual gateway and source with private web state.
    example = shutil.copytree("examples/local", folder / "examples/local")
    # A previous check's valid store path must not satisfy this submission.
    marker = secrets.token_bytes(16)
    (example / "files/marker").write_bytes(marker)
    deployment = example / "deployment.json"
    config = json.loads(deployment.read_text())
    with socket.socket() as web, socket.socket() as gateway:
        web.bind(("127.0.0.1", 0))
        gateway.bind(("127.0.0.1", 0))
        port = web.getsockname()[1]
        config.update(webPort=port, gatewayPort=gateway.getsockname()[1])
    deployment.write_text(json.dumps(config))

    path = "/jobset/local/hello"
    origin = f"http://127.0.0.1:{port}"

    def request(accept, trigger=None):
        headers = {"Accept": accept}
        if trigger:
            headers.update({"Origin": origin, "Referer": origin + path,
                            "Content-Type": "application/x-www-form-urlencoded"})
        connection = http.client.HTTPConnection("127.0.0.1", port, timeout=5)
        try:
            connection.request("POST" if trigger else "GET", path, trigger, headers)
            response = connection.getresponse()
            body = response.read()
            if response.status != (303 if trigger else 200):
                raise RuntimeError(f"unexpected HTTP {response.status}: {body!r}")
            return body
        finally:
            connection.close()

    def detail():
        return json.loads(request("application/json"))["latest"]

    with subprocess.Popen([launcher, deployment], env=dict(os.environ, IETS_CACHE="false")) as service:
        try:
            deadline = time.monotonic() + 45
            while True:
                if service.poll() is not None:
                    raise RuntimeError(f"launcher exited with {service.returncode}")
                try:
                    latest = detail()
                    break
                except ConnectionRefusedError:
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.25)
            if latest is not None:
                raise RuntimeError(f"expected an idle jobset, got {latest}")
            html = request("text/html")
            field = re.search(rb'<input type="hidden" name="triggerId"\s+value="([0-9a-f-]{36})">', html)
            if not field:
                raise RuntimeError("missing evaluation form identity")
            request("text/html", b"triggerId=" + field[1])
            deadline = time.monotonic() + 90
            run = detail()
            while run is None or run["status"] in ("pending", "running"):
                if time.monotonic() >= deadline:
                    raise TimeoutError(f"evaluation did not finish: {run}")
                time.sleep(0.5)
                run = detail()
            verify_run(run, marker)
        finally:
            service.terminate()
            try:
                service.wait(timeout=15)
            except subprocess.TimeoutExpired:
                service.kill()
                raise
        if service.returncode != 143:
            raise RuntimeError(f"unexpected launcher exit {service.returncode}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("launcher", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=".lake/tmp") as directory:
        check_greeting(args.launcher.resolve(strict=True), Path(directory).resolve())
