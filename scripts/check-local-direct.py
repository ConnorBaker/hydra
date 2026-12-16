"""Check packaged Linux launchers against the local Nix daemon.

Run from the repository root on Linux with a running multi-user Nix installation.
    mkdir -p .lake/tmp
    export TMPDIR="$PWD/.lake/tmp"
    nix build --no-update-lock-file --out-link .lake/direct .#hydra-local-direct
    nix shell --inputs-from . --no-update-lock-file nixpkgs#python3 nixpkgs#nix --command python3 scripts/check-local-direct.py .lake/direct/bin/hydra

For the service checks, use hydra-local with --bundled, or hydra-local-web
with --split EVALUATOR WORKER and nixpkgs#grpc-health-probe in the shell.
See .github/workflows/launcher-arm-linux.yml for the pinned invocations.
"""

import argparse
from contextlib import closing, contextmanager, ExitStack
import http.client
import json
import os
from pathlib import Path
import re
import secrets
import shutil
import socket
import sqlite3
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


def configure_services(example, ports):
    source = example / "jobs.nix"
    drv = subprocess.check_output(["nix-instantiate", "--store", "daemon", source, "-A", "greeting"],
                                  text=True).strip()
    output = subprocess.check_output(["nix-store", "--store", "daemon", "--query", "--outputs", drv],
                                     text=True).strip()
    if Path(output).exists():
        raise RuntimeError("the marked greeting was already realized")

    artifact = dict(key="greeting", derivationPath=drv, outputName="out", outputPath=output,
                    originStore="daemon", targetStore="daemon")
    db = str(example / "control.sqlite")
    quota = dict(pool="ordinary", slots=1)
    gateway = json.loads((example / "gateway.json").read_text())
    (jobset,) = gateway["jobsets"]
    jobset["source"] = str(source)
    remote = dict(
        evaluator=dict(authority="local-evaluator", host="127.0.0.1", port=ports[0]),
        profiles=[dict(project="local", jobset="hello", profile="hello")],
        registry=dict(backend="sqlite", database=db), reservations=quota,
        realizationWorker=dict(name="local-worker", host="127.0.0.1", port=ports[1], profiles=[artifact]),
    )
    gateway.update(tools=dict(store="daemon"), remote=remote)
    evaluator = dict(journal=str(example / "journal.sqlite"),
                     profiles=[dict(key="hello", source=str(source), evaluationArgs=jobset["evaluationArgs"])])
    worker = dict(ledger=quota | dict(database=db, durableLaunches=True), profiles=[artifact])
    for role, settings in (("gateway", gateway), ("evaluator", evaluator), ("worker", worker)):
        (example / f"{role}.json").write_text(json.dumps(settings))
    return drv, output


def check_receipts(example, run, token, expected):
    """Compare the browser run with this isolated registration, evaluator and worker history."""
    (build,) = run["builds"]
    drv, output = expected
    if build["worker"] != "local-worker" or (build["derivationPath"], build["outputPath"]) != expected:
        raise RuntimeError("unexpected worker or result")

    def one(db, query):
        (row,) = db.execute(query)
        return row

    def reader(name):
        return closing(sqlite3.connect((example / name).as_uri() + "?mode=ro", uri=True))

    with reader("control.sqlite") as db, reader("journal.sqlite") as journal:
        invocation, scope, trigger, submission, raw = one(
            db, "SELECT invocation, scope, trigger, submission, binding FROM hydra_jobset_runs")
        if (invocation != run["id"] or json.loads(scope) != ["local", "hello"]
                or trigger != token or json.loads(submission) is not False):
            raise RuntimeError("registration does not match the submitted form")
        binding = json.loads(raw)
        source = str(example / "jobs.nix")
        if run["source"] != source or binding["source"] != source or binding["selections"] != [build["selection"]]:
            raise RuntimeError("registration does not match the displayed job")
        producer = binding["producer"]
        profile = bytes(producer["journalSource"])
        operation = bytes(producer["operation"])
        producer_input = json.loads(profile)
        if (producer["authority"] != "local-evaluator" or producer["profile"] != "hello"
                or len(operation) != 32 or producer_input["profile"] != "hello"
                or producer_input["source"] != source
                or [*producer_input["evaluationArgs"], source] != binding["arguments"]):
            raise RuntimeError("unexpected evaluator binding")
        attempt = one(journal, "SELECT invocation, number, source, outcome FROM hydra_eval_attempts")
        key = str(invocation), "0"
        if attempt != (*key, b"\0hydra.jobset-operation.v1" + operation + profile, b'"completed"'):
            raise RuntimeError("journal attempt does not match the registered operation")
        report = one(journal, "SELECT invocation, number, ordinal, report FROM hydra_eval_reports")
        job = json.loads(report[3])
        if (report[:3] != (*key, "0") or job["attrPath"] != ["greeting"]
                or job["drvPath"] != drv or job["outputs"] != {"out": output}):
            raise RuntimeError("unexpected evaluator report")
        intent = one(db, "SELECT request_id, invocation, attempt_number, job_name, selection, ordinal, evidence "
                         "FROM hydra_realization_intents")
        if (intent[1:6] != (*key, b'["greeting"]', b"out", "0")
                or json.loads(intent[6]) != dict(derivationPath=drv, outputs=[["out", output]])):
            raise RuntimeError("unexpected realization request")
        # The inventory offsets unsigned request IDs into SQLite's signed integer range.
        request = str(intent[0] + (1 << 63))
        grant = one(db, "SELECT request_id, generation, operation, assignment, slot_held, descriptor "
                        "FROM hydra_reserved_grants")
        prefix = b"hydra-realization:1:"
        expected_descriptor = dict(derivationPath=drv, outputName="out", outputPath=output, profile="greeting",
                                   originStore="daemon", targetStore="daemon", storeDir="/nix/store")
        if not grant[5].startswith(prefix) or json.loads(grant[5][len(prefix):]) != expected_descriptor:
            raise RuntimeError("grant does not cover the displayed output")
        winner = one(db, "SELECT request_id, generation, winning_operation, state FROM hydra_reserved_requests")
        launch = one(db, "SELECT request_id, generation, assignment, state FROM hydra_worker_launches")
        if (grant[0] != request or grant[4] != 1 or winner != (*grant[:3], "succeeded")
                or launch[:3] != (request, grant[1], grant[3]) or launch[3] not in ("claimed", "retired-claimed")):
            raise RuntimeError("expected the successful ordinary launch to remain charged")
        print(f"Run {invocation} matched the registration, evaluator report and request {request}. "
              f"Launch {launch[3]} still held one slot.")


def check_health(process, address):
    deadline = time.monotonic() + 30
    while process.poll() is None:
        result = subprocess.run(["grpc-health-probe", f"-addr={address}"], capture_output=True, timeout=5)
        if result.returncode == 0 and process.poll() is None:
            print(f"Provider {process.pid} healthy at {address}", flush=True)
            return
        if time.monotonic() >= deadline:
            raise TimeoutError(f"provider at {address} is unhealthy: {result.stderr}")
        time.sleep(0.25)
    raise RuntimeError(f"provider at {address} exited with {process.returncode}")


@contextmanager
def provider(binary, config, address):
    with subprocess.Popen([binary, config, address], env=dict(os.environ, IETS_CACHE="false")) as process:
        try:
            check_health(process, address)
            yield
            check_health(process, address)
        finally:
            process.terminate()
            try:
                process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                process.kill()
                raise


def check_greeting(launcher, folder, split, bundled):
    example = shutil.copytree("examples/local", folder / "examples/local")
    marker = secrets.token_bytes(16)
    (example / "files/marker").write_bytes(marker)
    deployment = example / "deployment.json"
    config = json.loads(deployment.read_text())
    with ExitStack() as sockets:
        ports = []
        for _ in range(4 if split or bundled else 2):
            sock = sockets.enter_context(socket.socket())
            sock.bind(("127.0.0.1", 0))
            ports.append(sock.getsockname()[1])
    port, gateway, *providers = ports
    config.update(webPort=port, gatewayPort=gateway)
    if bundled:
        config.update(evaluator="evaluator.json", worker="worker.json", allowUnsettledWorker=True)
    deployment.write_text(json.dumps(config))
    with ExitStack() as services:
        if split or bundled:
            expected = configure_services(example, providers)
        if split:
            for binary, role, number in zip(split, ("evaluator", "worker"), providers, strict=True):
                services.enter_context(provider(binary, example / f"{role}.json", f"127.0.0.1:{number}"))
        run, token = through_web(launcher, deployment, port, marker)
        if split or bundled:
            check_receipts(example, run, token, expected)


def through_web(launcher, deployment, port, marker):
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

    with socket.socket() as probe:
        if probe.connect_ex(("127.0.0.1", port)) == 0:
            raise RuntimeError("web listener still reachable after launcher exit")
    return run, field[1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("launcher", type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--split", nargs=2, type=Path, metavar=("EVALUATOR", "WORKER"))
    mode.add_argument("--bundled", action="store_true")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=".lake/tmp") as directory:
        check_greeting(args.launcher.resolve(strict=True), Path(directory).resolve(), args.split, args.bundled)
