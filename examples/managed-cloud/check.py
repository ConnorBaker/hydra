"""Run the rendered headless registration path against a private PostgreSQL socket."""

from contextlib import contextmanager
from http.client import HTTPConnection
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
from tempfile import TemporaryDirectory
import time


def run(*args):
    return subprocess.check_output(args, timeout=20, text=True).strip()


@contextmanager
def serve(binary, config, work, *, reconcile=False):
    with socket.socket() as probe:
        probe.bind(("127.0.0.1", 0))
        port = probe.getsockname()[1]
    args = [binary, "--reconcile", config] if reconcile else [binary, config, str(port)]
    log = work / "service.log"
    with log.open("w") as output, subprocess.Popen(args, cwd=work, stderr=output) as process:
        try:
            for _ in range(100):
                if process.poll() is not None:
                    raise RuntimeError(log.read_text())
                if reconcile:
                    if "Hydra reconciliation started" in log.read_text():
                        break
                    time.sleep(0.1)
                    continue
                try:
                    with socket.create_connection(("127.0.0.1", port), timeout=1):
                        break
                except OSError:
                    time.sleep(0.1)
            else:
                raise TimeoutError(log.read_text())
            yield port
        finally:
            process.terminate()
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                process.kill()


def trigger(port, token, discard=False):
    client = HTTPConnection("127.0.0.1", port, timeout=8)
    try:
        client.request("POST", "/api/v1/jobsets/demo/hello/trigger",
                       json.dumps({"force": False, "triggerId": token}),
                       {"Content-Type": "application/json"})
        if not discard:
            response = client.getresponse()
            assert response.status in (200, 202), response.read()
            return json.load(response)
    finally:
        client.close()


def check(binary, profile, work):
    gateway = profile["gateway"]
    remote = gateway["remote"]
    registry = remote["registry"]
    worker = profile["worker"]
    assert worker["ledger"] == registry | remote["reservations"] | {"durableLaunches": True}
    assert worker["profiles"] == remote["realizationWorker"]["profiles"]
    assert profile["evaluator"]["profiles"] == [
        {k: gateway["jobsets"][0][k] for k in ("source", "evaluationArgs")}
        | {"key": remote["profiles"][0]["profile"]}
    ]
    assert remote["headlessReconciliation"] and registry["backend"] == "postgres"
    assert "sslmode=verify-full" in profile["serviceFile"].splitlines()
    assert "target_session_attrs=read-write" in profile["serviceFile"].splitlines()

    # No evaluator or builder is needed for durable ingress.
    for role in ("evaluator", "realizationWorker"):
        remote[role]["host"] = "127.0.0.1"
    service = registry["postgres"]["service"]
    assert profile["serviceFile"].splitlines()[0] == f"[{service}]"
    service_file = work / "pg_service.conf"
    service_file.write_text(f"[{service}]\nhost={work}\nuser=postgres\ndbname=postgres\n")
    registry["postgres"]["serviceFile"] = str(service_file)
    registry["executable"] = shutil.which("psql")
    config = work / "gateway.json"
    config.write_text(json.dumps(gateway))

    def sql(statement):
        return run("psql", "-XAtw", "-h", work, "-U", "postgres", "-c", statement)

    # Ensure the very same profile opens in the listener-free controller.
    with serve(binary, config, work, reconcile=True):
        assert sql("SELECT count(*) FROM hydra_jobset_run_registry.runs") == "0"

    runs = "SELECT invocation FROM hydra_jobset_run_registry.runs"
    with serve(binary, config, work) as first:
        trigger(first, "lost", discard=True)
        for _ in range(80):
            original = sql(runs)
            if original:
                break
            time.sleep(0.1)
        assert original.isdecimal(), original

    with serve(binary, config, work) as replacement:
        replay = trigger(replacement, "lost")
        assert replay["replayed"] and str(replay["runId"]) == original
        fresh = trigger(replacement, "fresh")
        assert fresh["durable"] and not fresh["replayed"] and str(fresh["runId"]) != original
        assert sorted(sql(runs).splitlines()) == sorted([original, str(fresh["runId"])])
        assert sql("SELECT count(*) FROM hydra_reserved_evaluation.slot_grants") == "0"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("checks require Python assertions")
    _, gateway, rendered = sys.argv
    for key in list(os.environ):
        if key.startswith("PG"):
            del os.environ[key]
    bundle = Path(rendered)
    profile = {role: json.loads((bundle / f"{role}.json").read_text())
               for role in ("gateway", "evaluator", "worker")}
    profile["serviceFile"] = (bundle / "pg_service.conf").read_text()
    with TemporaryDirectory() as directory:
        work = Path(directory).resolve()
        if not str(work).isascii() or any(c not in "/-._" and not c.isalnum() for c in str(work)):
            raise ValueError("choose a simple absolute temporary directory")
        data = work / "data"
        run("initdb", "-D", data, "-U", "postgres", "-A", "trust", "--no-locale", "-E", "UTF8")
        run("pg_ctl", "-D", data, "-l", work / "postgres.log",
            "-o", f"-c listen_addresses='' -k '{work}'", "-w", "start")
        try:
            check(Path(gateway).resolve(), profile, work)
        finally:
            run("pg_ctl", "-D", data, "-m", "immediate", "-w", "stop")
    print("Recovered one lost trigger and registered a distinct trigger after replacement.")
