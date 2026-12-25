"""Shared Python test-harness utilities for lean-tests and nixos-tests."""

from contextlib import ExitStack
import json
from pathlib import Path
import socket
import subprocess
import time
from urllib.request import Request, urlopen


def wait_for(
    probe,
    label="condition",
    *,
    timeout=45.0,
    interval=0.1,
    catch=(OSError,),
    error=RuntimeError,
):
    """Poll `probe()` until it returns a truthy value or `timeout` seconds elapse."""
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        try:
            if result := probe():
                return result
        except catch:
            pass
        time.sleep(interval)
    raise error(f"fixture timed out: {label}")


def stop_process(process, *, timeout=3.0):
    """Terminate `process` cleanly, falling back to SIGKILL after `timeout` seconds."""
    if process.poll() is None:
        process.terminate()
        try:
            process.wait(timeout=timeout)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait(timeout=timeout)


def free_ports(count=1, *, host="127.0.0.1"):
    """Reserve `count` distinct ephemeral TCP ports on `host` and return them."""
    with ExitStack() as sockets:
        reserved = [sockets.enter_context(socket.socket()) for _ in range(count)]
        for candidate in reserved:
            candidate.bind((host, 0))
        return [candidate.getsockname()[1] for candidate in reserved]


def http_json(url, payload=None, *, method=None, headers=None, timeout=4.0):
    """Send an HTTP request (JSON-encoding `payload` when provided) and parse the JSON reply."""
    data = json.dumps(payload).encode() if payload is not None else None
    request_headers = {"Content-Type": "application/json"} if payload is not None else {}
    if headers:
        request_headers.update(headers)
    request = Request(url, data=data, headers=request_headers, method=method)
    with urlopen(request, timeout=timeout) as reply:
        return json.load(reply)


def json_file(path, value):
    """Write `value` as JSON to `path` and return `path` as a `Path`."""
    target = Path(path)
    target.write_text(json.dumps(value))
    return target
