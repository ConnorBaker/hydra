"""Exercise worker startup against independently initialized SQLite histories."""
import json
from pathlib import Path
import socket
import subprocess
import sys
import time

worker, sqlite, directory = sys.argv[1:]
root = Path(directory).resolve()
root.mkdir(parents=True, exist_ok=True)
active, inactive = root / "active.db", root / "inactive.db"
config, shim, hit = root / "worker.json", root / "redirect", root / "redirected"


def start(database, durable, redirect=None, refusal=None):
    """Route only one class of SQL statement to the inactive ledger."""
    if redirect:
        hit.unlink(missing_ok=True)
        shim.write_text(f"""#!{sys.executable}
import os, sys
args = sys.argv[1:]
if {redirect!r} in args[-1]:
    open({str(hit)!r}, 'w').close()
    args[args.index("--") + 1] = {str(inactive)!r}
os.execv({sqlite!r}, [{sqlite!r}] + args)
""")
        shim.chmod(0o700)
    config.write_text(json.dumps({
        "nix": sqlite, "nixStore": sqlite,
        "ledger": {
            "executable": str(shim) if redirect else sqlite,
            "database": str(database), "pool": "test", "slots": 1,
            "durableLaunches": durable,
        },
    }))
    with socket.socket() as listener:
        listener.bind(("127.0.0.1", 0))
        host, port = listener.getsockname()
    with subprocess.Popen([worker, config, f"{host}:{port}"],
                          stderr=subprocess.PIPE, text=True) as process:
        try:
            deadline = time.monotonic() + 20
            while process.poll() is None:
                if time.monotonic() >= deadline:
                    raise TimeoutError("worker did not start or reject configuration")
                try:
                    with socket.create_connection((host, port), timeout=0.1):
                        break
                except OSError:
                    time.sleep(0.02)
            if redirect and not hit.exists():
                raise AssertionError(f"redirect was never exercised for {redirect}")
            if process.poll() is None:
                if refusal:
                    raise AssertionError(f"worker served despite {redirect or refusal}")
            else:
                error = process.stderr.read()
                if not refusal or process.returncode == 0 or refusal not in error:
                    raise AssertionError(f"unexpected worker exit {process.returncode}: {error}")
        finally:
            if process.poll() is None:
                process.kill()


def dump(database):
    return subprocess.check_output([sqlite, "-init", "/dev/null", database, ".dump"])


start(active, True)
start(inactive, False)
start(active, False, refusal="requires durable worker launch tracking")
before = dump(active), dump(inactive)
start(active, False, "hydra_worker_launch_authority", "matches = 1")
start(active, True, "hydra_worker_launch_authority", "matches = 1")
start(active, False, "hydra_native_worker_scope", "matches = 1")
if before != (dump(active), dump(inactive)):
    raise AssertionError("startup changed a ledger during a redirect")
# An empty authority table represents an activation that could not yet proceed.
# Redirect just the second query, leaving the table discovery on the active DB.
subprocess.run([sqlite, "-init", "/dev/null", inactive,
                "CREATE TABLE hydra_worker_launch_authority "
                "(enabled INTEGER PRIMARY KEY CHECK (enabled = 1)) STRICT;"], check=True)
before = dump(active), dump(inactive)
start(active, False, "SELECT enabled FROM hydra_worker_launch_authority", "matches = 1")
if before != (dump(active), dump(inactive)):
    raise AssertionError("launch mode lookup changed a ledger")
start(active, True)
start(inactive, False)
print("Worker startup checked launch mode, journal activation and scope on the opened SQLite ledger.")

# Reject conflicting modes and malformed routes before contacting the authority.
pins = {"history": "a" * 64, "scope": "b" * 64}
remote = dict(pins, claimant="19", host="127.0.0.1", port=50075)
direct = {"nix": sqlite, "nixStore": sqlite, "namedAuthority": remote}


def reject(settings, message, *options):
    config.write_text(json.dumps(settings))
    process = subprocess.run([worker, *options, config, "127.0.0.1:50070"],
                             capture_output=True, text=True, timeout=10)
    if process.returncode == 0 or message not in process.stderr:
        raise AssertionError(f"expected {message}, got {process.stderr}")


reject(dict(direct, ledger={}), "unexpected field ledger")
reject(dict(direct, managedNix={"directory": str(root)}), "unexpected field managedNix")
reject(dict(direct, namedAuthority=dict(remote, scope="")), "64 lowercase hexadecimal")
reject(dict(direct, namedAuthority=dict(remote, port=65536)), "port in 1 through 65535")
reject(dict(direct, namedAuthority=dict(remote, trustDirectSucess=True)), "unexpected field")
reject(dict(pins, ledger={"trustDirectSuccess": True}), "unexpected field trustDirectSuccess",
       "--serve-named-authority")
print("Named worker startup rejected mixed modes, invalid routes and misplaced trust settings.")
