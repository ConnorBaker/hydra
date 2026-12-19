"""Exercise worker startup against independently initialized SQLite histories."""
import json
import os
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


def reject(settings, message, *options, instance=None):
    env = os.environ.copy()
    env.pop("HYDRA_WORKER_INSTANCE", None)
    if instance is not None:
        env["HYDRA_WORKER_INSTANCE"] = instance
    config.write_text(json.dumps(settings))
    bind = "127.0.0.1:50070" if options else "invalid-bind"
    process = subprocess.run([worker, *options, config, bind], env=env,
                             capture_output=True, text=True, timeout=10)
    if process.returncode == 0 or message not in process.stderr:
        raise AssertionError(f"expected {message}, got {process.stderr}")


reject(dict(direct, ledger={}), "unexpected field 'ledger'")
remote_boundary = {"directory": str(root), "retentionDirectory": str(root / "results")}
reject(dict(direct, managedNix={"directory": str(root)}), "remote managed execution requires retention")
reject(dict(direct, managedNix=remote_boundary, namedAuthority=dict(remote, trustDirectSuccess=True)),
       "without warmPool or direct trust")
reject(dict(direct, namedAuthority=dict(remote, scope="")), "64 lowercase hexadecimal")
reject(dict(direct, namedAuthority=dict(remote, port=65536)), "port in 1 through 65535")
reject(dict(direct, namedAuthority=dict(remote, trustDirectSucess=True)), "unexpected field")
reject(dict(pins, ledger={"trustDirectSuccess": True}), "unexpected field 'trustDirectSuccess'",
       "--serve-named-authority")
# For workers the invalid address is parsed after claim mode. It also
# prevents accidentally starting a server if a negative case regresses.
warm = dict(direct, namedAuthority=dict(remote, warmPool=True))
uid = "861bcc80-b040-403c-b980-00aa362e42ee"
reject(warm, "requires HYDRA_WORKER_INSTANCE")
reject(dict(warm, managedNix=remote_boundary), "without warmPool or direct trust", instance=uid)
for bad in ("", " ", "x/y", "pod\n", "a" * 129):
    reject(warm, "invalid worker instance", instance=bad)
for bad in (None, "true", 1):
    reject(dict(direct, namedAuthority=dict(remote, warmPool=bad)), "Bool", instance=uid)
reject(dict(direct, namedAuthority=dict(remote, warmPool=True, instance=uid)), "unexpected field 'instance'")
reject(dict(direct, warmPool=True), "unexpected field 'warmPool'")
reject(direct, "requires namedAuthority.warmPool", instance=uid)
reject(dict(direct, namedAuthority=dict(remote, warmPool=False)), "requires namedAuthority.warmPool", instance=uid)
reject({"ledger": {"warmPool": True}}, "require namedAuthority.warmPool")
reject({"ledger": {}, "warmPool": True}, "require namedAuthority.warmPool")
reject({"ledger": {}}, "require namedAuthority.warmPool", instance=uid)
reject(warm, "expected IPv4 HOST:PORT", instance=uid)
reject(direct, "expected IPv4 HOST:PORT")
reject(dict(direct, namedAuthority=dict(remote, warmPool=False)), "expected IPv4 HOST:PORT")
print("Named worker startup checked the warm pool instance and ordinary direct mode.")
print("Named worker startup rejected mixed modes, invalid routes and misplaced trust settings.")

# An invalid listen address stops after provisioning, before network access.
cache = "http://cache.test"
daemon = "daemon?real=/host/nix/store"
scope = dict(key="builder", originStore=daemon, targetStore=daemon,
             systems=["x86_64-linux"], derivationCache=cache)
reject(dict(warm, launchScopes=[scope]), "expected IPv4 HOST:PORT", instance=uid)
reject(dict(direct, launchScopes=[scope]), "expected IPv4 HOST:PORT")
for change in (dict(targetStore="local"), dict(originStore=cache, targetStore=cache),
               dict(originStore=daemon + "&foo=1", targetStore=daemon + "&foo=1")):
    reject(dict(warm, launchScopes=[scope | change]), "requires one local or daemon store", instance=uid)
for invalid in (cache + "?trusted=true", cache + " path", cache + "\x00", "http:///cache",
                "http://host:65536", "file://relative"):
    reject(dict(direct, launchScopes=[dict(scope, derivationCache=invalid)]), "without store options")
reject(dict(nix=sqlite, nixStore=sqlite, ledger={"pool": "other", "durableLaunches": True}, launchScopes=[scope]),
       "requires managed Nix execution or namedAuthority")
print("Direct cache settings require a provisioned named route and one receiving store.")

# A valid footprint configuration must reach listenAddress. No authority,
# Nix store or managed execution directory is needed for these checks.
identity = "host-a/store-1"
listen = "expected IPv4 HOST:PORT"
footprint = dict(warm, footprintScope=identity, launchScopes=[scope])
local = dict(scope, originStore="local", targetStore="local")
managed = dict(nix=sqlite, nixStore=sqlite, managedNix={"directory": str(root)},
               ledger={"backend": "named-sqlite", "pool": "test", "claimant": "19", "durableLaunches": True},
               footprintScope=identity, launchScopes=[local])
reject(footprint, listen, instance=uid)
plain = dict(scope, originStore="daemon", targetStore="daemon")
reject(dict(direct, footprintScope=identity, launchScopes=[plain]), listen)
reject(managed, listen)
# Only ordinary direct workers sharing the named ledger can retain observations.
retention = "retainObservations requires a direct named-sqlite worker"
reject(dict(direct, retainObservations=True), retention)
reject(dict(direct, retainObservations=False), listen)
reject(dict(managed, retainObservations=True), retention)
retaining = dict(nix=sqlite, nixStore=sqlite, ledger=managed["ledger"], retainObservations=True)
for invalid in ({"backend": "sqlite"}, {"durableLaunches": False},
                {"claimant": None}, {"evidencedResults": True}):
    reject(dict(retaining, ledger=dict(retaining["ledger"], **invalid)), retention)
reject(retaining, listen)
reject(dict(retaining, recordActivities=True), listen)
reject(dict(managed, launchScopes=[scope]), "managed Nix launch scopes require a prepared local store")
reject(dict(managed, ledger={"pool": "test", "durableLaunches": True}),
       "footprintScope requires a named claimant")
reject(dict(managed, ledger={"pool": "test", "durableLaunches": True, "claimant": "19"}),
       "footprintScope requires a named authority")
for bad in (" ", "a" * 257, "a\x00b"):
    reject(dict(footprint, footprintScope=bad), "footprintScope requires a valid identity", instance=uid)
reject(dict(footprint, launchScopes=[]), "footprintScope requires a valid identity", instance=uid)

other = dict(scope, key="other")
reject(dict(footprint, launchScopes=[scope, other]), listen, instance=uid)
for routes in ([dict(scope, derivationCache=None)], [dict(scope, storeDir="/other")],
               [scope, dict(other, derivationCache=None)],
               [scope, dict(other, originStore="daemon", targetStore="daemon")],
               [scope, dict(local, key="other")]):
    reject(dict(footprint, launchScopes=routes), "footprintScope requires one target", instance=uid)
print("Footprint startup checked the named claimant, identity, cache and destination store.")
