"""Compare two signed caches and a direct copy from the protected worker store."""
import base64
from contextlib import contextmanager
from functools import partial
from http.server import HTTPServer, SimpleHTTPRequestHandler
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import threading
import time

lean, worker, receiver, nix, store, transfer, root = map(Path, sys.argv[1:-1])
comparison = sys.argv[-1]
assert comparison in ("direct", "local")
root.mkdir(mode=0o700)
source = f"local?root={root}/worker"
target = f"local?root={root}/target"
pins = root / "pins"
os.environ["NIX_REMOTE"] = f"local?root={root}/default"
os.environ["NO_PROXY"] = os.environ["no_proxy"] = "127.0.0.1"


def run(*args, data=None, failure=None, lost=False):
    result = subprocess.run(args, input=data, text=True, capture_output=True, timeout=60)
    if lost:
        assert result.returncode == 42 and not result.stdout, (result.returncode, result.stdout, result.stderr)
        return
    if failure is not None:
        assert result.returncode and failure in result.stderr, (result.stdout, result.stderr)
        return
    assert result.returncode == 0, result.stderr
    return result.stdout.strip()


expr = 'let dep = builtins.toFile "dep" "input"; in builtins.toFile "root" "result ${dep}"'
path = run(nix, "--store", source, "eval", "--eval-store", source, "--raw", "--expr", expr)
claim = json.loads(run(lean, "-DwarningAsError=true", "--run", worker, nix, store, source,
                       root / "worker-pins", "worker", path, "1"))
closure = claim["closure"]
dep, = closure.keys() - {path}
assert closure[path]["references"] == [dep]


def query(selector, operation, address, **kwargs):
    return run(store, "--store", selector, "--query", operation, "--", address, **kwargs)


def check_queries(selector):
    # A valid leaf with no references must still occur in its own requisites.
    for address, row in closure.items():
        assert set(query(selector, "--references", address).splitlines()) == set(row["references"])
        expected = {dep} if address == dep else set(closure)
        assert set(query(selector, "--requisites", address).splitlines()) == expected


def check_missing(selector, address):
    for operation in ("--references", "--requisites"):
        query(selector, operation, address, failure=f"path '{address}' is not valid")


check_queries(source)


def failed_push():
    # An independent worker leaves later signed cache and direct trials cold.
    isolated = f"local?root={root}/isolated"
    directory = root / "push-cut"
    retained = root / "push-pins"
    publisher = root / "publisher"
    cache = (root / "pushed").as_uri()
    assert run(nix, "--store", isolated, "eval", "--eval-store", isolated, "--raw", "--expr", expr) == path
    evidence = run(lean, "-DwarningAsError=true", "--run", worker, nix, store, isolated,
                   retained, "worker", path, "1")
    sender = [str(x) for x in (lean, "-DwarningAsError=true", "--run", receiver, nix, store,
                              target, directory, cache, isolated)]
    # The child races the actual release API in another process. GC precedes
    # the copy, so the Nix copy cannot itself be protecting its source yet.
    publisher.write_text(f"""#!{sys.executable}
import os, subprocess, sys
assert sys.argv[1:] == ["push", {path!r}]
assert os.environ["NIX_REMOTE"] == {isolated!r}
assert os.environ["PATH"] == {str(nix.parent)!r}
subprocess.run({sender!r} + ["busy"], input={evidence!r}, text=True, check=True)
subprocess.run([{str(store)!r}, "--gc"], check=True)
subprocess.run(["nix", "copy", "--to", {cache!r}, sys.argv[2]], check=True)
sys.exit(42)
""")
    publisher.chmod(0o700)
    directory.with_suffix(".config").write_text(json.dumps({
        "host": "localhost", "port": 7101, "maxBytes": 65536, "receiver": "receiver",
        "deadlineMs": 1000, "directory": str(retained), "publisher": str(publisher),
    }))
    run(*sender, "push-cut", data=evidence)
    run(store, "--store", isolated, "--gc")
    missing = run(store, "--store", isolated, "--check-validity", "--print-invalid", path, dep)
    assert set(missing.split()) == set(closure)
    # A mere nonzero exit could hide an earlier failed assertion. Import
    # the entire cache into a fresh store after losing the source.
    recovered = f"local?root={root}/recovered"
    run(nix, "copy", "--from", cache, "--to", recovered, "--no-check-sigs", path)
    check_queries(recovered)


if comparison == "local":
    failed_push()

# An unselected ancestor distinguishes transitive discovery from adding
# the root to just the first set of outgoing edges.
outer = run(nix, "--store", source, "eval", "--eval-store", source, "--raw", "--expr",
            f'let selected = ({expr}); in builtins.toFile "outer" "uses ${{selected}}"')
assert query(source, "--references", outer) == path
assert set(query(source, "--requisites", outer).splitlines()) == set(closure) | {outer}
key = root / "test-key"
key.write_text(run(nix, "key", "generate-secret", "--key-name", "routes-1"))
public = run(nix, "key", "convert-secret-to-public", data=key.read_text())
config = os.environ["NIX_CONFIG"]
cache = root / "cache"
local = root / "reconstructed"
(local / "nar").mkdir(parents=True)
run(nix, "copy", "--from", source, "--to", f"{cache.as_uri()}?compression=none&secret-key={key}", path)
shutil.copyfile(cache / "nix-cache-info", local / "nix-cache-info")
archives = {}
for address, row in closure.items():
    info = cache / (Path(address).name[:32] + ".narinfo")
    # Keep Nix's signed metadata for both routes. Require the signature even for CA paths.
    lines = [line for line in info.read_text().splitlines(True) if not line.startswith("CA:")]
    info.write_text("".join(lines))
    shutil.copyfile(info, local / info.name)
    url, = [line[5:].strip() for line in lines if line.startswith("URL: ")]
    assert url.startswith("nar/") and "Compression: none\n" in lines
    archives[address] = url
    # Expected identity comes from the worker receipt, independently of the manifest.
    digest = base64.b64decode(row["narHash"].removeprefix("sha256-"), validate=True).hex()
    size = str(row["narSize"])
    manifest = root / (info.stem + ".manifest")
    frames = root / "frames"
    assert run(transfer, "pack", root / "worker" / address[1:], manifest, frames) == f"{digest} {size}"
    run(transfer, "restore", manifest, frames, "0" * 64, size, local / url,
        failure="manifest does not name the expected NAR")
    assert not (local / url).exists()
    run(transfer, "restore", manifest, frames, digest, size, local / url)
    assert (local / url).read_bytes() == (cache / url).read_bytes()


socket = root / "receiver.sock"


@contextmanager
def daemon(location):
    command = [nix, "daemon", "--store", location, "--socket-path", socket]
    with subprocess.Popen(command) as process:
        try:
            for _ in range(100):
                if socket.is_socket():
                    break
                assert process.poll() is None
                time.sleep(0.05)
            else:
                raise TimeoutError(location)
            yield
        finally:
            process.terminate()
            process.wait(timeout=10)
            socket.unlink(missing_ok=True)


def trial(label, directory, route, previous=None):
    os.environ["XDG_CACHE_HOME"] = str(root / label)

    def deliver(mode, *args, evidence=claim, worker_store=source, **kwargs):
        return run(lean, "-DwarningAsError=true", "--run", receiver, nix, store, target,
                   pins, route, worker_store, mode, *args, data=json.dumps(evidence), **kwargs)

    def check(action, location=target, **kwargs):
        return run(lean, "-DwarningAsError=true", "--run", worker, nix, store, location,
                   pins, action, reply["reference"], claim["reference"], data=json.dumps(claim), **kwargs)

    assert set(run(store, "--store", target, "--check-validity", "--print-invalid", path, dep).split()) == set(closure)
    # The files exist outside Nix. A successful action with no import cannot confirm them.
    os.environ["NIX_CONFIG"] = config + "\ntrusted-public-keys ="
    state = root / "pins.sender"
    event = root / "pins.sender.publication"
    export = root / "pins.order"
    endpoint = {"host": "localhost", "port": 7101, "maxBytes": 65536, "receiver": "receiver"}
    sender = endpoint | {"deadlineMs": 1000, "directory": str(root / "worker-pins")}
    listener = endpoint | {"directory": str(pins)}
    publisher = {"directSocket": str(socket)} if route == "direct" else {"publisher": "/push"}
    supply = {"preStaged": True} if route == "direct" else {"cache": route}
    config_file = root / "pins.config"
    listener_file = root / "pins.listener"
    config_file.write_text(json.dumps(sender | publisher))
    listener_file.write_text(json.dumps(listener | supply))
    if previous is None:
        deliver("substitute", failure="uncaught exception: named delivery issuance changed")
        deliver("reassigned", failure="uncaught exception: named delivery evidence changed")
        deliver("epoch", failure="uncaught exception: named delivery registration changed")
        worker_link, = (root / "worker-pins").glob("*.root-0")
        worker_link.rename(root / "detached-worker")
        try:
            run(store, "--store", source, "--check-validity", path, dep)
            deliver("install", failure="uncaught exception: inactive worker retention")
            assert not pins.exists()
        finally:
            (root / "detached-worker").rename(worker_link)
    # Stop between the event and pending ACK renames, then restart.
    staging = root / "pins.sender.new"
    staging.mkdir()
    deliver("cut", failure="expected a regular named delivery file")
    staging.rmdir()
    pinned = event.read_bytes()
    issued = json.loads(pinned)
    assert issued == json.loads((root / "pins.order.issuance").read_bytes())
    assert issued["registration"] == {"producer": {"historyEpoch": "21"}}
    assert issued["winner"]["assignment"] == 2 and issued["winner"]["path"] == path
    assert not state.exists()
    deliver("pending")
    if previous is None:
        # The same exported order cannot carry a different launch or segmented job.
        other = root / "other"
        other.write_bytes(export.read_bytes())
        for field in ("launch", "job"):
            changed = json.loads(pinned)
            if field == "launch":
                changed["registration"]["producer"]["historyEpoch"] = "22"
            else:
                changed["request"]["selection"]["job"] = changed["citation"]["job"] = ["a", "b"]
            (root / "other.issuance").write_text(json.dumps(changed))
            deliver("preflight", other, state, failure="named delivery publication changed")
        deliver("preflight", export, root / "pins.order.issuance", failure="overlapping named delivery paths")
        assert not state.exists() and event.read_bytes() == pinned
    deliver("noop", failure="nix path-info --recursive")
    expected = {"order": issued["order"], "report": None}
    if route == "direct":
        expected["directRoute"] = {"host": sender["host"], "port": sender["port"], "socket": str(socket)}
    assert json.loads(state.read_bytes()) == expected
    deliver("pending")
    if route != "direct":
        deliver("install", failure="is untrusted")
        os.environ["NIX_CONFIG"] = config + f"\ntrusted-public-keys = {public}"
    if previous is not None:
        pending = state.read_bytes()
        deliver("interrupt", lost=True)
        assert run(store, "--store", target, "--check-validity", "--print-invalid", path, dep) == path
        assert state.read_bytes() == pending and event.read_bytes() == pinned
        assert not list(pins.glob("*.root-*"))
        deliver("pending")
        run(store, "--store", target, "--gc")
        invalid = run(store, "--store", target, "--check-validity", "--print-invalid", path, dep)
        assert set(invalid.split()) == set(closure)
        run(store, "--store", source, "--gc")
        run(store, "--store", source, "--check-validity", path, dep)
    if route == "direct":
        deliver("partial", failure="nix path-info --recursive")
        deliver("pending")
    else:
        withheld = directory / archives[path]
        withheld.rename(root / "withheld")
        deliver("install", failure=f"file '{archives[path]}' does not exist in binary cache")
        (root / "withheld").rename(withheld)
    # Each route imported only the dependency. The receiver must still require the root.
    assert run(store, "--store", target, "--check-validity", "--print-invalid", path, dep) == path
    if previous is None:
        reply = json.loads(deliver("install"))
    else:
        # Lose the reply after installation. A detached receiver must not
        # turn the pending state into a publication on the next probe.
        pending = state.read_bytes()
        if route == "direct":
            for extra in [{}, {"preStaged": False}, {"preStaged": True, "cache": local.as_uri()}]:
                listener_file.write_text(json.dumps(listener | extra))
                deliver("wrong-store", failure="expected exactly one receiving cache or pre-staged input")
            listener_file.write_text(json.dumps(listener | supply))
            for settings, error in [
                ({}, "expected exactly one"),
                (publisher | {"publisher": "/push"}, "expected exactly one"),
                (publisher | {"directory": "other"}, "unexpected named delivery source directory"),
                ({"directSocket": str(socket) + "?root=/other"}, "invalid named delivery socket"),
                ({"directSocket": str(socket) + ".other"}, "named delivery route changed"),
                ({"publisher": "/push"}, "named delivery route changed"),
            ]:
                config_file.write_text(json.dumps(sender | settings))
                deliver("preflight", export, state, failure=error)
                assert state.read_bytes() == pending
            config_file.write_text(json.dumps(sender | publisher))
            # A socket is only a locator. Point it at a different daemon first.
            wrong = f"local?root={root}/wrong"
            with daemon(wrong):
                deliver("wrong-store", failure="nix path-info --recursive")
            run(store, "--store", wrong, "--check-validity", path, dep)
            assert run(store, "--store", target, "--check-validity", "--print-invalid", path, dep) == path
            assert state.read_bytes() == pending and event.read_bytes() == pinned
            run(store, "--store", target, "--gc")
            invalid = run(store, "--store", target, "--check-validity", "--print-invalid", path, dep)
            assert set(invalid.split()) == set(closure)
            with daemon(target):
                deliver("lost", failure="lost first confirmation")
        else:
            deliver("lost", failure="lost first confirmation")
        installed = json.loads(next(pins.glob("*.delivery.json")).read_text())["report"]
        link, = pins.glob("*.root-0")
        link.rename(root / "detached")
        try:
            deliver("resume", failure="destination retention is not active")
            deliver("pending")
            assert state.read_bytes() == pending and event.read_bytes() == pinned
        finally:
            (root / "detached").rename(link)
        # A successful pass over a truncated inventory says nothing about this order.
        inventory = root / "pins.inventory"

        def sweep(entries, confirmed=0, skipped=0, unresolved=0):
            inventory.write_text(json.dumps({"entries": entries}))
            summary, probes = json.loads(deliver("sweep"))
            assert summary == {"confirmed": confirmed, "skipped": skipped, "unresolved": unresolved}
            assert probes == confirmed

        sweep([])
        deliver("pending")
        assert state.read_bytes() == pending and event.read_bytes() == pinned
        rows = [{"sender": str(root / "pins.config"), "ack": str(state)}]
        if route == "direct":
            for changed in [{"port": 7102}, {"host": "other"}, {"directSocket": str(socket) + ".other"},
                            {"publisher": "/push"}]:
                config_file.write_text(json.dumps(sender | publisher | changed))
                sweep(rows, unresolved=1)
                assert state.read_bytes() == pending
            config_file.write_text(json.dumps(sender | publisher))
        sweep(rows, confirmed=1)
        reply = json.loads(state.read_bytes())["report"]
        sweep(rows, skipped=1)
        assert reply["reference"] == installed["reference"] and reply["tag"] != installed["tag"]
        assert json.loads(state.read_bytes())["report"] == reply
    assert event.read_bytes() == pinned
    order = json.loads((root / "pins.order").read_text())
    assert issued["request"]["selection"]["job"] == ["a.b"]
    assert issued["order"] == order and order["assignment"] == "2" and order["receipt"] == claim
    assert order == json.loads(next(pins.glob("*.delivery.json")).read_text())["order"]
    run(store, "--store", target, "--gc")
    check_queries(target)
    check_missing(target, outer)
    # Same paths and NARs, different store. The receiving reference still
    # names the original binding and cannot certify the worker store.
    check_queries(source)
    check("observe", location=source, failure="retention binding conflicts with the configured registry")
    fresh = json.loads(check("observe"))
    for observed in (reply, fresh):
        assert observed["roots"] == claim["roots"] and observed["closure"] == closure
    assert fresh["reference"] == reply["reference"] and fresh["tag"] != reply["tag"]
    saved = state.read_bytes()
    first = json.loads(saved)
    if previous is None:
        legacy = root / "legacy"
        legacy.write_bytes(saved)
        deliver("preflight", export, legacy, failure="cannot attach an issuance to existing delivery state")
        assert legacy.read_bytes() == saved and not (root / "legacy.publication").exists()
    deliver("current")
    assert first["order"] == order and first["report"]["reference"] == fresh["reference"]
    if previous is not None:
        deliver("stale", root / "http-sender")
        conflict = "named delivery route changed" if route == "direct" else "changed receiving reference"
        deliver("handoff", root / "http-sender", failure="uncaught exception: " + conflict)
    link, = pins.glob("*.root-0")
    link.rename(root / "detached")
    try:
        run(store, "--store", target, "--check-validity", path, dep)
        deliver("stale")
        deliver("restart", failure="uncaught exception: destination retention is not active")
        deliver("wire", failure="uncaught exception: unconfirmed observation")
        deliver("handoff", failure="uncaught exception: destination retention is not active")
    finally:
        (root / "detached").rename(link)
    assert json.loads(check("observe"))["reference"] == fresh["reference"]
    replayed = json.loads(deliver("wire"))
    assert replayed["reference"] == fresh["reference"] and replayed["closure"] == closure
    assert replayed["roots"] == claim["roots"] and state.read_bytes() == saved
    if previous is not None:
        # The second worker handle protects only the common dependency.
        origin = root / "worker-pins"
        sibling = json.loads(run(lean, "-DwarningAsError=true", "--run", worker, nix, store, source,
                                 origin, "worker", dep, "2"))
        assert sibling["closure"] == {dep: closure[dep]}
        mixed = dict(first["report"], roots=sibling["roots"], closure=sibling["closure"])
        (root / "mixed").write_text(json.dumps(dict(first, report=mixed)))
        deliver("handoff", root / "mixed", failure="uncaught exception: saved retention report mismatch")
        selected, = origin.glob("*-1-0.root-0")
        other, = origin.glob("*-2-0.root-0")
        assert selected.is_symlink() and other.is_symlink() and not list(origin.glob("*.released"))
        run(store, "--store", source, "--gc")
        run(store, "--store", source, "--check-validity", path, dep)
        # Both stores have the same closure. Keep the source handle and directory
        # fixed and substitute only the selector supplied to the release authority.
        run(store, "--store", target, "--check-validity", path, dep)
        bindings = {file: file.read_bytes() for file in origin.glob("*.json")}
        assert json.loads(bindings[selected.with_suffix(".json")])["selector"] == source
        deliver("handoff", worker_store=target,
                failure="uncaught exception: retention binding conflicts with the configured registry")
        assert not list(origin.glob("*.released*"))
        assert os.readlink(selected) == path and os.readlink(other) == dep
        assert all(file.read_bytes() == original for file, original in bindings.items())
        assert state.read_bytes() == saved
        receipt, = pins.glob("*.delivery.json")
        confirmed = receipt.read_bytes()
        deliver("lost-handoff", lost=True)
        marker = selected.with_suffix(".released")
        assert marker.read_bytes() == b"" and selected.is_dir() and os.readlink(other) == dep
        original_marker = marker.stat()
        # Reconstruct the post-unlink, pre-reservation cut in isolation.
        # The persistent marker must block even an authorized resume.
        selected.rmdir()
        deliver("released")
        assert not os.path.lexists(selected)
        link.rename(root / "detached")
        try:
            deliver("handoff", failure="uncaught exception: destination retention is not active")
            assert not os.path.lexists(selected)
        finally:
            (root / "detached").rename(link)
        run(store, "--store", target, "--gc")
        current = json.loads(check("observe"))
        assert current["reference"] == fresh["reference"] and current["closure"] == closure
        assert receipt.read_bytes() == confirmed and state.read_bytes() == saved and event.read_bytes() == pinned
        # Retry repairs the missing reservation. Repeating it keeps that reservation.
        for attempt in range(2):
            current = json.loads(deliver("handoff"))
            assert current["reference"] == fresh["reference"] and current["closure"] == closure
            assert receipt.read_bytes() == confirmed and state.read_bytes() == saved and event.read_bytes() == pinned
            assert selected.is_dir() and os.readlink(other) == dep
            assert list(origin.glob("*.released")) == [marker] and os.path.samestat(original_marker, marker.stat())
            if attempt == 0:
                repaired = selected.stat()
            else:
                assert os.path.samestat(repaired, selected.stat())
        run(store, "--store", source, "--gc")
        assert run(store, "--store", source, "--check-validity", "--print-invalid", path, dep) == path
        assert not (root / "worker" / path[1:]).exists()
        check_missing(source, path)
        assert query(source, "--references", dep) == ""
        check_queries(target)
        other.rename(root / "detached-sibling")
        try:
            deliver("sibling", evidence=sibling, failure="uncaught exception: inactive sibling")
        finally:
            (root / "detached-sibling").rename(other)
        live = json.loads(deliver("sibling", evidence=sibling))
        assert live["reference"] == sibling["reference"] and live["closure"] == sibling["closure"]
        # Neither source registry, source store nor transfer route is available on recovery.
        for location in (origin, root / "worker", cache, local):
            location.rename(root / (location.name + "-offline"))
        run(store, "--store", target, "--gc")
        deliver("current")
        resumed = json.loads(deliver("restart"))
        check_queries(target)
        assert resumed["reference"] == fresh["reference"] and resumed["closure"] == closure
        assert resumed["roots"] == claim["roots"] and state.read_bytes() == saved
    check("release")
    deliver("stale")
    assert event.read_bytes() == pinned and state.read_bytes() == saved
    check("observe", failure="uncaught exception: destination retention is not active")
    run(store, "--store", target, "--gc")
    assert set(run(store, "--store", target, "--check-validity", "--print-invalid", path, dep).split()) == set(closure)
    for address in closure:
        check_missing(target, address)
    # Save the entire retired trial and recreate a cold store at the same configured paths.
    event.rename(root / (label + "-sender.publication"))
    (root / "pins.sender.lock").rename(root / (label + "-sender.lock"))
    state.rename(root / (label + "-sender"))
    pins.rename(root / (label + "-pins"))
    (root / "target").rename(root / (label + "-store"))
    return fresh


with HTTPServer(("127.0.0.1", 0), partial(SimpleHTTPRequestHandler, directory=cache)) as server:
    threading.Thread(target=server.serve_forever, daemon=True).start()
    try:
        http = trial("http", cache, f"http://127.0.0.1:{server.server_port}")
    finally:
        server.shutdown()
if comparison == "direct":
    received = trial("direct", None, "direct", http)
else:
    received = trial("local", local, local.as_uri(), http)
assert http["reference"] != received["reference"]
assert http["roots"] == received["roots"] and http["closure"] == received["closure"]
(root / "selection").write_text(json.dumps([received["roots"], received["closure"]], sort_keys=True))
