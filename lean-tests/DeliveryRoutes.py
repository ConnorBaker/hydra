"""Compare a signed HTTP cache and signed local cache fed by reconstructed NARs."""
import base64
from functools import partial
from http.server import HTTPServer, SimpleHTTPRequestHandler
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import threading

lean, worker, receiver, nix, store, transfer, root = map(Path, sys.argv[1:])
root.mkdir(mode=0o700)
source = f"local?root={root}/worker"
target = f"local?root={root}/target"
pins = root / "pins"
os.environ["NIX_REMOTE"] = f"local?root={root}/default"
os.environ["NO_PROXY"] = os.environ["no_proxy"] = "127.0.0.1"


def run(*args, data=None, failure=None):
    result = subprocess.run(args, input=data, text=True, capture_output=True, timeout=60)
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


def trial(label, directory, route, previous=None):
    os.environ["XDG_CACHE_HOME"] = str(root / label)

    def deliver(mode, *args, evidence=claim, worker_store=source, **kwargs):
        return run(lean, "-DwarningAsError=true", "--run", receiver, nix, store, target,
                   pins, route, worker_store, mode, *args, data=json.dumps(evidence), **kwargs)

    def check(action, **kwargs):
        return run(lean, "-DwarningAsError=true", "--run", worker, nix, store, target,
                   pins, action, reply["reference"], claim["reference"], data=json.dumps(claim), **kwargs)

    assert set(run(store, "--store", target, "--check-validity", "--print-invalid", path, dep).split()) == set(closure)
    # The files exist outside Nix. A successful action with no import cannot confirm them.
    os.environ["NIX_CONFIG"] = config + "\ntrusted-public-keys ="
    if previous is None:
        deliver("substitute", failure="uncaught exception: named delivery issuance changed")
        deliver("reassigned", failure="uncaught exception: named delivery evidence changed")
        worker_link, = (root / "worker-pins").glob("*.root-0")
        worker_link.rename(root / "detached-worker")
        try:
            run(store, "--store", source, "--check-validity", path, dep)
            deliver("install", failure="uncaught exception: inactive worker retention")
            assert not pins.exists()
        finally:
            (root / "detached-worker").rename(worker_link)
    deliver("noop", failure="nix path-info --recursive")
    deliver("install", failure="is untrusted")
    os.environ["NIX_CONFIG"] = config + f"\ntrusted-public-keys = {public}"
    withheld = directory / archives[path]
    withheld.rename(root / "withheld")
    deliver("install", failure=f"file '{archives[path]}' does not exist in binary cache")
    # The pinned Nix copy imports the dependency before it encounters the missing root.
    assert run(store, "--store", target, "--check-validity", "--print-invalid", path, dep) == path
    (root / "withheld").rename(withheld)
    reply = json.loads(deliver("install"))
    issued = json.loads((root / "pins.order.issuance").read_text())
    order = json.loads((root / "pins.order").read_text())
    assert issued["request"]["selection"]["job"] == ["a.b"]
    assert issued["order"] == order and order["assignment"] == "2" and order["receipt"] == claim
    assert order == json.loads(next(pins.glob("*.delivery.json")).read_text())["order"]
    run(store, "--store", target, "--gc")
    fresh = json.loads(check("observe"))
    for observed in (reply, fresh):
        assert observed["roots"] == claim["roots"] and observed["closure"] == closure
    assert fresh["reference"] == reply["reference"] and fresh["tag"] != reply["tag"]
    state = root / "pins.sender"
    saved = state.read_bytes()
    first = json.loads(saved)
    entry = root / "pins.entry"
    pinned = entry.read_bytes()
    assert json.loads(pinned) == {"issued": issued, "winner": json.loads((root / "pins.winner").read_bytes()),
                                  "first": first["report"]}
    deliver("current")
    assert first["order"] == order and first["report"]["reference"] == fresh["reference"]
    if previous is not None:
        deliver("stale", root / "http-entry")
        deliver("handoff", root / "http-sender", failure="uncaught exception: changed receiving reference")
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
        # Reopen the protected sender, then replay release as after an uncertain reply.
        for _ in range(2):
            current = json.loads(deliver("handoff"))
            assert current["reference"] == fresh["reference"] and current["closure"] == closure
            assert state.read_bytes() == saved
            assert selected.is_dir() and other.is_symlink()
            assert list(origin.glob("*.released")) == [selected.with_suffix(".released")]
        run(store, "--store", source, "--gc")
        assert run(store, "--store", source, "--check-validity", "--print-invalid", path, dep) == path
        assert not (root / "worker" / path[1:]).exists()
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
        assert resumed["reference"] == fresh["reference"] and resumed["closure"] == closure
        assert resumed["roots"] == claim["roots"] and state.read_bytes() == saved
    check("release")
    deliver("stale")
    assert entry.read_bytes() == pinned
    check("observe", failure="uncaught exception: destination retention is not active")
    run(store, "--store", target, "--gc")
    assert set(run(store, "--store", target, "--check-validity", "--print-invalid", path, dep).split()) == set(closure)
    # Save the entire retired trial and recreate a cold store at the same configured paths.
    entry.rename(root / (label + "-entry"))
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
native = trial("local", local, local.as_uri(), http)
assert http["reference"] != native["reference"]
assert http["roots"] == native["roots"] and http["closure"] == native["closure"]
print("Both delivery routes retained the same root, dependency and complete direct references.")
