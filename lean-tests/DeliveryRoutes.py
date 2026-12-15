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

    def deliver(mode, *args, **kwargs):
        return run(lean, "-DwarningAsError=true", "--run", receiver, nix, store, target,
                   pins, route, source, mode, *args, data=json.dumps(claim), **kwargs)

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
    if previous is not None:
        deliver("observe", previous["reference"], failure="uncaught exception: changed receiving reference")
    link, = pins.glob("*.root-0")
    link.rename(root / "detached")
    try:
        run(store, "--store", target, "--check-validity", path, dep)
        deliver("observe", fresh["reference"], failure="uncaught exception: destination retention is not active")
    finally:
        (root / "detached").rename(link)
    assert json.loads(check("observe"))["reference"] == fresh["reference"]
    check("release")
    check("observe", failure="uncaught exception: destination retention is not active")
    run(store, "--store", target, "--gc")
    assert set(run(store, "--store", target, "--check-validity", "--print-invalid", path, dep).split()) == set(closure)
    # Save the entire retired trial and recreate a cold store at the same configured paths.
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
