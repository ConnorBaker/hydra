"""Count archive response bodies separately from Nix cache metadata."""
from collections import Counter
from functools import partial
from http.server import HTTPServer, SimpleHTTPRequestHandler
import json
import os
from pathlib import Path
import subprocess
import sys
import threading

lean, fixture, nix, store, root = map(Path, sys.argv[1:])
root.mkdir()
cache = root / "cache"
source = f"local?root={root}/worker"
target = f"local?root={root}/receiver"
os.environ["XDG_CACHE_HOME"] = str(root / "xdg")
os.environ["NIX_REMOTE"] = f"local?root={root}/default"
os.environ["NIX_CONFIG"] = os.environ.get("NIX_CONFIG", "") + "\ndownload-attempts = 1\nsubstituters ="
os.environ["NO_PROXY"] = os.environ["no_proxy"] = "127.0.0.1"


def invoke(*args, data=None, failure=None):
    run = subprocess.run(args, input=data, capture_output=True, text=True, timeout=60)
    if failure is None:
        assert run.returncode == 0, run.stderr
        return run.stdout.strip()
    assert run.returncode and failure in run.stderr, (run.returncode, run.stderr)


def client(location, registry, action, path, token, **kwargs):
    return invoke(lean, "-DwarningAsError=true", "--run", fixture, nix, store, location,
                  root / registry, action, path, token, **kwargs)


def publish(label, number):
    expr = ('let shared = builtins.toFile "shared" "one input"; '
            f'in builtins.toFile "{label}" "output-{label} ${{shared}}"')
    path = invoke(nix, "--store", source, "eval", "--eval-store", source, "--raw", "--expr", expr)
    receipt = json.loads(client(source, "worker-pins", "worker", path, str(number)))
    assert receipt["roots"][0]["path"] == path
    return path, receipt


one, first = publish("first", 1)
two, second = publish("second", 2)
shared, = first["closure"].keys() & second["closure"].keys()
assert set(first["closure"]) == {one, shared} and set(second["closure"]) == {two, shared}
invoke(nix, "copy", "--from", source, "--to", cache.as_uri(), one, two)


def archive(path):
    info = cache / (Path(path).name[:32] + ".narinfo")
    url, = [line.removeprefix("URL: ") for line in info.read_text().splitlines() if line.startswith("URL: ")]
    assert url.startswith("nar/")
    return "/" + url


sizes = {archive(path): (cache / archive(path)[1:]).stat().st_size for path in (one, two, shared)}
bodies = Counter()


class Handler(SimpleHTTPRequestHandler):
    interrupted = None

    def log_message(self, *args):
        pass

    def copyfile(self, file, output):
        if self.path == self.interrupted:
            # Keep the advertised Content-Length and close mid-archive.
            bodies[self.path] += output.write(file.read(sizes[self.path] // 2))
            self.close_connection = True
            return
        super().copyfile(file, output)
        if self.path.startswith("/nar/"):
            bodies[self.path] += file.tell()


def receive(label, claim, expected, *, dest=target, failure=None):
    bodies.clear()
    result = client(dest, label, "receiver", endpoint, claim["reference"],
                    data=json.dumps(claim), failure=failure)
    expected_sizes = {archive(p): sizes[archive(p)] for p in expected}
    if Handler.interrupted:
        sent = bodies[Handler.interrupted]
        assert 0 < sent < expected_sizes[Handler.interrupted], bodies
        expected_sizes[Handler.interrupted] = sent
    assert bodies == expected_sizes, (label, bodies)
    attempt = f"{label} interrupted" if Handler.interrupted else label
    print(f"{attempt} sent {sum(bodies.values())} archive bytes for {len(expected)} paths", flush=True)
    if failure:
        assert not list((root / label).glob("*.json")), label
        assert not list((root / label).glob("*.root-*")), label
        return None
    reply = json.loads(result)
    assert reply["closure"] == claim["closure"] and reply["roots"] == claim["roots"]
    return reply


def joint(left=first, right=second, **kwargs):
    # Both worker replies supply expectations. Only the receiver can check them together.
    return client(target, "joint", "joint", left["reference"], right["reference"],
                  data=json.dumps([left, right]), **kwargs)


with HTTPServer(("127.0.0.1", 0), partial(Handler, directory=cache)) as server:
    endpoint = f"http://127.0.0.1:{server.server_port}"
    threading.Thread(target=server.serve_forever, daemon=True).start()
    try:
        wrong = json.loads(json.dumps(first))
        wrong["closure"][shared]["narSize"] += 1
        receive("mismatch", wrong, [], failure="advertised Nix closure differs")
        pinned = receive("cold", first, [one, shared])
        joint(failure="nix path-info --recursive")
        # The first pin keeps the prerequisite local. Only the second
        # output needs an archive, so the cut is independent of copy order.
        Handler.interrupted = archive(two)
        receive("shared", second, [two], failure="nix copy")
        Handler.interrupted = None
        invoke(nix, "--store", target, "path-info", two, failure="is not valid")
        invoke(store, "--store", target, "--gc")
        invoke(store, "--store", target, "--verify-path", one, shared)
        invoke(store, "--store", source, "--gc")
        invoke(store, "--store", source, "--verify-path", two, shared)
        retried = receive("shared", second, [two])
        joint(wrong, failure="joint receipt differs from expected metadata")
        changed = json.loads(json.dumps(second))
        changed["closure"][shared]["narSize"] += 1
        joint(right=changed, failure="joint receipt differs from expected metadata")
        # The source still advertises the entire closure but no longer
        # serves its shared prerequisite. A fresh registry with local
        # bytes can retain it. A new store cannot.
        (cache / archive(shared)[1:]).unlink()
        warm = receive("warm", first, [])
        assert warm["reference"] != pinned["reference"]
        receive("missing", first, [], dest=f"local?root={root}/empty", failure="nix copy")
        # Valid registration is insufficient. Corrupt local contents and
        # require the receiving check to fail before recording a binding.
        installed = root / "receiver" / shared.removeprefix("/")
        before = installed.read_bytes()
        installed.chmod(0o600)
        installed.write_bytes(b"X" * len(before))
        receive("damaged", first, [], failure="store verify")
        joint(failure="store verify")
        installed.write_bytes(before)
        installed.chmod(0o444)
    finally:
        server.shutdown()

# The reference and closure survive a lost reply and complete source outage.
# A fresh metadata cache prevents a stale answer from masking a new lookup.
os.environ["XDG_CACHE_HOME"] = str(root / "offline")
invoke(store, "--store", target, "--gc")
joint()
confirmed = receive("shared", second, [])
assert confirmed["reference"] == retried["reference"] and confirmed["tag"] != retried["tag"]
replayed = receive("cold", first, [])
assert pinned["reference"] == replayed["reference"] and pinned["tag"] != replayed["tag"]
receive("offline", first, [], dest=f"local?root={root}/empty", failure="path-info")
