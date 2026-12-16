"""Exercise one interrupted output transfer over signed HTTP and two private Nix daemons."""
from collections import Counter
from contextlib import contextmanager
from functools import partial
from http.server import HTTPServer, SimpleHTTPRequestHandler
import json
import os
from pathlib import Path
from select import select
import socket
from socketserver import BaseRequestHandler, ThreadingUnixStreamServer
import subprocess
import sys
import threading
import time

lean, fixture, nix, store, root = map(Path, sys.argv[1:])
root.mkdir(mode=0o700)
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


def client(location, registry, action, path, token, *extra, **kwargs):
    return invoke(lean, "-DwarningAsError=true", "--run", fixture, nix, store, location,
                  root / registry, action, path, token, *extra, **kwargs)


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

# The two scheduled orders use separate named labels on a single pre-staged
# store. Release both members after the handoff, then retry in a new process.
site = f"local?root={root}/family-store"
pins = root / "family-pins"
invoke(nix, "copy", "--from", source, "--to", site, one, two)


def scheduled(phase, location=site, **kwargs):
    return client(location, "family-pins", "family-" + phase, first["reference"],
                  second["reference"], data=json.dumps([first, second]), **kwargs)


scheduled("issue")


def approved(name):
    return {"issued": json.loads((root / f"{name}.order.issuance").read_text()),
            "ack": str(root / f"{name}.ack")}


policy = dict(key="scheduled-pair", receiver="scheduled", directory=str(pins),
              first=approved("out"), remaining=[approved("dev")])
(root / "family-policy.json").write_text(json.dumps(policy))
scheduled("bad-key", failure="unexpected receiving family key")
assert not (pins / "unexpected.json").exists()
# The order and the winning assignment still match if only the worker's
# observation tag changes. The original issued event must match as well.
event = root / "dev.ack.publication"
original_event = event.read_bytes()
different = json.loads(original_event)
different["winner"]["retained"]["tag"] = "different-worker-read"
event.write_text(json.dumps(different))
scheduled("retain", failure="unexpected scheduled receiving reference")
event.write_bytes(original_event)
scheduled("wrong", failure="unexpected scheduled receiving reference")
confirmation = next(pins.glob("*.delivery.json"))
original = confirmation.read_bytes()
prepared = json.loads(original)
prepared["report"] = None
confirmation.write_text(json.dumps(prepared, separators=(",", ":"), sort_keys=True))
scheduled("retain", failure="missing matching receiver confirmation")
assert not (pins / "scheduled-pair.json").exists()
confirmation.write_bytes(original)
installed = json.loads(scheduled("retain"))
assert installed["source"] == "members"
receipt = installed["receipt"]
assert receipt["roots"] == first["roots"] + second["roots"]
assert receipt["closure"] == first["closure"] | second["closure"]
invoke(store, "--store", site, "--gc")
invoke(store, "--store", site, "--verify-path", one, two, shared)
scheduled("crossed", source, failure="retention binding conflicts with the configured registry")
# A copied ACK pair can be made internally consistent with a different
# occurrence. The existing family must still require the original entries.
originals = {p: p.read_bytes() for p in root.glob("*.ack.publication")}
assert len(originals) == 2
for path, original in originals.items():
    copied = json.loads(original)
    copied["request"]["selection"]["trigger"] = "copied"
    path.write_text(json.dumps(copied))
scheduled("forged")
for path, original in originals.items():
    path.write_bytes(original)
reopened = json.loads(scheduled("replay"))
assert reopened["source"] == "existing" and reopened["receipt"]["tag"] != receipt["tag"]
assert reopened["receipt"] == receipt | {"tag": reopened["receipt"]["tag"]}
invoke(store, "--store", site, "--gc")
assert set(invoke(store, "--store", site, "--check-validity", "--print-invalid",
                  one, two, shared).splitlines()) == {one, two, shared}

key = root / "test-key"
key.write_text(invoke(nix, "key", "generate-secret", "--key-name", "fixture-1"))
public = invoke(nix, "key", "convert-secret-to-public", data=key.read_text())
invoke(nix, "copy", "--from", source, "--to", f"{cache.as_uri()}?secret-key={key}", one, two)
# A content address alone can satisfy Nix trust even with --sigs-needed.
# Omit that optional field to force verification of the signed fingerprint.
for info in cache.glob("*.narinfo"):
    info.write_text("".join(line for line in info.read_text().splitlines(True) if not line.startswith("CA:")))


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
        os.environ["NIX_CONFIG"] += "\ntrusted-public-keys ="
        receive("untrusted", first, [], failure="is untrusted")
        os.environ["NIX_CONFIG"] += f"\ntrusted-public-keys = {public}"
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
        # Both paths are warm. Keep the root signed and remove only the
        # dependency signature in a fresh client cache.
        invoke(store, "--store", target, "--verify-path", one, shared)
        info = cache / (Path(shared).name[:32] + ".narinfo")
        signed = info.read_bytes()
        signatures = [line for line in signed.splitlines(True) if line.startswith(b"Sig: ")]
        assert len(signatures) == 1
        info.write_bytes(signed.replace(signatures[0], b""))
        try:
            os.environ["XDG_CACHE_HOME"] = str(root / "xdg-unsigned")
            receive("unsigned", first, [], failure=f"{shared}' is untrusted")
        finally:
            info.write_bytes(signed)
            os.environ["XDG_CACHE_HOME"] = str(root / "xdg-restored")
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


def absent(location, path):
    invoke(nix, "--store", location, "path-info", path, failure="is not valid")


def handoff(dest, registry, claim, reply, foreign):
    def check(mode, reference, *extra, **kwargs):
        return client(dest, registry, mode, reference, claim["reference"], *extra,
                      data=json.dumps(claim), **kwargs)

    # Only a fresh, exact observation in this registry can authorize source release.
    check("handoff", foreign, source, root / "worker-pins", failure="destination retention reference mismatch")
    invoke(store, "--store", source, "--gc")
    invoke(store, "--store", source, "--verify-path", two, shared)
    ref = reply["reference"]
    binding, = (root / registry).glob("*.json")
    original = binding.read_bytes()
    before = json.loads(check("handoff", ref, source, root / "worker-pins"))
    invoke(store, "--store", source, "--gc")
    absent(source, two)
    invoke(store, "--store", dest, "--gc")
    fresh = json.loads(check("observe", ref))
    assert fresh["reference"] == ref and fresh["tag"] != before["tag"]
    assert fresh["closure"] == claim["closure"] and fresh["roots"] == claim["roots"]
    check("release", ref)
    assert binding.read_bytes() == original and not binding.with_suffix(".root-0").is_symlink()
    check("observe", ref, failure="destination retention is not active")
    invoke(store, "--store", dest, "--gc")
    absent(dest, two)


handoff(target, "shared", second, confirmed, pinned["reference"])


@contextmanager
def daemon(name):
    path = root / f"{name}.sock"
    command = [nix, "daemon", "--store", f"local?root={root / name}", "--socket-path", path]
    with (root / f"{name}.log").open("wb") as log, subprocess.Popen(command, stderr=log) as process:
        try:
            for _ in range(100):
                if path.is_socket():
                    break
                assert process.poll() is None, name
                time.sleep(0.05)
            else:
                raise TimeoutError(name)
            yield path
        finally:
            process.terminate()
            process.wait(timeout=10)


# A Unix store client reads the source's colocated files. Interrupt the
# serialized NAR on its way into the receiving daemon, after the handshake.
class Relay(BaseRequestHandler):
    def handle(self):
        upload = bytearray()
        cut = interrupt
        with socket.socket(socket.AF_UNIX) as upstream:
            upstream.connect(str(receiver))
            while True:
                ready, _, _ = select([self.request, upstream], [], [], 20)
                if not ready:
                    raise TimeoutError("idle daemon connection")
                for sender in ready:
                    data = sender.recv(65536)
                    if not data:
                        return
                    if sender is upstream:
                        self.request.sendall(data)
                        continue
                    start = len(upload)
                    upload.extend(data)
                    if len(upload) > 1024 * 1024:
                        raise ValueError("daemon request budget exceeded")
                    if cut and (offset := upload.find(prefix)) >= 0:
                        upstream.sendall(data[:offset + len(prefix) - start])
                        forwarded.append(prefix)
                        return
                    upstream.sendall(data)
                    forwarded.extend([raw] * upload.count(raw, max(0, start - len(raw) + 1)))


# Recreate the same output after collection under a different worker key.
new_path, direct = publish("second", 3)
assert new_path == two and direct["closure"] == second["closure"]
assert direct["roots"] == second["roots"] and direct["reference"] != second["reference"]
raw = subprocess.check_output([nix, "--store", source, "store", "dump-path", two], timeout=10)
assert len(raw) == direct["closure"][two]["narSize"] < 65536
marker = b"output-second "
prefix = raw[:raw.index(marker) + len(marker)]
assert marker in prefix and len(prefix) < len(raw)
destination = f"local?root={root}/direct"
relay = root / "relay.sock"
forwarded = []
with daemon("worker") as worker, daemon("direct") as receiver, ThreadingUnixStreamServer(str(relay), Relay) as server:
    origin = f"unix://{worker}?root={root}/worker"
    recipient = f"unix://{relay}?root={root}/direct"
    interrupt = False
    threading.Thread(target=server.serve_forever, daemon=True).start()
    try:
        for cut in [True, False]:
            # Match the signed-cache case with the prerequisite already present.
            invoke(nix, "copy", "--from", origin, "--to", recipient, shared)
            absent(recipient, two)
            forwarded.clear()
            interrupt = cut
            client(recipient, "direct-pins", "stage", origin, direct["reference"], data=json.dumps(direct),
                   failure="nix copy" if interrupt else None)
            if interrupt:
                assert forwarded == [prefix], forwarded
                absent(destination, two)
                assert not (root / "direct-pins").exists()
                invoke(store, "--store", destination, "--gc")
                invoke(store, "--store", source, "--gc")
                invoke(store, "--store", source, "--verify-path", two, shared)
            else:
                assert forwarded == [raw], forwarded
                invoke(nix, "--store", recipient, "store", "verify", "--recursive", "--", two)
            print(f"receiver relay forwarded {len(forwarded[0])} NAR bytes for {two}", flush=True)
        # Retention is a local operation on that daemon's backing store.
        received = json.loads(client(destination, "direct-pins", "receiver", origin, direct["reference"],
                                     data=json.dumps(direct)))
    finally:
        server.shutdown()

handoff(destination, "direct-pins", direct, received, confirmed["reference"])
