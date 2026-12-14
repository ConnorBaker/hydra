"""Guest actions for the stock Nix delivery comparison. Only the driver carries receipts."""
from functools import partial
from hashlib import sha256
from http.client import HTTPConnection
from http.server import BaseHTTPRequestHandler, HTTPServer, SimpleHTTPRequestHandler
import json
import os
from pathlib import Path
from select import select
import socket
import subprocess
import sys
import threading
from urllib.parse import urlsplit

# Serve the original signed cache on the same worker endpoint throughout.
# Preserve the advertised length when interrupting a response at its source.
if sys.argv[1] == "cache":
    root = Path(sys.argv[2])
    interrupt = root / "interrupt"

    class Cache(SimpleHTTPRequestHandler):
        def copyfile(self, source, destination):
            if self.path.startswith("/nar/") and interrupt.exists():
                body = source.read(os.fstat(source.fileno()).st_size // 2)
                count = destination.write(body)
                with (root / "sent").open("a") as log:
                    print(self.path, count, file=log)
                self.close_connection = True
            else:
                super().copyfile(source, destination)

    with HTTPServer(("0.0.0.0", int(sys.argv[3])), partial(Cache, directory=root / "cache")) as server:
        server.serve_forever()
    sys.exit(0)


directory, nix, store, lean, fixture, output, action, *args = sys.argv[1:]
state = Path(directory)
worker_pins = state / "worker-pins"
phase = args[0] if args else ""
header = b"\x0d" + bytes(7) + b"nix-archive-1"
marker = b"stock HTTP"
os.environ.update(XDG_CACHE_HOME=str(state / f"xdg-{action}-{phase}"),
                  NO_PROXY="worker,127.0.0.1", no_proxy="worker,127.0.0.1")


def invoke(*command, data=None, failure=None):
    result = subprocess.run(command, input=data, capture_output=True, timeout=70)
    if failure:
        assert result.returncode != 0 and failure in result.stderr, result.stderr
        print(f"rejected: {failure.decode()}", flush=True)
    else:
        assert result.returncode == 0, result.stderr
    return result.stdout


def held():
    link, = worker_pins.glob("*.root-*")
    roots = invoke(store, "--store", "local", "--query", "--roots", output)
    assert f"{link} -> {output}" in roots.decode().splitlines()
    invoke(store, "--store", "local", "--verify-path", output)


def publish():
    # Use the same worker key as the file cache. The driver transfers only
    # the claim and measurements. Neither archive nor NAR crosses its console.
    invoke(nix, "--store", "local", "store", "sign", "--key-file", state / "cache.key", output)
    claim = json.loads(invoke(lean, "--run", fixture, nix, store, "local", worker_pins, "worker", output, "1"))
    assert list(claim["closure"]) == [output] and claim["roots"][0]["path"] == output
    held()
    raw = invoke(nix, "--store", "local", "store", "dump-path", output)
    assert len(raw) == claim["closure"][output]["narSize"]
    info = state / "cache" / (Path(output).name[:32] + ".narinfo")
    metadata = dict(line.split(": ", 1) for line in info.read_text().splitlines())
    assert metadata["StorePath"] == output and metadata["URL"].startswith("nar/")
    archive = (state / "cache" / metadata["URL"]).read_bytes()
    assert len(archive) == int(metadata["FileSize"])
    prefix = raw[:raw.index(marker) + len(marker)]
    print(json.dumps({"claim": claim, "nar": sha256(raw).hexdigest(),
                      "prefix": sha256(prefix).hexdigest(),
                      "partial": sha256(archive[:len(archive) // 2]).hexdigest(),
                      "archive": "/" + metadata["URL"], "size": len(archive),
                      "digest": sha256(archive).hexdigest()}))


def relay(client, daemon, cut=False):
    # The one-shot Unix-to-TCP test link carries the normal daemon protocol.
    # Observe only the client-to-daemon stream. Bound both time and volume.
    sent = bytearray()
    total = 0
    while True:
        ready, _, _ = select([client, daemon], [], [], 30)
        assert ready, "idle transfer"
        for peer in ready:
            data = peer.recv(65536)
            if not data:
                return sent
            total += len(data)
            assert total < 1024 * 1024
            if peer is daemon:
                client.sendall(data)
                continue
            before = len(sent)
            sent.extend(data)
            if cut and marker in sent:
                end = sent.index(marker) + len(marker)
                daemon.sendall(data[:end - before])
                if action == "push":
                    return sent[:end]  # Close the worker link before the suffix leaves the host.
                # Finish reading the tiny NAR to measure the cross-host
                # payload separately from the prefix forwarded to stdio.
                size = claim["closure"][output]["narSize"]
                start = sent.index(header)
                while len(sent) < start + size:
                    more = client.recv(65536)
                    assert more and len(sent) + len(more) < 1024 * 1024
                    sent.extend(more)
                assert sha256(sent[start:start + size]).hexdigest() == evidence["nar"]
                return sent[:end]
            daemon.sendall(data)


def nar_body(sent, expected):
    start = sent.index(header)
    assert sent.count(header) == 1
    body = sent[start:start + expected]
    print(f"{action} {phase}: {len(body)} of {expected} NAR bytes forwarded", flush=True)
    return body


def push(port):
    path = state / f"{phase}.sock"
    with socket.socket() as listener, socket.socket(socket.AF_UNIX) as local:
        local.settimeout(30)
        local.bind(str(path))
        local.listen(1)
        listener.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        listener.settimeout(60)
        listener.bind(("0.0.0.0", port))
        listener.listen(1)
        (state / f"{phase}.ready").touch()
        link, (address, _) = listener.accept()
        listener.close()
        assert address == socket.gethostbyname("controller")
        command = [nix, "copy", "--from", "local", "--to", f"unix://{path}?root={state}/absent", output]
        with link, subprocess.Popen(command, stderr=subprocess.PIPE) as process:
            client, _ = local.accept()
            with client:
                sent = relay(client, link, phase == "source")
            _, error = process.communicate(timeout=30)
        if phase == "untrusted":
            assert process.returncode and b"lacks a signature by a trusted key" in error, error
        else:
            if phase in ("source", "cut"):
                assert process.returncode and b"disconnected" in error, error
            else:
                assert process.returncode == 0, error
            raw = invoke(nix, "--store", "local", "store", "dump-path", output)
            expected = raw[:raw.index(marker) + len(marker)] if phase == "source" else raw
            assert nar_body(sent, len(raw)) == expected
    held()
    (state / f"{phase}.done").touch()


def direct(port):
    # The controller initiates the connection. A private, untrusted stdio
    # daemon receives one copy. Never attach the guest's system daemon.
    command = [nix, "daemon", "--stdio", "--force-untrusted", "--store", dest]
    upstream, child = socket.socketpair()
    with subprocess.Popen(command, stdin=child, stdout=child) as daemon, upstream, child:
        child.close()
        with socket.create_connection(("worker", port), timeout=15) as link:
            sent = relay(link, upstream, phase == "cut")
        upstream.close()
        daemon.wait(timeout=30)
    if phase == "untrusted":
        return
    size = claim["closure"][output]["narSize"]
    body = nar_body(sent, size)
    if phase in ("source", "cut"):
        assert 0 < len(body) < size and body.endswith(marker)
        assert sha256(body).hexdigest() == evidence["prefix"]
    else:
        assert len(body) == size and sha256(body).hexdigest() == evidence["nar"]
        # The direct push already warmed this local store. The receiver
        # must still compare every byte and reference against the claim.
        receive(dest)


def http():
    origin = urlsplit(evidence["cache"])
    bodies = []

    class Observer(BaseHTTPRequestHandler):
        def forward(self):
            upstream = HTTPConnection(origin.hostname, origin.port, timeout=15)
            try:
                upstream.request(self.command, self.path)
                reply = upstream.getresponse()
                self.send_response(reply.status)
                self.send_header("Content-Length", reply.getheader("Content-Length"))
                self.end_headers()
                if self.command == "HEAD":
                    return
                body = reply.read(1024 * 1024)
                if self.path.startswith("/nar/"):
                    assert self.path == evidence["archive"]
                    assert reply.status == 200 and int(reply.getheader("Content-Length")) == evidence["size"]
                    if phase == "source":
                        assert len(body) == evidence["size"] // 2 and sha256(body).hexdigest() == evidence["partial"]
                    else:
                        assert len(body) == evidence["size"] and sha256(body).hexdigest() == evidence["digest"]
                    if phase == "cut":
                        body = body[:len(body) // 2]
                    bodies.append(self.wfile.write(body))
                else:
                    self.wfile.write(body)
            finally:
                upstream.close()

        do_GET = do_HEAD = forward

    with HTTPServer(("127.0.0.1", 0), Observer) as observer:
        threading.Thread(target=observer.serve_forever, daemon=True).start()
        try:
            failure = {"untrusted": b"is untrusted", "retry": None}.get(phase, b"Transferred a partial file")
            receive(f"http://127.0.0.1:{observer.server_port}", failure)
        finally:
            observer.shutdown()
    size = evidence["size"]
    assert bodies == {"untrusted": [], "source": [size // 2], "cut": [size // 2], "retry": [size]}[phase], bodies
    print(f"HTTP {phase}: {sum(bodies)} of {size} archive bytes forwarded")


def receipt(mode, source, failure=None):
    raw = invoke(lean, "--run", fixture, nix, store, dest, pins, mode, source,
                 claim["reference"], data=json.dumps(claim).encode(), failure=failure)
    if not failure and mode != "release":
        reply = json.loads(raw)
        assert reply["closure"] == claim["closure"] and reply["roots"] == claim["roots"]
        return reply


def receive(origin, failure=None):
    reply = receipt("receiver", origin, failure)
    if not failure:
        invoke(nix, "--store", dest, "store", "verify", "--recursive", "--sigs-needed", "1", output)
        actual = invoke(nix, "--store", dest, "store", "dump-path", output)
        assert sha256(actual).hexdigest() == evidence["nar"]
        (state / f"{action}.json").write_text(json.dumps(reply))


def absent():
    invalid = invoke(store, "--store", dest, "--check-validity", "--print-invalid", output)
    assert invalid.decode().splitlines() == [output]
    if action == "offline":
        retired, = pins.glob("*.root-*")
        assert retired.is_dir() and not retired.is_symlink()
    else:
        assert not list(pins.glob("*.root-*"))


if action == "publish":
    publish()
elif action == "held":
    held()
elif action == "push":
    push(int(args[1]))
else:
    evidence = json.loads((state / "delivery.json").read_text())
    claim = evidence["claim"]
    trusted = "" if phase == "untrusted" else evidence["key"]
    os.environ["NIX_CONFIG"] = f"""experimental-features = nix-command daemon-trust-override
plugin-files =
substituters =
substitute = false
require-sigs = true
trusted-public-keys = {trusted}
max-jobs = 0
download-attempts = 1"""
    for route in (["direct", "http"] if action == "offline" else [action]):
        dest = f"local?root={state}/{route}-store"
        pins = state / f"{route}-pins"
        if action == "offline":
            reply = json.loads((state / f"{route}.json").read_text())
            if route == "direct":
                foreign = json.loads((state / "http.json").read_text())
                receipt("observe", foreign["reference"], b"destination retention reference mismatch")
            invoke(store, "--store", dest, "--gc")
            current = receipt("observe", reply["reference"])
            assert current["reference"] == reply["reference"] and current["tag"] != reply["tag"]
            receipt("release", reply["reference"])
            invoke(store, "--store", dest, "--gc")
            absent()
            print(f"{route} survived offline GC and was collected after release")
        else:
            absent()
            if action == "direct":
                direct(int(args[1]))
            else:
                http()
            if phase != "retry":
                absent()
                assert not list(pins.glob("*.json"))
