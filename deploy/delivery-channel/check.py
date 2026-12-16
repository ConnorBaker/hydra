"""Exercise the two TLS links, native named delivery and independent Nix trust."""
from contextlib import contextmanager
import json
import os
from pathlib import Path
import socket
import subprocess
import sys
import time

channel, worker, lean, receipt, issue, nix, store, openssl = map(Path, sys.argv[1:])
root = Path(os.environ["TMPDIR"]) / "channel"
root.mkdir(mode=0o700)
os.chdir(root)
host = "127.0.0.1"
source = f"local?root={root}/origin"
target = f"local?root={root}/target"
remote = root / "target.sock"
local = root / "send.sock"
os.environ["NIX_REMOTE"] = f"local?root={root}/default"


def run(*args, data=None, reject=None, env=None):
    p = subprocess.run(args, text=True, capture_output=True, timeout=20, input=data, env=env)
    if reject is None:
        assert p.returncode == 0, (args, p.stdout, p.stderr)
    else:
        assert p.returncode != 0 and reject in p.stderr, (args, p.stdout, p.stderr)
    return p.stdout.strip()


def ports():
    with socket.socket() as a, socket.socket() as b, socket.socket() as c, socket.socket() as d:
        for sock in (a, b, c, d):
            sock.bind((host, 0))
        return [sock.getsockname()[1] for sock in (a, b, c, d)]


control, bulk, send_port, receive_port = ports()


@contextmanager
def serving(command, ready, env=None):
    with subprocess.Popen(command, env=env) as process:
        try:
            for _ in range(200):
                assert process.poll() is None, command
                if isinstance(ready, Path):
                    if ready.is_socket():
                        break
                else:
                    with socket.socket() as probe:
                        if probe.connect_ex((host, ready)) == 0:
                            break
                time.sleep(0.025)
            else:
                raise TimeoutError(command)
            yield
            assert process.poll() is None, command
        finally:
            process.terminate()
            process.wait(timeout=10)
            if isinstance(ready, Path):
                ready.unlink(missing_ok=True)


# All three peers have a valid chain. The third peer has neither expected identity.
run(openssl, "req", "-new", "-x509", "-newkey", "rsa:2048", "-nodes", "-days", "1",
    "-subj", "/CN=fixture", "-keyout", "ca.key", "-out", "ca.pem")
for peer in ("worker", "receiver", "other"):
    directory = root / peer
    directory.mkdir()
    (directory / "ca.pem").write_bytes(Path("ca.pem").read_bytes())
    run(openssl, "req", "-new", "-newkey", "rsa:2048", "-nodes", "-subj", f"/CN={peer}",
        "-addext", f"subjectAltName=DNS:{peer}", "-keyout", "leaf.key", "-out", "leaf.csr")
    run(openssl, "x509", "-req", "-in", "leaf.csr", "-CA", "ca.pem", "-CAkey", "ca.key",
        "-copy_extensions", "copy", "-days", "1", "-out", "leaf.pem")
    (directory / "identity.pem").write_bytes(Path("leaf.pem").read_bytes() + Path("leaf.key").read_bytes())


@contextmanager
def links(client="worker", server="receiver", swap=False):
    rpc, data = str(control), str(bulk)
    with serving([channel, "receive", root / server, "worker", host, rpc, data,
                  str(receive_port), remote], control):
        if swap:
            rpc, data = data, rpc
        with serving([channel, "send", root / client, "receiver", host, rpc, data,
                      str(send_port), local], local):
            yield


# Run the native CLI with only the explicit local selectors mapped to private stores.
# Keep daemon socket selectors untouched. Neither side opens the host store.
def tool(program):
    wrapper = root / program.name
    wrapper.write_text(f"""#!{sys.executable}
import os, sys
args = sys.argv[1:]
for i, value in enumerate(args):
    if i and args[i-1] in ('--store', '--from', '--to') and value == 'local':
        args[i] = os.environ['FIXTURE_STORE']
os.execv('{program}', ['{program}', *args])
""")
    wrapper.chmod(0o700)
    return wrapper


local_nix, local_store = tool(nix), tool(store)
tools = {"HYDRA_WORKER_LOCAL_NIX": str(local_nix), "HYDRA_WORKER_LOCAL_NIX_STORE": str(local_store)}

# Remove the independent content-address claim so signature rejection is observable.
staging = f"local?root={root}/staging"
expr = 'let dep = builtins.toFile "dep" "input"; in builtins.toFile "root" "result ${dep}"'
path = run(nix, "--store", staging, "eval", "--eval-store", staging, "--raw", "--expr", expr)
key = root / "cache.key"
key.write_text(run(nix, "key", "generate-secret", "--key-name", "channel-1"))
public = run(nix, "key", "convert-secret-to-public", data=key.read_text())
cache = root / "cache"
run(nix, "copy", "--from", staging, "--to", f"{cache.as_uri()}?secret-key={key}", path)
for info in cache.glob("*.narinfo"):
    info.write_text("".join(line for line in info.read_text().splitlines(True) if not line.startswith("CA:")))
trusted = os.environ["NIX_CONFIG"] + f"\ntrusted-public-keys = {public}"
sender_env = os.environ | tools | {"FIXTURE_STORE": source, "NIX_CONFIG": trusted}
receiver_env = sender_env | {"FIXTURE_STORE": target}
run(nix, "copy", "--from", cache.as_uri(), "--to", source, path, env=sender_env)
origin = root / "worker-pins"
pins = root / "pins"
claim = run(lean, "--run", receipt, local_nix, local_store, "local", origin, "worker", path, "1",
            env=sender_env)
closure = json.loads(claim)["closure"]
assert len(closure) == 2 and closure[path]["references"]
run(lean, "--run", issue, local_nix, local_store, "local", pins, "direct", "local", "issue",
    env=sender_env, data=claim)
order = root / "pins.order"
ack = root / "ack"
config = root / "sender.json"
config.write_text(json.dumps(dict(host=host, port=send_port, deadlineMs=5000, maxBytes=65536,
                                  receiver="receiver", directory=str(origin), directSocket=str(local))))
send = [worker, "--deliver-named", config, order, ack]
query = [store, "--store", f"unix://{local}", "--check-validity", "--print-invalid", *closure]


def listener(limit):
    file = root / "listener.json"
    file.write_text(json.dumps(dict(host=host, port=receive_port, maxBytes=limit, preStaged=True,
                                    receiver="receiver", directory=str(pins))))
    return serving([worker, "--serve-named-receiver", file, order], receive_port, receiver_env)


def daemon(settings):
    return serving([nix, "daemon", "--force-untrusted", "--store", target, "--socket-path", remote],
                   remote, os.environ | {"NIX_CONFIG": settings})


def cold():
    assert set(run(store, "--store", target, "--check-validity", "--print-invalid",
                   *closure).splitlines()) == set(closure)
    assert not list(pins.glob("*.root-*"))


def retained():
    link, = pins.glob("*.root-*")
    assert os.readlink(link) == path
    assert f"{link} -> {path}" in run(store, "--store", target, "--query", "--roots", path).splitlines()
    run(nix, "--store", target, "store", "verify", "--recursive", "--", path, env=receiver_env)


wrong_routes = [dict(client="other"), dict(server="other"), dict(swap=True)]
with listener(order.stat().st_size):
    with daemon(os.environ["NIX_CONFIG"] + "\ntrusted-public-keys ="):
        for options in wrong_routes:
            with links(**options):
                run(*query, reject="")
                run(*send, env=sender_env, reject="")
                cold()
        pending = ack.read_bytes()
        assert json.loads(pending)["report"] is None
        with links():
            assert set(run(*query).splitlines()) == set(closure)
            run(*send, env=sender_env, reject="lacks a signature by a trusted key")
            cold()
            assert ack.read_bytes() == pending
    with daemon(trusted), links():
        run(*send, env=sender_env, reject="delivery reply exceeds limit")
        assert ack.read_bytes() == pending
        record, = pins.glob("*.delivery.json")
        installed = json.loads(record.read_bytes())
        assert installed["order"] == json.loads(order.read_bytes())
        assert installed["report"]["closure"] == closure
        assert installed["report"]["roots"] == json.loads(claim)["roots"]
        assert installed["report"]["reference"] != json.loads(claim)["reference"]
        retained()

# Restart the receiver and both TLS proxies after loss of the confirmation.
# No daemon or source is available. Recovery must only probe the original pin.
(root / "origin").rename(root / "offline")
origin.rename(root / "retired")
run(store, "--store", target, "--gc")
retained()
with listener(65536):
    with links():
        run(*query, reject="")
        reply = json.loads(run(*send, env=sender_env))
        assert reply["reference"] == installed["report"]["reference"]
        assert reply["tag"] != installed["report"]["tag"] and reply["closure"] == closure
        assert json.loads(ack.read_bytes())["report"] == reply
        assert json.loads(record.read_bytes()) == installed
        # A different operation on the same bytes is a different order.
        other = root / "other.order"
        other.write_text(json.dumps(installed["order"] | {"operation": "5"}))
        run(worker, "--deliver-named", config, other, root / "other.ack",
            env=sender_env, reject="named delivery refused")
    # A check of a confirmed ACK uses only gRPC. A failed Nix copy cannot
    # hide an unintended control connection on any of the three routes.
    saved = ack.read_bytes(), record.read_bytes()
    observe = [worker, "--check-named-delivery", config, order, ack]
    for options in wrong_routes:
        with links(**options):
            run(*observe, env=sender_env, reject="")
            assert (ack.read_bytes(), record.read_bytes()) == saved
    with links():
        check = json.loads(run(*observe, env=sender_env))
        assert check["reference"] == reply["reference"] and check["closure"] == closure
        assert check["tag"] != reply["tag"] and (ack.read_bytes(), record.read_bytes()) == saved
