"""Exercise managed admission against two read-only routes to one binary cache."""

from contextlib import contextmanager
from http.server import HTTPServer, SimpleHTTPRequestHandler
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from threading import Thread


@contextmanager
def route(cache, phase, available, reads):
    class Reader(SimpleHTTPRequestHandler):
        def __init__(self, *args):
            super().__init__(*args, directory=cache)

        def send_head(self):
            current = phase.read_text()
            reads.append((current, self.path))
            if current != available and self.path != "/nix-cache-info":
                self.send_error(404)
                return None
            return super().send_head()

    with HTTPServer(("127.0.0.1", 0), Reader) as server:
        thread = Thread(target=server.serve_forever, daemon=True)
        thread.start()
        try:
            yield f"http://127.0.0.1:{server.server_port}"
        finally:
            server.shutdown()
            thread.join()


def exercise(root, lean, fixture, psql, profile, nix, nix_store):
    cache, phase = root / "cache", root / "phase"
    cache.mkdir()
    phase.write_text("initial")
    env = dict(os.environ, HOME=str(root), XDG_CACHE_HOME=str(root / "reader"),
               NO_PROXY="127.0.0.1", no_proxy="127.0.0.1",
               NIX_CONFIG="""build-users-group =
substituters =
plugin-files =
extra-experimental-features = nix-command
narinfo-cache-negative-ttl = 0
""")
    writer = dict(env, XDG_CACHE_HOME=str(root / "writer"))
    store = f"local?root={root}/origin"
    origin = [nix, "--store", store]
    expr = f'''(builtins.derivation {{
        name = "hydra-metadata-{root.name}";
        system = "fixture-system";
        builder = "/nonexistent";
    }}).drvPath'''
    drv = Path(subprocess.check_output([*origin, "eval", "--eval-store", store,
                                        "--raw", "--expr", expr],
                                       env=writer, text=True))
    data = json.loads(subprocess.check_output([*origin, "derivation", "show", "--", drv], env=writer))
    output = drv.parent / data["derivations"][drv.name]["outputs"]["out"]["path"]
    subprocess.run([*origin, "copy", "--to", cache.as_uri(), "--", drv], env=writer, check=True)
    if drv.exists():
        raise RuntimeError(f"derivation leaked into local store: {drv}")

    first, second = [], []
    with route(cache, phase, "initial", first) as a, route(cache, phase, "restored", second) as b:
        subprocess.run([lean, "-DwarningAsError=true", "--run", fixture, "metadata",
                        psql, profile, nix, nix_store, drv, output, a, b, phase], env=env, check=True)
    if (drv.exists() or {p for p, _ in first} != {"initial"} or
            {p for p, _ in second} != {"withheld", "restored"} or
            not any(path.startswith("/nar/") for _, path in first) or
            not any(p == "withheld" and path.endswith(".narinfo") for p, path in second) or
            not any(p == "restored" and path.startswith("/nar/") for p, path in second)):
        raise RuntimeError(f"unexpected metadata reads: {first=} {second=}")


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        exercise(Path(directory), *sys.argv[1:])
