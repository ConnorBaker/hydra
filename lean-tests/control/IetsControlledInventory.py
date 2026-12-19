"""Compare unqualified and controlled collector launches using a local Nix daemon."""

import argparse
import hashlib
from http.server import BaseHTTPRequestHandler, HTTPServer
import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading


def compare(iets, sqlite, nix_store, work, manifest_only=None):
    # A fresh fixed hash keeps the daemon's existing paths from satisfying the fetch.
    payload = os.urandom(32)
    requests = []

    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            requests.append(self.path)
            self.send_response(200)
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)

    def store(*args):
        return subprocess.check_output([nix_store, "--store", "daemon", *args], text=True).strip()

    evaluator_hash = store("--query", "--hash", iets.parent.parent)

    def manifests(lean, fixture):
        # Freeze the same literal input for stock and controlled traversal.
        # The missing case reuses the first manifest as a crossed-source control.
        stock = nix_store.with_name("nix-instantiate")
        for case, member in [("present", "leaf"), ("missing", "absent"), ("invalid", "leaf.*")]:
            scratch = work / case
            scratch.mkdir()
            expression = scratch / "aggregate.nix"
            expression.write_text("""
              let job = name: derivation { inherit name; outputs = [ "out" ];
                                   system = "x86_64-linux"; builder = "/bin/sh"; };
                  agg = name: job "literal" // { _hydraAggregate = true; constituents = [ name ]; };
              in { top = agg "mid"; mid = agg "%s"; leaf = job "distinct"; }
            """ % member)
            stored = store("--add", expression)
            subprocess.run([lean, "-j1", "-DwarningAsError=true", "--run", fixture,
                            "manifest", sqlite, scratch, nix_store, iets, stored,
                            store("--query", "--hash", stored), evaluator_hash, stock, case],
                           check=True, timeout=90)
            print(f"Controlled Iets manifest passed for {case} at {stored}", flush=True)

    if manifest_only:
        manifests(*manifest_only)
        return

    with HTTPServer(("127.0.0.1", 0), Handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        url = f"http://127.0.0.1:{server.server_port}/input"
        source = work / "jobs.nix"
        source.write_text("""
          let d = derivation { name = "verified-collector"; system = "x86_64-linux"; builder = "/bin/sh"; };
          in { available.job = d;
               experiment = builtins.seq (builtins.fetchurl { url = "%s"; sha256 = "%s"; }) d; }
        """ % (url, hashlib.sha256(payload).hexdigest()))
        root = store("--add", source)
        source_hash = store("--query", "--hash", root)
        command = [iets, "eval-jobs", "--emit-branch-inventory", "--chunks", "1", "--chunk", "0",
                   "--chunk-depth", "2", "--force-recurse", "--eval-store", "daemon", "--workers", "1",
                   "--pure-eval", "--option", "allow-import-from-derivation", "false", "--max-jobs", "0", root]
        env = dict(HOME=str(work), NIX_CONF_DIR=str(work), NIX_USER_CONF_FILES="", TMPDIR=str(work),
                   XDG_CACHE_HOME=str(work), IETS_NIX_FALLBACK="never", IETS_CACHE="false", IETS_PROGRESS="false")

        def unqualified(settings):
            run = subprocess.run(command, env=settings, timeout=30, text=True, check=True, capture_output=True)
            lines = run.stdout.splitlines()
            return next(row for row in map(json.loads, lines) if row["attrPath"] == ["experiment"])

        assert "IETS_OFFLINE" in unqualified(dict(env, IETS_OFFLINE="1"))["error"]
        for mode, offline in [("mixed", False), ("mixed", True), ("deny-fetch", False),
                              ("mixed-wrong-nar", False)]:
            scratch = work / f"{mode}-{offline}"
            scratch.mkdir()
            inherited = dict(os.environ, NIX_CONFIG="restrict-eval = false")
            inherited.pop("IETS_OFFLINE", None)
            if offline:
                inherited["IETS_OFFLINE"] = "1"
            expected = source_hash if mode == "mixed-wrong-nar" else evaluator_hash
            subprocess.run(["lean", "-DwarningAsError=true", "--run", "lean-tests/control/IetsContext.lean",
                            sqlite, scratch, nix_store, iets, root, source_hash, expected, mode],
                           check=True, env=inherited, timeout=60)
        manifests("lean", "lean-tests/control/IetsContext.lean")
        assert requests == [], "controlled evaluation reached the loopback source"
        assert "drvPath" in unqualified(env)
        assert requests == ["/input"]
        server.shutdown()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iets", type=Path)
    parser.add_argument("sqlite", type=Path)
    parser.add_argument("nix_store", type=Path)
    parser.add_argument("--manifest-only", nargs=2, type=Path, metavar=("LEAN", "FIXTURE"),
                        help="check only the direct manifest using the packaged interpreter and fixture")
    tools = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=os.environ["TMPDIR"]) as directory:
        compare(tools.iets.resolve(), tools.sqlite.resolve(), tools.nix_store.absolute(),
                Path(directory).resolve(), tools.manifest_only)
