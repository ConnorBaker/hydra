"""A v2 path-info fixture. Only the configured metadata reads may succeed."""
import json
from pathlib import Path
import sys

root = Path(__file__).parent
mode, target = (root / "case").read_text().splitlines()
drv = "0" * 32 + "-test.drv"
ref = "1" * 32 + "-input"
cache = "https://cache.test"
other = "2" * 32 + "-other.drv"
roots = [drv, other] if mode.startswith("group-") else [drv]
mode = mode.removeprefix("group-")
queries = [(cache, roots), (cache, [ref]), (target, sorted([*roots, ref]))]
log = root / "calls"
index = len(log.read_text().splitlines())
if index >= len(queries):
    with log.open("a") as stream:
        print("unexpected", sys.argv, file=stream)
    sys.exit(1)
store, paths = queries[index]
expected = ["--extra-experimental-features", "nix-command", "--offline", "--store", store,
            "--option", "substituters", "", "path-info", "--json", "--json-format", "2", "--"]
expected += ["/nix/store/" + name for name in paths]
with log.open("a") as stream:
    if sys.argv[1:] != expected:
        print("unexpected", sys.argv, file=stream)
        sys.exit(1)
    print(store, file=stream)


def row(size, refs):
    return dict(version=2, storeDir="/nix/store", narHash="sha256-" + "A" * 43 + "=",
                narSize=size, references=refs)


rows = {drv: row(37, [ref]), other: row(41, [ref]), ref: row(91, [])}
info = {name: rows[name] for name in paths}
if index == 1 and mode == "source-null":
    info[ref] = None
if index == 2:
    if mode in ("partial", "empty"):
        for path in roots:
            info[path] = None
    if mode in ("orphan", "empty"):
        info[ref] = None
    if mode == "missing-row":
        del info[ref]
    if mode == "changed":
        info[ref]["narSize"] += 1
print(json.dumps(dict(version=2, storeDir="/nix/store", info=info)))
