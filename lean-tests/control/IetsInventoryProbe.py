"""Capture public and private Iets observations for the Lean inventory fixture."""

import argparse
import json
from pathlib import Path
import subprocess


def read_frames(output):
    return [json.loads(line) for line in output.splitlines() if line.startswith(b"{")]


def ordinary_rows(frames):
    return sorted(
        json.dumps({key: value for key, value in frame.items() if key != "stats"}, sort_keys=True)
        for frame in frames if frame.get("kind") != "branchInventory"
    )


def check_collector(executable, env, args, scratch, chunks, chunk, private_frames):
    command = [executable, "eval-jobs", "--workers", "2", *args[1:]]
    ordinary = subprocess.run(command, env=env, capture_output=True, timeout=30, check=True)
    observed = subprocess.run(
        [*command, "--emit-branch-inventory"], env=env, capture_output=True, timeout=30, check=True,
    )
    (scratch / f"collector-{chunks}-{chunk}.jsonl").write_bytes(observed.stdout)
    default_frames = read_frames(ordinary.stdout)
    assert not any(frame.get("kind") == "branchInventory" for frame in default_frames)
    frames = read_frames(observed.stdout)
    assert ordinary_rows(frames) == ordinary_rows(default_frames), "opt-in changed jobs or diagnostics"
    inventories = {}
    for frame in frames:
        if frame.get("kind") != "branchInventory":
            continue
        assert frame["version"] == 1 and frame["chunks"] == chunks and frame["chunk"] == chunk
        assert frame["chunkDepth"] == 2
        path = tuple(frame["attrPath"])
        assert path not in inventories, f"duplicate inventory for {path}"
        inventories[path] = frame["attrs"]
    expected = {tuple(frame["attrPath"]): frame["attrs"] for frame in private_frames if "attrs" in frame}
    assert inventories == expected, "collector changed the observed inventory or its slice"
    if chunks == 1:
        assert any("drvPath" in frame for frame in frames) and any("error" in frame for frame in frames)
        for incompatible in (["--max-memory-size", "0"], ["--constituents"]):
            rejected = subprocess.run(
                [*command, "--emit-branch-inventory", *incompatible],
                env=env, capture_output=True, timeout=30, check=False,
            )
            assert rejected.returncode != 0 and not rejected.stdout, "unsupported traversal emitted evidence"


def capture(executable, scratch, collector=False):
    scratch.mkdir(parents=True, exist_ok=True)
    empty_config = str(scratch / "no-config")
    env = {
        "HOME": empty_config,
        "XDG_CONFIG_HOME": empty_config,
        "NIX_CONF_DIR": empty_config,
        "NIX_USER_CONF_FILES": "",
        "NIX_CONFIG": "restrict-eval = true\nallowed-uris =",
        "IETS_OFFLINE": "1",
        "IETS_NIX_FALLBACK": "never",
        "IETS_CACHE": "false",
        "TMPDIR": str(scratch),
        "XDG_CACHE_HOME": str(scratch),
    }
    flags = [
        "--no-instantiate",
        "--pure-eval",
        "--option", "allow-import-from-derivation", "false",
        "--max-jobs", "0",
    ]
    declaration = """let d = derivation {
      name = "same-inventory-probe";
      system = "x86_64-linux";
      builder = "/bin/sh";
    }; in """
    variants = {
        "missing": "{ good = d; }",
        "non-job": "{ good = d; scalar = 1; }",
        "pruned-descendant": "{ good = d; nested.hidden = d; }",
    }
    for name, body in variants.items():
        command = [executable, "eval-jobs", *flags,
                   "--max-memory-size", "0", "--expr", declaration + body]
        result = subprocess.run(command, env=env, capture_output=True, timeout=30, check=True)
        (scratch / f"public-{name}.jsonl").write_bytes(result.stdout)
        (scratch / f"public-{name}.stderr").write_bytes(result.stderr)

    body = """{
      good = d;
      scalar = 1;
      nested = { a = d; b = d; "literal.dot" = 9; inaccessible = throw "unexamined descendant"; };
      broken = throw "inaccessible subtree";
    }"""
    paths = [[], ["nested"], ["nested", "a"], ["nested", "b"],
             ["nested", "literal.dot"], ["nested", "missing"], ["scalar"], ["broken"]]
    for chunks, chunk in [(1, 0), (2, 0), (2, 1)]:
        arguments = ["--", *flags, "--force-recurse", "--chunks", str(chunks),
                     "--chunk", str(chunk), "--chunk-depth", "2", "--expr", declaration + body]
        request = "\n".join([json.dumps(arguments), *("do " + json.dumps(path) for path in paths), "exit", ""])
        result = subprocess.run(
            [executable, "eval-jobs", "--worker", "--worker-args-from-pipe"],
            env=env, input=request.encode(), capture_output=True, timeout=30, check=True,
        )
        stem = scratch / f"worker-{chunks}-{chunk}"
        stem.with_suffix(".requests").write_text(request)
        stem.with_suffix(".responses").write_bytes(result.stdout)
        stem.with_suffix(".stderr").write_bytes(result.stderr)
        if collector:
            check_collector(executable, env, arguments, scratch, chunks, chunk, read_frames(result.stdout))

    if collector:
        # An aggregate may refer to a real sibling or to a missing constituent.
        # The inventory mode never asks Iets to resolve that relation.
        observations = []
        for target in ["member", "missing"]:
            tree = """{
              member = d;
              broken = throw "diagnostic leaf";
              nested."literal.dot" = d // { _hydraAggregate = true; constituents = [ "%s" ]; };
            }""" % target
            command = [executable, "eval-jobs", "--workers", "1", *flags,
                       "--force-recurse", "--chunks", "1", "--chunk", "0", "--chunk-depth", "2",
                       "--expr", declaration + tree, "--emit-branch-inventory"]
            run = subprocess.run(command, env=env, capture_output=True, timeout=30, check=True)
            (scratch / f"tree-{target}.jsonl").write_bytes(run.stdout)
            observations.append(ordinary_rows(read_frames(run.stdout)))
        assert observations[0] == observations[1], "constituents changed named reports"
        refused = subprocess.run([*command, "--constituents"], env=env, capture_output=True, timeout=30)
        assert refused.returncode != 0 and b"--emit-branch-inventory requires" in refused.stderr

        # Keep two different segmented parents with the same dot-joined
        # spelling. One split inventory for solo must be explicitly empty.
        forest = """{
          broken = throw "terminal diagnostic";
          nested = { a = d; b = d; };
          solo.a = d;
          "literal.dot".leaf = d;
          literal.dot.leaf = d;
        }"""
        slices = []
        for chunks, chunk in [(1, 0), (2, 0), (2, 1)]:
            command = [executable, "eval-jobs", "--workers", "2", *flags, "--force-recurse",
                       "--chunks", str(chunks), "--chunk", str(chunk), "--chunk-depth", "2",
                       "--expr", declaration + forest, "--emit-branch-inventory"]
            run = subprocess.run(command, env=env, capture_output=True, timeout=30, check=True)
            (scratch / f"partition-{chunks}-{chunk}.jsonl").write_bytes(run.stdout)
            slices.append(read_frames(run.stdout))
        assert ordinary_rows(slices[0]) == ordinary_rows(slices[1] + slices[2])
        assert sorted(row["attrs"] for row in slices[1] + slices[2]
                      if row["attrPath"] == ["solo"]) == [[], ["a"]]

        # The slice can look complete at every observed node while omitting a peer.
        partial = [executable, "eval-jobs", "--workers", "1", *flags,
                   "--force-recurse", "--chunks", "2", "--chunk", "0", "--chunk-depth", "1",
                   "--expr", declaration + "{ a = d; b = d; }", "--emit-branch-inventory"]
        run = subprocess.run(partial, env=env, capture_output=True, timeout=30, check=True)
        frames = read_frames(run.stdout)
        assert len(frames) == 2 and frames[0]["attrs"] == frames[1]["attrPath"]
        (scratch / "tree-slice.jsonl").write_bytes(run.stdout)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path, help="pinned Nix-built Iets executable")
    parser.add_argument("scratch", type=Path, help="repository-local scratch directory")
    parser.add_argument("--collector", action="store_true", help="check opt-in output from the patched collector")
    options = parser.parse_args()
    capture(str(options.executable.resolve()), options.scratch.resolve(), options.collector)
