"""Prepare and measure private ext4 trees inside the release comparison VM."""
from itertools import batched
import json
import os
from pathlib import Path
import runpy
import stat
import subprocess
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def measure(paths, fincore, warm):
    page = os.sysconf("SC_PAGE_SIZE")
    pages = resident = 0
    for batch in batched(paths, 512):
        # DIRTY_PAGES requires cachestat. mincore can return a synthetic
        # all-resident answer for a caller with insufficient access.
        rows = json.loads(subprocess.check_output(
            [fincore, "-bJ", "-o", "SIZE,PAGES,DIRTY_PAGES", *batch], timeout=30))["fincore"]
        for path, row in zip(batch, rows, strict=True):
            size = path.stat().st_size
            total = (size + page - 1) // page
            require(row["size"] == size and type(row["dirty_pages"]) is int and row["dirty_pages"] == 0
                    and type(row["pages"]) is int and row["pages"] == (total if warm else 0),
                    f"residency mismatch on {path}: {row}")
            pages += total
            resident += row["pages"]
    require(pages > 0, "empty source")
    return dict(files=len(paths), pageSize=page, totalPages=pages, residentPages=resident)


def evict(path):
    with path.open("rb") as stream:
        os.posix_fadvise(stream.fileno(), 0, 0, os.POSIX_FADV_DONTNEED)


def reject_one_sided(trees, fincore):
    # Warm only the evaluator copy. A reader can use the original path.
    original, private = [tree / "pkgs/top-level/release.nix" for tree in trees]
    private.read_bytes()
    measure([private], fincore, True)
    measure([original], fincore, False)
    try:
        measure([private, original], fincore, True)
    except ValueError:
        evict(private)
        return
    raise ValueError("one-sided warmup accepted")


def main(pilot_path, config_path, pin, workers, treatment, archive):
    os.umask(0o077)
    pilot = runpy.run_path(pilot_path)
    output = pilot["output"]
    config = json.loads(Path(config_path).read_bytes())
    source = config["revisions"][pin]["source"]
    copy = Path.cwd() / "source"
    copy.mkdir()
    nar = output("nix-store", "-q", "--hash", source)
    output("tar", "-xf", archive, "-C", copy)
    require("sha256:" + output("nix-hash", "--type", "sha256", "--base32", copy) == nar, "wrong source")
    output("mount", "--bind", copy, source)
    output("mount", "-o", "remount,bind,ro", source)
    require(os.path.samefile(copy, source), "source mount failed")

    observations = {}

    def condition(directory, source, warmup):
        trees = pilot["source_trees"](directory, source)
        require(not os.path.samefile(*trees), "shared evaluator tree")
        files = []
        for tree in trees:
            require(output("findmnt", "-n", "-o", "FSTYPE", "-T", tree) == "ext4", "expected ext4")
            require("sha256:" + output("nix-hash", "--type", "sha256", "--base32", tree) == nar, "wrong tree")
            files.append([base / name for base, _, names in tree.walk(on_error=pilot["raise_error"])
                          for name in names if stat.S_ISREG((base / name).lstat().st_mode)])
        os.sync()
        for paths in files:
            for path in paths:
                evict(path)
        reject_one_sided(trees, config["fincore"])
        counts = pilot["warmup"](directory, source, warmup)
        samples = [measure(paths, config["fincore"], treatment == "warm") for paths in files]
        require(samples[0] == samples[1], "different trees")
        require(counts == ([len(paths) for paths in files] if treatment == "warm" else []), "wrong warmup")
        observations[directory.name] = dict(treatment=treatment, narHash=nar,
                                            original=samples[0], evaluator=samples[1])
        return counts, observations[directory.name]

    cell = pilot["Cell"](pin, int(workers), {"cold": "seeded", "warm": "read"}[treatment])
    root = Path.cwd() / "trial"
    pilot["collect"](config, root, cell, condition)
    summary = json.loads((root / "comparison/summary.json").read_bytes())
    for name in pilot["reports"]["RUNS"]:
        run = summary["runs"][name]
        status = json.loads((root / name / "status.json").read_bytes())
        require(status["residency"] == observations[name], "crossed residency record")
        pilot["verify_samples"](root / name, source, status["pageSamples"], treatment)
        require(run["counts"]["jobs"] == 79331 and run["counts"]["diagnostics"] == 4408,
                "unexpected pinned release counts")


if __name__ == "__main__":
    main(*sys.argv[1:])
