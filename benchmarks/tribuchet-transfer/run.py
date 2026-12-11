import argparse
import json
import random
import statistics
import subprocess
import tarfile
import tempfile
from collections import defaultdict
from pathlib import Path

REVISIONS = {
    "distant": (
        "37ef006f30ead5c2b533b32c3243e9f22a7a0d7c",
        "efbdf3d82a1e869805195527d8cb106b3e47d780",
    ),
    "adjacent": (
        "ed7380aeee08770743ababdbb7d058c6af678a15",
        "3ffa8910e09330bce956a53551a202b9a94a2ab7",
    ),
}
CASES = ("initial", "repeated", "changed", "repeated-change")


def archive(checkout, revision, target):
    target.mkdir()
    with subprocess.Popen(
        ["git", "-C", str(checkout), "archive", revision], stdout=subprocess.PIPE
    ) as git:
        with tarfile.open(fileobj=git.stdout, mode="r|") as repo:
            repo.extractall(target, filter="data")
        if git.wait():
            raise ValueError(f"cannot archive Tribuchet commit {revision}")


def shifted_fixture(old_tree, new_tree):
    old_tree.mkdir()
    new_tree.mkdir()
    rng = random.Random(57)
    body = rng.randbytes(8 << 20)
    (old_tree / "large").write_bytes(body)
    (new_tree / "large-renamed").write_bytes(
        rng.randbytes(733)
        + body[: 3 << 20]
        + rng.randbytes(13473)
        + body[(3 << 20) + 27113 :]
    )
    same = b"shared content with striped patterns\n" * (1 << 16)
    (old_tree / "repetitive").write_bytes(same)
    (new_tree / "repetitive").write_bytes(same)
    for index in range(64):
        common = (f"small row {index:03d}" * 400).encode("ascii")
        (old_tree / f"small-{index:03d}").write_bytes(common)
        (new_tree / f"small-{index:03d}").write_bytes(
            common + (b"edited" if index == 27 else b"")
        )


def measure(args, workspace):
    datasets = {}
    for name, (old_commit, new_commit) in REVISIONS.items():
        old_tree = workspace / f"{name}-base"
        new_tree = workspace / f"{name}-new"
        archive(args.tribuchet, old_commit, old_tree)
        archive(args.tribuchet, new_commit, new_tree)
        datasets[name] = (old_tree, new_tree)
    old_tree = workspace / "shift-base"
    new_tree = workspace / "shift-new"
    shifted_fixture(old_tree, new_tree)
    datasets["shift"] = (old_tree, new_tree)

    results = defaultdict(list)
    for name, (old_tree, new_tree) in datasets.items():
        for _ in range(5):
            with tempfile.TemporaryDirectory(prefix="trial-", dir=workspace) as trial:
                reply = subprocess.run(
                    [
                        args.probe,
                        args.nix_store,
                        old_tree,
                        new_tree,
                        Path(trial) / "cache",
                    ],
                    check=True,
                    text=True,
                    stdout=subprocess.PIPE,
                )
            rows = [json.loads(line) for line in reply.stdout.splitlines()]
            if tuple(row["sample"] for row in rows) != CASES:
                raise ValueError("probe returned unexpected cases")
            if any(
                row["missing_zstd"]
                for row in rows
                if row["sample"].startswith("repeated")
            ):
                raise ValueError("an identical replay unexpectedly missed chunks")
            for row in rows:
                results[name, row["sample"]].append(row)
    return results


def main():
    parser = argparse.ArgumentParser(
        description="Measure Tribuchet's local NAR chunk reuse"
    )
    parser.add_argument("probe", type=Path)
    parser.add_argument("nix_store", type=Path)
    parser.add_argument("tribuchet", type=Path, default=Path("../tribuchet"), nargs="?")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="tribuchet-transfer-") as directory:
        results = measure(args, Path(directory))
    for (fixture, sample), rows in results.items():
        counts = {
            name: value
            for name, value in rows[0].items()
            if name != "sample" and not name.endswith("_us")
        }
        if not all(
            all(row[name] == value for name, value in counts.items()) for row in rows
        ):
            raise ValueError("non-deterministic byte counts across trials")
        medians = {
            field: statistics.median(row[field] for row in rows)
            for field in rows[0]
            if field.endswith("_us")
        }
        print(json.dumps(dict(fixture=fixture, sample=sample, **counts, **medians)))


if __name__ == "__main__":
    main()
