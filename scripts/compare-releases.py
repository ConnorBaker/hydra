#!/usr/bin/env python3
"""Compare two pinned evaluators on Nixpkgs releases or their control jobs.

The experiment is serial. Each process gets a new cache directory, but the
host's store and page cache are shared. A deadline leaves a partial stream.
Completion means the timeout wrapper exited successfully. It assumes that
providers keep workers in their process group and join all report writers
before success. This alone cannot establish exhaustive release coverage.
"""

import argparse
import json
import math
import os
from pathlib import Path
import select
import signal
import subprocess
import sys
import tempfile
import time


ORDER = ("iets", "nix-eval-jobs", "nix-eval-jobs", "iets")
SYSTEM = "x86_64-linux"
CONTROLS = """jobs: {
  inherit (jobs) tarball AAAAAASomeThingsFailToEvaluate;
  hello.x86_64-linux = jobs.hello.x86_64-linux;
  coreutils.x86_64-linux = jobs.coreutils.x86_64-linux;
  ivm.x86_64-linux = jobs.ivm.x86_64-linux;
}"""


def positive(value):
    n = int(value)
    if n < 1:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return n


def write_json(path, value):
    pending = path.with_suffix(".pending")
    pending.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    pending.replace(path)


def command(config, pin, provider, args):
    # Match nixos-tests/nixpkgs-release-matrix.nix, including the checkout
    # attributes used to construct the tarball derivation.
    source, rev = pin["source"], pin["rev"]
    checkout = (
        f'{{ outPath = builtins.storePath {json.dumps(source)}; revCount = 1; '
        f'shortRev = {json.dumps(pin["shortRev"])}; '
        f'rev = {json.dumps(rev)}; revision = {json.dumps(rev)}; }}'
    )
    executable = [config["iets"], "eval-jobs"] if provider == "iets" else [config["nixEvalJobs"]]
    return [
        *executable, "--impure", "--no-instantiate", "--force-recurse",
        "--workers", str(args.workers), "--max-memory-size", str(args.max_memory_size),
        "--argstr", "system", SYSTEM, "--arg", "supportedSystems", json.dumps([SYSTEM]),
        "--arg", "nixpkgs", checkout, "--option", "allow-import-from-derivation", "false",
        *(["--select", CONTROLS] if args.controls_only else []),
        f"{source}/pkgs/top-level/release.nix",
    ]


def environment(root, shell):
    for name in ("tmp", "cache", "nix-config", "user-config"):
        (root / name).mkdir()
    return dict(
        os.environ, TMPDIR=str(root / "tmp"), XDG_CACHE_HOME=str(root / "cache"),
        XDG_CONFIG_HOME=str(root / "user-config"), NIX_CONF_DIR=str(root / "nix-config"),
        NIX_USER_CONF_FILES="", NIX_CONFIG="", NIX_PATH="", IETS_NIX_FALLBACK="never",
        # The pinned drbd driver reads SHELL in its postPatch expression.
        SHELL=shell, IETS_CACHE="false", LC_ALL="C",
    )


def usage(path):
    # GNU time's maximum RSS is not an aggregate peak of concurrent workers.
    # The outer timeout can terminate the meter before it writes anything.
    try:
        user, system, rss = path.read_text().split()
        return {"userSeconds": float(user), "systemSeconds": float(system), "maxRssKiB": int(rss)}
    except (OSError, ValueError):
        return None


def measured_command(config, args, stats, argv):
    return [
        config["timeout"], "--kill-after=10s", f"{args.timeout}s",
        config["time"], "-q", "-f", "%U %S %M", "-o", str(stats), *argv,
    ]


def size_windows(pid, file, start):
    """Record growth before wrapper exit. Never wait for an inherited writer."""
    try:
        fd = os.pidfd_open(pid)
    except (AttributeError, OSError):
        return None
    try:
        poll = select.poll()
        poll.register(fd, select.POLLIN)
        previous = 0
        size = 0
        windows = []
        while True:
            before = time.monotonic() - start
            observed = os.fstat(file.fileno()).st_size
            after = time.monotonic() - start
            if poll.poll(0):
                break
            if observed < size:
                return None
            if observed > size:
                # A crossing can occur during either fstat. Keep the start of
                # the previous read and the end of the current one.
                windows.append([observed, previous, after])
                size = observed
            previous = before
            if poll.poll(10):
                break
        return windows
    finally:
        os.close(fd)


def run(directory, config, pin, provider, index, args):
    directory.mkdir()
    stats = directory / "stats"
    argv = command(config, pin, provider, args)
    wrapped = measured_command(config, args, stats, argv)
    status = {
        "revision": pin["rev"], "provider": provider, "position": index, "argv": argv,
        "scope": "controls" if args.controls_only else "full", "shell": config["shell"],
        "command": wrapped, "exit": None, "complete": False, "elapsed": None, "usage": None,
    }
    path = directory / "status.json"
    write_json(path, status)
    print(f"Starting {directory}", file=sys.stderr, flush=True)
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as scratch:
        env = environment(Path(scratch).resolve(), config["shell"])
        # Write directly to disk. The deadline covers the producer and its
        # process group even when a descendant keeps a stream open.
        with (directory / "reports.jsonl").open("xb") as reports, (directory / "stderr").open("xb") as errors:
            start = time.monotonic()
            try:
                child = subprocess.Popen(wrapped, env=env, stdout=reports, stderr=errors, start_new_session=True)
                try:
                    status["sizeWindows"] = size_windows(child.pid, reports, start)
                    # GNU time can exit on TERM before the producer, causing
                    # timeout to skip its later KILL. Keep the group leader
                    # unreaped until remaining writers have been signalled.
                    os.waitid(os.P_PID, child.pid, os.WEXITED | os.WNOWAIT)
                finally:
                    try:
                        os.killpg(child.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    status["exit"] = child.wait()
                status["complete"] = status["exit"] == 0
            except OSError as error:
                status["error"] = str(error)
            finally:
                status["elapsed"] = time.monotonic() - start
                status["usage"] = usage(stats)
                write_json(path, status)
    print(f"Finished {directory} wrapper exit={status['exit']} elapsed={status['elapsed']:.2f}s",
          file=sys.stderr, flush=True)


def measurement(value):
    return value if type(value) in (int, float) and value >= 0 and math.isfinite(value) else None


def matched_costs(directory, config, pin, args):
    """Compare adjacent runs in each order. Missing meters never become zero."""
    summary = json.loads((directory / "comparison/summary.json").read_text())
    scope = "controls" if args.controls_only else "full"
    if not summary["agrees"] or summary.get("scope", "full") != scope or not config.get("shell"):
        return None
    runs = {}
    for index, provider in enumerate(ORDER, 1):
        name = f"{index}-{provider}"
        path = directory / name
        status = json.loads((path / "status.json").read_text())
        argv = command(config, pin, provider, args)
        if (status.get("complete") is not True or status.get("exit") != 0
                or status.get("scope", "full") != scope
                or status.get("shell") != config["shell"]
                or status.get("provider") != provider or status.get("revision") != pin["rev"]
                or status.get("position") != index or status.get("argv") != argv
                or status.get("command") != measured_command(config, args, path / "stats", argv)):
            return None
        meter = status.get("usage")
        if not isinstance(meter, dict):
            meter = {}
        user = measurement(meter.get("userSeconds"))
        system = measurement(meter.get("systemSeconds"))
        runs[name] = dict(wallSeconds=measurement(status.get("elapsed")),
                          cpuSeconds=None if user is None or system is None else user + system,
                          maxRssKiB=measurement(meter.get("maxRssKiB")))
    pairs = []
    first, second, third, fourth = runs
    for order, a, b in (([first, second], first, second), ([third, fourth], fourth, third)):
        delta = {}
        for key, x in runs[a].items():
            y = runs[b][key]
            delta[key] = None if x is None or y is None else x - y
        pairs.append(dict(order=order, ietsMinusNixEvalJobs=delta))
    return dict(revision=pin["rev"], scope=scope, shell=config["shell"], runs=runs, pairs=pairs)


def experiment(config, args):
    releases = ("earlier", "later") if args.release == "both" else (args.release,)
    for name in ("iets", "nixEvalJobs", "shell", "time", "timeout", "comparator"):
        tool = Path(config[name])
        if not tool.is_absolute() or not tool.is_file() or (name != "comparator" and not os.access(tool, os.X_OK)):
            raise ValueError(f"missing or invalid {name} path")
    for release in releases:
        pin = config["revisions"][release]
        source = Path(pin["source"])
        rev = pin["rev"]
        if not source.is_absolute() or not (source / "pkgs/top-level/release.nix").is_file():
            raise ValueError(f"missing {release} release file")
        if len(rev) != 40 or any(c not in "0123456789abcdef" for c in rev) or pin["shortRev"] != rev[:12]:
            raise ValueError(f"invalid {release} revision")

    output = args.output.absolute()
    output.mkdir(parents=True)
    write_json(output / "config.json", config)
    codes = {}
    for release in releases:
        directory = output / release
        directory.mkdir()
        pin = config["revisions"][release]
        for i, provider in enumerate(ORDER, 1):
            run(directory / f"{i}-{provider}", config, pin, provider, i, args)
        compare = [sys.executable, "-I", config["comparator"], directory]
        compare.extend(f"--release-job={job}" for job in config["releaseJobs"])
        if release == "later" and codes.get("earlier") == 0:
            compare.extend(["--earlier", output / "earlier"])
        comparison = subprocess.run(compare)
        codes[release] = comparison.returncode
        if comparison.returncode in (0, 1, 2) and (directory / "comparison/summary.json").is_file():
            costs = matched_costs(directory, config, pin, args) if comparison.returncode == 0 else None
            write_json(directory / "comparison/costs.json", costs)
        print(f"{release} comparison exit={comparison.returncode} {directory / 'comparison/summary.json'}",
              file=sys.stderr, flush=True)
    write_json(output / "results.json", codes)
    if any(code not in (0, 2) for code in codes.values()):
        return 1
    return max(codes.values())


def interrupt(_signal, _frame):
    raise KeyboardInterrupt


def main():
    parser = argparse.ArgumentParser(
        prog="hydra-compare-releases", description=__doc__, allow_abbrev=False,
        formatter_class=argparse.ArgumentDefaultsHelpFormatter,
    )
    parser.add_argument("--config", required=True, type=Path, action="append", help=argparse.SUPPRESS)
    parser.add_argument("--output", required=True, type=Path, help="new private results directory")
    parser.add_argument("--controls-only", action="store_true",
                        help="select only the four release controls and the deliberate diagnostic")
    parser.add_argument("--release", choices=("earlier", "later", "both"), default="both", help="release pins")
    parser.add_argument("--workers", type=positive, default=4, help="workers per invocation")
    parser.add_argument("--max-memory-size", type=positive, default=1280,
                        help="memory setting passed to both providers (enforcement differs)")
    parser.add_argument("--timeout", type=positive, default=960, help="seconds per invocation")
    args = parser.parse_args()
    if len(args.config) != 1:
        parser.error("expected exactly one pinned configuration")
    os.umask(0o077)
    signal.signal(signal.SIGTERM, interrupt)
    try:
        return experiment(json.loads(args.config[0].read_text()), args)
    except KeyboardInterrupt:
        print("Interrupted. Unfinished observations remain incomplete.", file=sys.stderr)
        return 130
    except (OSError, KeyError, TypeError, ValueError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    sys.exit(main())
