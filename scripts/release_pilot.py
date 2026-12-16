"""Linux release pilot. Run inside a fresh delegated systemd user scope."""
from dataclasses import asdict, dataclass
from functools import partial
from http.server import SimpleHTTPRequestHandler, HTTPServer
from tempfile import TemporaryDirectory
from threading import Thread
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import runpy
import subprocess
import time

driver = runpy.run_path(str(Path(__file__).with_name("compare-releases.py")))
reports = runpy.run_path(str(Path(__file__).with_name("release_reports.py")))
write = driver["write_json"]


@dataclass(frozen=True)
class Cell:
    pin: str
    workers: int
    warmup: str

    def command(self, config, provider):
        options = argparse.Namespace(workers=self.workers, max_memory_size=1280, controls_only=False)
        return driver["command"](config, config["revisions"][self.pin], provider, options)


def arguments(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("config", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--output", required=True, type=Path, help="new private results directory")
    parser.add_argument("--pin", choices=("earlier", "later"), default="later")
    parser.add_argument("--workers", choices=(4, 6), type=int, default=4)
    parser.add_argument("--warmup", choices=("seeded", "read"), default="read",
                        help="start after seeding, or additionally read both source trees")
    args = parser.parse_args(argv)
    return args.config, args.output.resolve(), Cell(args.pin, args.workers, args.warmup)


def output(*cmd):
    return subprocess.check_output(cmd, text=True, timeout=300).strip()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def delegate():
    scope = Path("/sys/fs/cgroup" + Path("/proc/self/cgroup").read_text().strip().split("::")[1])
    require(scope.name.startswith("run-") and scope.suffix == ".scope", "use a new systemd-run scope")
    client = scope / "driver"
    client.mkdir()
    (client / "cgroup.procs").write_text("0")
    (scope / "cgroup.subtree_control").write_text("+cpu +memory")
    return scope


def stock(argv):
    drv = output("nix-instantiate", *argv[argv.index("--argstr"):], "-A", "hello.x86_64-linux")
    out = output("nix-store", "-q", "--outputs", drv)
    inputs = json.loads(output("nix", "derivation", "show", drv))["derivations"][Path(drv).name]["inputs"]
    roots = ["/nix/store/" + name for name in inputs["srcs"]]
    for name, spec in inputs["drvs"].items():
        require(spec["outputs"] == ["out"] and not spec["dynamicOutputs"], "unexpected hello input")
        roots.append(output("nix-store", "-r", "/nix/store/" + name + "!out"))
    return dict(drvPath=drv, outputs={"out": out}), roots


def source_trees(directory, source):
    return Path(source), directory / "evaluator" / source[1:]


def sample_pages(directory, source, fincore):
    # Request a cachestat-only field to avoid treating a restricted mincore
    # result as evidence that every page is resident. Filesystem caches (e.g.
    # the ZFS ARC) may still hold data outside the Linux page cache.
    samples = []
    for tree in source_trees(directory, source):
        for name in ("release.nix", "all-packages.nix"):
            path = str(tree / "pkgs" / "top-level" / name)
            sample = dict(file=path, pages=None)
            try:
                proc = subprocess.run([fincore, "-bJ", "-o", "FILE,SIZE,PAGES,DIRTY_PAGES", path],
                                      capture_output=True, text=True, timeout=10, check=True)
                row, = json.loads(proc.stdout)["fincore"]
                if (row["file"] == path and type(row["dirty_pages"]) is int
                        and type(row["pages"]) is int and row["pages"] >= 0):
                    sample.update(size=row["size"], pages=row["pages"])
            except (OSError, subprocess.SubprocessError, KeyError, ValueError, TypeError) as error:
                sample["error"] = getattr(error, "stderr", None) or str(error)
            samples.append(sample)
    return samples


def verify_samples(directory, source, samples, treatment):
    """Repeat the VM residency gate on the final per-file spot checks."""
    require(treatment in ("warm", "cold"), "invalid residency treatment")
    page = os.sysconf("SC_PAGE_SIZE")
    paths = [tree / "pkgs/top-level" / name for tree in source_trees(directory, source)
             for name in ("release.nix", "all-packages.nix")]
    for path, row in zip(paths, samples, strict=True):
        size = path.stat().st_size
        expected = (size + page - 1) // page if treatment == "warm" else 0
        require(row["file"] == str(path) and row.get("size") == size > 0
                and type(row.get("pages")) is int and row["pages"] == expected,
                f"invalid final residency reading: {row}")


def warmup(directory, source, treatment):
    if treatment == "seeded":
        return []
    require(treatment == "read", "unknown warmup")
    # The store copy itself can warm pages. Never flush shared caches.
    counts = []
    for tree in source_trees(directory, source):
        count = 0
        for base, _, files in tree.walk(on_error=raise_error):
            for name in files:
                path = base / name
                if not path.is_symlink():
                    path.read_bytes()
                    count += 1
        counts.append(count)
    require(counts[0] == counts[1] > 0, "incomplete source warmup")
    return counts


def raise_error(error):
    raise error


def prepare(directory, pin, expected, roots):
    store = "local?root=" + str(directory / "builder")
    remote = "local?root=" + str(directory / "evaluator")
    for uri, paths in [(store, [expected["drvPath"], *roots]), (remote, [pin["source"]])]:
        output("nix", "--offline", "copy", "--no-check-sigs", "--to", uri, *paths)
    inventory = sorted(output("nix", "--store", store, "path-info", "--all").splitlines())
    require(expected["outputs"]["out"] not in inventory, "prebuilt output")
    require(output("nix", "--store", remote, "path-info", "--all") == pin["source"], "evaluator seed")
    write(directory / "seed.json", inventory)
    return store, remote


def phase_seen(log):
    """A writer may split the marker across two flushes."""
    while True:
        offset = log.tell()
        line = log.readline()
        if not line.endswith(b"\n"):
            log.seek(offset)
            return False
        if line.rstrip() == b"hello> Running phase: unpackPhase":
            return True


def meters(group):
    readings = {}
    try:
        cpu = dict(row.split() for row in (group / "cpu.stat").read_text().splitlines())
        readings["cpuUsec"] = int(cpu["usage_usec"])
    except (OSError, KeyError, ValueError):
        pass
    try:
        readings["peakBytes"] = int((group / "memory.peak").read_text())
    except (OSError, ValueError):
        pass
    return readings


def evaluator_command(config, group, argv):
    return [config["shell"], "-c", 'echo 0 > "$1/cgroup.procs" || exit 125; shift; exec "$@"',
              "pilot", str(group), config["timeout"], "-k", "10", "960", *argv]


def build_command(config, store, drv):
    return [config["timeout"], "-k", "10", "300", "nix", "--store", store, "--offline", "build",
            "-L", "--no-link", "--json", "--no-substitute", "--option", "builders", "",
            "--option", "require-drop-supplementary-groups", "false", "--cores", "1", "-j", "1",
            drv + "^out"]


def observe(directory, config, cell, expected, roots, scope, position, provider, condition):
    pin = config["revisions"][cell.pin]
    directory.mkdir()
    print("Preparing", directory, flush=True)
    store, remote = prepare(directory, pin, expected, roots)
    files, residency = condition(directory, pin["source"], cell.warmup)
    env = driver["environment"](directory, config["shell"])
    env.update(NIX_REMOTE=remote, IETS_PROGRESS="false", IETS_OFFLINE="1")
    argv = cell.command(config, provider)
    group = scope / directory.name
    group.mkdir()
    launch = evaluator_command(config, group, argv)
    status = dict(cell=asdict(cell), filesRead=files, residency=residency,
                  pageSamples=sample_pages(directory, pin["source"], config["fincore"]),
                  revision=pin["rev"], provider=provider, position=position, argv=argv, command=launch,
                  scope="full", shell=config["shell"], environment=env, exit=None, complete=False,
                  cpuUsec=None, peakBytes=None, firstKnownOut=None, selected=None, launchWindow=None,
                  elapsed=None, buildExit=None, load=os.getloadavg())
    path = directory / "status.json"
    write(path, status)
    if residency is not None:
        verify_samples(directory, pin["source"], status["pageSamples"], residency["treatment"])
    print("Evaluating", directory, flush=True)
    with (directory / "reports.jsonl").open("xb") as sink, (directory / "stderr").open("xb") as errors, \
            (directory / "reports.jsonl").open("rb") as stream, (directory / "build.log").open("w+b") as log, \
            (directory / "build.log").open("rb") as phases, (directory / "build.json").open("xb") as result:
        start = time.monotonic()
        def now():
            return time.monotonic() - start

        evaluator = subprocess.Popen(launch, env=env, stdout=sink, stderr=errors)
        builder = None
        line = 0
        while True:
            if status["exit"] is None and evaluator.poll() is not None:
                status.update(exit=evaluator.returncode, elapsed=now(), complete=evaluator.returncode == 0)
                require((group / "cgroup.procs").read_text() == "", "evaluator children remain")
                status.update(meters(group))
                write(path, status)
            if builder and status["launchWindow"] is None and phase_seen(phases):
                status["launchWindow"] = [status["dispatch"], now()]
                write(path, status)
            offset = stream.tell()
            data = stream.readline()
            if not data.endswith(b"\n"):
                stream.seek(offset)
                if status["exit"] is not None:
                    break
                time.sleep(.005)
                continue
            line += 1
            key, row = reports["parse"](data, line)
            if row.system != driver["SYSTEM"] or not row.outputs or not row.outputs.get("out"):
                continue
            mark = dict(attrPath=key, line=line, sha256=hashlib.sha256(data).hexdigest(), seconds=now())
            if status["firstKnownOut"] is None:
                status["firstKnownOut"] = mark
            if key == ("hello", driver["SYSTEM"]):
                require(builder is None and row.drv == expected["drvPath"] and row.outputs == expected["outputs"],
                        "duplicate or crossed selected report")
                cmd = build_command(config, store, row.drv)
                status.update(selected=mark, buildCommand=cmd, dispatch=now())
                builder = subprocess.Popen(cmd, stdout=result, stderr=log)
                write(path, status)
        require(not data, "unterminated report")
        if builder:
            status["buildExit"] = builder.wait()
            if not status["launchWindow"] and phase_seen(phases):
                status["launchWindow"] = [status["dispatch"], now()]
        write(path, status)
        print(directory, status["elapsed"], status["launchWindow"], status["buildExit"], flush=True)
        require(status["buildExit"] == 0 and status["launchWindow"] and
                json.loads((directory / "build.json").read_bytes()) == [expected], "unverified build")


def closure(store, root, trust=()):
    command = ["nix", "--store", store, "--offline", *trust]
    policy = ["--sigs-needed", "1"] if trust else ["--no-trust"]
    output(*command, "store", "verify", "--recursive", *policy, root)
    rows = json.loads(output(*command, "path-info", "--recursive", "--json", "--json-format", "1", root))
    require(root in rows and len(rows) > 1, "missing closure")
    return {path: dict(narHash=row["narHash"], narSize=row["narSize"], references=sorted(row["references"]))
            for path, row in rows.items()}


def compressed_bytes(cache, bodies):
    """Count only completed NAR bodies. Retain the individual requests on a retry."""
    wanted = sorted(("/nar/" + f.name, f.stat().st_size) for f in (cache / "nar").iterdir())
    observed = sorted((b["path"], b["bytes"]) for b in bodies if b["path"].startswith("/nar/"))
    return sum(size for _, size in observed) if wanted and observed == wanted else None


def transfer(directory, root):
    builder = "local?root=" + str(directory / "builder")
    receiver = "local?root=" + str(directory / "receiver")
    require(not output("nix", "--store", receiver, "path-info", "--all"), "receiver already populated")
    expected = closure(builder, root)
    cache = directory / "cache-http"
    cache.mkdir()
    with TemporaryDirectory(dir=directory) as private:
        key = Path(private) / "key"
        key.write_text(output("nix", "key", "generate-secret", "--key-name", "pilot-1") + "\n")
        public = subprocess.check_output(["nix", "key", "convert-secret-to-public"],
                                         input=key.read_bytes()).decode().strip()
        output("nix", "copy", "--from", builder, "--to", f"file://{cache}?secret-key={key}", root)

    bodies = []

    class Handler(SimpleHTTPRequestHandler):
        def copyfile(self, source, sink):
            start = source.tell()
            super().copyfile(source, sink)
            bodies.append(dict(path=self.path, bytes=source.tell() - start))

    trust = ["--option", "trusted-public-keys", public]
    with HTTPServer(("127.0.0.1", 0), partial(Handler, directory=cache)) as server:
        thread = Thread(target=server.serve_forever)
        thread.start()
        try:
            origin = f"http://127.0.0.1:{server.server_port}"
            negative = subprocess.run(["nix", "--store", origin, "--option", "trusted-public-keys", "",
                                       "store", "verify", "--no-contents", "--sigs-needed", "1", root],
                                      capture_output=True, timeout=60)
            require(negative.returncode != 0 and b"is untrusted" in negative.stderr, "missing trust rejection")
            bodies.clear()
            start = time.monotonic()
            output("nix", *trust, "copy", "--from", origin, "--to", receiver, root)
            duration = time.monotonic() - start
        finally:
            server.shutdown()
            thread.join()
    actual = closure(receiver, root, trust)
    require(actual == expected and sorted(actual) == sorted(output(
        "nix", "--store", receiver, "path-info", "--all").splitlines()), "receiver mismatch")
    write(directory / "transfer.json", dict(root=root, closure=actual, public=public, seconds=duration,
                                             bodies=bodies, wireBytes=None,
                                             narBytes=sum(row["narSize"] for row in actual.values()),
                                             compressedNarBytes=compressed_bytes(cache, bodies)))
    return actual


def verify_trial(directory, config, position, provider, summary, expected, scope, cell):
    """Reconcile the independent stream replay, invocation and live observations."""
    status = json.loads((directory / "status.json").read_bytes())
    pin = config["revisions"][cell.pin]
    argv = cell.command(config, provider)
    env = status["environment"]
    files = status["filesRead"]
    require(status["cell"] == asdict(cell) and status["scope"] == "full", "crossed cell")
    require(files == [] if cell.warmup == "seeded" else len(files) == 2 and files[0] == files[1] > 0,
            "crossed warmup")
    require(status["position"] == position and status["provider"] == provider
            and status["revision"] == pin["rev"] and status["argv"] == argv
            and status["command"] == evaluator_command(config, scope / directory.name, argv)
            and status["exit"] == 0 and status["complete"]
            and status["shell"] == config["shell"] == env["SHELL"], "crossed invocation")
    store = "local?root=" + str(directory / "builder")
    # Wrapper exit can precede observation of buffered reports and build logs.
    first, selected = status["firstKnownOut"]["seconds"], status["selected"]["seconds"]
    lower, upper = status["launchWindow"]
    require(all(type(v) in (float, int) and math.isfinite(v) and v >= 0
                for v in (first, selected, status["dispatch"], lower, upper, status["elapsed"]))
            and first <= selected <= status["dispatch"] == lower <= upper, "invalid timing")
    require(status["buildCommand"] == build_command(config, store, expected["drvPath"])
            and status["buildExit"] == 0 and json.loads((directory / "build.json").read_bytes()) == [expected],
            "unverified selected build")
    for label, field in [("firstKnownOut", "firstKnownOut"), ("selected", "hello")]:
        mark = status[label]
        replay = summary["visibility"][field]
        require(mark and replay and all(mark[k] == replay[k] for k in ("attrPath", "line", "sha256")),
                "live mark disagrees with replay")
    for key, name in [("TMPDIR", "tmp"), ("XDG_CACHE_HOME", "cache"),
                      ("XDG_CONFIG_HOME", "user-config"), ("NIX_CONF_DIR", "nix-config")]:
        require(env.pop(key) == str(directory / name), "crossed private directory")
    require(env.pop("NIX_REMOTE") == "local?root=" + str(directory / "evaluator"), "crossed evaluator")
    return (directory / "seed.json").read_bytes(), env, files


def publish(base, expected, config, scope, cell):
    runs = json.loads((base / "comparison/summary.json").read_bytes())["runs"]
    seeds = [verify_trial(base / name, config, i, provider, runs[name], expected, scope, cell)
             for i, (name, provider) in enumerate(zip(reports["RUNS"], driver["ORDER"], strict=True), 1)]
    require(all(seed == seeds[0] for seed in seeds), "different build seeds or evaluator environments")
    prior = None
    for name in reports["RUNS"]:
        directory = base / name
        os.environ["XDG_CACHE_HOME"] = str(directory / "transfer-cache")
        actual = transfer(directory, expected["outputs"]["out"])
        require(prior is None or prior == actual, "realization changed across trials")
        prior = actual


def host_condition(directory, source, treatment):
    return warmup(directory, source, treatment), None


def collect(config, base, cell, condition=host_condition):
    require(not any(c in str(base) for c in "?#&%"), "unsupported store URI character")
    scope = delegate()
    base.mkdir(parents=True)
    original = dict(os.environ)
    os.environ.clear()
    os.environ.update(PATH=original["PATH"], HOME=original["HOME"], TMPDIR=original["TMPDIR"],
                      SHELL=config["shell"], LC_ALL="C", NIX_PATH="", NIX_USER_CONF_FILES="",
                      NIX_CONF_DIR=str(base / "empty"), NIX_CONFIG="experimental-features = nix-command flakes")
    expected, roots = stock(cell.command(config, "iets"))
    write(base / "inputs.json", dict(config=config, cell=asdict(cell), expected=expected, roots=roots,
                                     nix=output("nix", "--version"), environment=dict(os.environ)))
    for position, provider in enumerate(driver["ORDER"], 1):
        observe(base / f"{position}-{provider}", config, cell, expected, roots, scope, position, provider, condition)
    require(reports["main"](base, release_jobs=["hello"]) == 0, "report disagreement")
    publish(base, expected, config, scope, cell)


if __name__ == "__main__":
    os.umask(0o077)
    config_path, output_dir, selected_cell = arguments()
    collect(json.loads(config_path.read_bytes()), output_dir, selected_cell)
