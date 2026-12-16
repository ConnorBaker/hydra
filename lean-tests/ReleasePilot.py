"""Negative controls for the release pilot's live observations."""
from io import BytesIO
from pathlib import Path
import os
import runpy
import sys
from tempfile import TemporaryDirectory

pilot = runpy.run_path(sys.argv[1])

marker = b"hello> Running phase: unpackPhase\n"
for split in range(len(marker)):
    stream = BytesIO(b"building 'hello'...\n" + marker[:split])
    assert not pilot["phase_seen"](stream)
    offset = stream.tell()
    stream.seek(0, 2)
    stream.write(marker[split:])
    stream.seek(offset)
    assert pilot["phase_seen"](stream)
assert not pilot["phase_seen"](BytesIO(b"other> Running phase: unpackPhase\n"))

with TemporaryDirectory() as tmp:
    directory = Path(tmp)
    (directory / "cpu.stat").write_text("usage_usec 0\n")
    assert pilot["meters"](directory) == {"cpuUsec": 0}
    (directory / "memory.peak").write_text("999\n")
    (directory / "cpu.stat").write_text("unknown\n")
    assert pilot["meters"](directory) == {"peakBytes": 999}

    (directory / "nar").mkdir()
    (directory / "nar/a").write_bytes(b"abc")
    (directory / "nar/b").write_bytes(b"de")
    first = dict(path="/nar/a", bytes=3)
    second = dict(path="/nar/b", bytes=2)
    measure = pilot["compressed_bytes"]
    assert measure(directory, [second, dict(path="/a.narinfo", bytes=1), first]) == 5
    for bad in ([], [first], [first, second, first], [dict(first, bytes=2), second]):
        assert measure(directory, bad) is None


# Replay all cells against distinct source identities, budgets and both orders.
config = dict(iets="/iets", nixEvalJobs="/nej", shell="/bash", timeout="/timeout",
              revisions={key: dict(source="/nix/store/" + key, shortRev=key, rev=key + "-rev")
                         for key in ("earlier", "later")})
expected = dict(drvPath="/nix/store/hello.drv", outputs={"out": "/nix/store/hello"})
args = ["config", "--output", "results"]
assert pilot["arguments"](args)[2] == pilot["Cell"]("later", 4, "read")
with TemporaryDirectory() as tmp:
    base = Path(tmp)
    source = base / "source"
    copy = base / "evaluator" / str(source)[1:]
    for tree in (source, copy):
        tree.mkdir(parents=True)
        (tree / "file").write_bytes(b"hello")
        (tree / "link").symlink_to("absent")
    for pin, revision in config["revisions"].items():
        for workers in (4, 6):
            for treatment in ("seeded", "read"):
                _, _, cell = pilot["arguments"](args + ["--pin", pin, "--workers", str(workers),
                                                        "--warmup", treatment])
                files = pilot["warmup"](base, str(source), cell.warmup)
                assert files == ([] if treatment == "seeded" else [1, 1])
                for position, provider in enumerate(("iets", "nix-eval-jobs", "nix-eval-jobs", "iets"), 1):
                    directory = base / f"{pin}-{workers}-{treatment}" / f"{position}-{provider}"
                    directory.mkdir(parents=True)
                    argv = cell.command(config, provider)
                    assert argv[0] == ("/iets" if provider == "iets" else "/nej")
                    assert argv[argv.index("--workers") + 1] == str(workers)
                    assert argv[argv.index("--max-memory-size") + 1] == "1280"
                    assert "--select" not in argv and "--no-instantiate" in argv
                    assert argv[-1] == revision["source"] + "/pkgs/top-level/release.nix"
                    assert revision["rev"] in argv[argv.index("nixpkgs") + 1]
                    mark = dict(attrPath=["hello", "x86_64-linux"], line=1, sha256="digest", seconds=1)
                    summary = dict(visibility=dict(firstKnownOut=mark, hello=mark))
                    store = "local?root=" + str(directory / "builder")
                    env = pilot["driver"]["environment"](directory, config["shell"])
                    env.update(NIX_REMOTE="local?root=" + str(directory / "evaluator"))
                    status = dict(cell=vars(cell), filesRead=files, scope="full", position=position,
                                  revision=revision["rev"], provider=provider, argv=argv, environment=env,
                                  command=pilot["evaluator_command"](config, base / directory.name, argv),
                                  exit=0, complete=True, shell=config["shell"], firstKnownOut=mark, selected=mark,
                                  buildCommand=pilot["build_command"](config, store, expected["drvPath"]),
                                  buildExit=0, elapsed=0.5, dispatch=2, launchWindow=[2, 3])
                    pilot["write"](directory / "seed.json", [expected["drvPath"]])
                    pilot["write"](directory / "build.json", [expected])

                    def verify(**changes):
                        pilot["write"](directory / "status.json", dict(status, **changes))
                        pilot["verify_trial"](directory, config, position, provider, summary, expected, base, cell)

                    verify()
                    for change in (dict(cell=dict(vars(cell), workers=10-workers)),
                                   dict(filesRead=[] if files else [1, 1]),
                                   dict(revision="other"), dict(provider="other"), dict(position=5-position),
                                   dict(argv=argv[:-1]), dict(selected=dict(mark, sha256="other")),
                                   dict(firstKnownOut=dict(mark, seconds=-1)), dict(elapsed=None),
                                   dict(firstKnownOut=dict(mark, seconds=2)), dict(launchWindow=[2, 1]),
                                   dict(elapsed=float("inf"))):
                        try:
                            verify(**change)
                        except ValueError:
                            continue
                        raise AssertionError(change)

    samples = pilot["sample_pages"](base, str(source), str(base / "absent"))
    assert len(samples) == 4 and all(sample["pages"] is None for sample in samples)

    # Only the VM requests strict residency. The evaluator can still read
    # through the original path even with a private NIX_REMOTE.
    verify_samples = pilot["verify_samples"]
    observed = []
    for tree in (source, copy):
        top = tree / "pkgs/top-level"
        top.mkdir(parents=True)
        for name in ("release.nix", "all-packages.nix"):
            path = top / name
            size = os.sysconf("SC_PAGE_SIZE") + 1
            path.write_bytes(b"x" * size)
            observed.append(dict(file=str(path), size=size, pages=2))
    cold = [dict(sample, pages=0) for sample in observed]
    verify_samples(base, str(source), observed, "warm")
    verify_samples(base, str(source), cold, "cold")
    for bad in (cold[:2] + observed[2:], observed[:2] + cold[2:], observed[:-1], observed[::-1],
                [dict(observed[0], pages=None), *observed[1:]], [dict(observed[0], pages=1), *observed[1:]]):
        for treatment in ("warm", "cold"):
            try:
                verify_samples(base, str(source), bad, treatment)
            except ValueError:
                continue
            raise AssertionError((bad, treatment))
