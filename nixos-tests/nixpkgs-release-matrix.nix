{
  system,
  nixpkgs,
  iets,
}:

let
  pkgs = nixpkgs.legacyPackages.${system};
  pins = import ./nixpkgs-release-inputs.nix { inherit pkgs; };
  describe = pin: {
    inherit (pin) rev shortRev;
    source = toString pin.source;
  };
  revisions = builtins.mapAttrs (_: describe) pins;
  observeSelected = pkgs.writeText "hydra-nixpkgs-release-observations.nix" ''
    { releaseFile, system, supportedSystems, nixpkgs, selectors, diagnostic }:
    let
      release = import releaseFile { inherit system supportedSystems nixpkgs; };
      select = builtins.foldl' (value: name: builtins.getAttr name value) release;
      observe = job: {
        inherit (job) drvPath system;
        outputs = builtins.listToAttrs (map (name: {
          inherit name;
          value = (builtins.getAttr name job).outPath;
        }) job.outputs);
      };
    in {
      jobs = builtins.mapAttrs (_: selector: observe (select selector)) selectors;
      deliberateFailure = !(builtins.tryEval (select diagnostic)).success;
    }
  '';
  runRelease = pkgs.writeText "hydra-nixpkgs-release-matrix.py" ''
    import json
    import os
    import re
    import subprocess
    import sys
    import time
    from collections import Counter
    from pathlib import Path

    revisions = json.loads(r"""${builtins.toJSON revisions}""")
    system = "x86_64-linux"
    name = sys.argv[1]
    revision = revisions[name]
    source = revision["source"]
    root = Path("/var/lib/hydra-release-matrix") / name
    for directory in ("tmp", "nix-config", "cache", "user-config"):
        (root / directory).mkdir(parents=True, exist_ok=True)
    environment = dict(os.environ, **{
        "TMPDIR": str(root / "tmp"),
        "NIX_CONF_DIR": str(root / "nix-config"),
        "NIX_USER_CONF_FILES": "",
        "NIX_CONFIG": "",
        "XDG_CACHE_HOME": str(root / "cache"),
        "XDG_CONFIG_HOME": str(root / "user-config"),
        "IETS_NIX_FALLBACK": "never",
        "IETS_CACHE": "false",
    })
    checkout = (
        f"{{ outPath = builtins.storePath {json.dumps(source)}; revCount = 1; "
        f"shortRev = {json.dumps(revision['shortRev'])}; "
        f"rev = {json.dumps(revision['rev'])}; revision = {json.dumps(revision['rev'])}; }}"
    )
    release_file = f"{source}/pkgs/top-level/release.nix"
    release_arguments = [
        "--argstr", "system", system,
        "--arg", "supportedSystems", json.dumps([system]),
        "--arg", "nixpkgs", checkout,
        "--option", "allow-import-from-derivation", "false",
    ]
    selectors = {
        "coreutils": ("coreutils", system),
        "diffutils": ("diffutils", system),
        "findutils": ("findutils", system),
        "gawk": ("gawk", system),
        "gnugrep": ("gnugrep", system),
        "gnused": ("gnused", system),
        "hello": ("hello", system),
        "ivm": ("ivm", system),
        "tarball": ("tarball",),
    }
    deliberate_failure = ("AAAAAASomeThingsFailToEvaluate",)
    # Read-only stock evaluation checks these observations independently of Iets traversal.
    stock = subprocess.run([
        "${pkgs.coreutils}/bin/timeout", "--kill-after=5s", "45s",
        "${pkgs.nix}/bin/nix-instantiate", "--eval", "--strict", "--json",
        *release_arguments,
        "--argstr", "releaseFile", release_file,
        "--arg", "selectors", "builtins.fromJSON " + json.dumps(json.dumps(selectors)),
        "--arg", "diagnostic", "builtins.fromJSON " + json.dumps(json.dumps(deliberate_failure)),
        "${observeSelected}",
    ], env=environment, capture_output=True, text=True)
    assert stock.returncode == 0, f"{name} stock Nix exited {stock.returncode}\n{stock.stderr}"
    oracle = json.loads(stock.stdout)
    assert oracle["deliberateFailure"], f"{name} stock Nix accepted the deliberate failing job"

    maximum_rss = root / "max-rss-kib"
    command = [
        "${pkgs.coreutils}/bin/timeout", "--kill-after=10s", "480s",
        "${pkgs.time}/bin/time", "-f", "%M", "-o", str(maximum_rss),
        "${pkgs.lib.getExe iets}", "eval-jobs",
        "--impure", "--no-instantiate", "--force-recurse",
        "--workers", "2", "--max-memory-size", "768",
        *release_arguments,
        release_file,
    ]
    reports_path = root / "reports.jsonl"
    diagnostics_path = root / "stderr"
    start = time.monotonic()
    with reports_path.open("wb") as reports, diagnostics_path.open("wb") as diagnostics:
        result = subprocess.run(command, env=environment, stdout=reports, stderr=diagnostics)
    elapsed = time.monotonic() - start
    if result.returncode:
        with diagnostics_path.open("rb") as diagnostics:
            diagnostics.seek(max(0, diagnostics_path.stat().st_size - 6000))
            raise AssertionError(
                f"{name} evaluator exited {result.returncode} after {elapsed:.1f} s\n"
                + diagnostics.read().decode(errors="replace")
            )

    # Count the entire stream. Attribute paths are structured names.
    chosen = {path: job for job, path in selectors.items()}
    saw_deliberate_failure = False
    observations = {}
    names = set()
    systems = Counter()
    jobs = errors = 0
    with reports_path.open(encoding="utf-8") as reports:
        for line_number, line in enumerate(reports, 1):
            try:
                record = json.loads(line)
            except ValueError as error:
                raise AssertionError(f"malformed report on line {line_number}") from error
            assert isinstance(record, dict), line_number
            path = record.get("attrPath")
            assert isinstance(path, list) and path and all(isinstance(part, str) for part in path), record
            attribute = tuple(path)
            assert attribute not in names, f"duplicate report for {attribute!r}"
            names.add(attribute)
            has_derivation = "drvPath" in record
            has_error = "error" in record
            assert has_derivation != has_error, record
            if has_error:
                assert isinstance(record["error"], str) and record.get("fatal") is False, record
                errors += 1
                if attribute == deliberate_failure:
                    assert "pseudo-package" in record["error"], record
                    saw_deliberate_failure = True
                continue
            drv = record["drvPath"]
            assert isinstance(drv, str) and drv.startswith("/nix/store/") and drv.endswith(".drv"), record
            assert isinstance(record.get("system"), str), record
            outputs = record.get("outputs")
            assert isinstance(outputs, dict) and outputs, record
            assert all(
                value is None or isinstance(value, str) and value.startswith("/nix/store/")
                for value in outputs.values()
            ), record
            jobs += 1
            systems[record["system"]] += 1
            if attribute in chosen:
                observations[chosen[attribute]] = {
                    "drvPath": drv, "system": record["system"], "outputs": outputs,
                }

    # Compare JSONL record counts with the same producer's terminal summary.
    summaries = []
    with diagnostics_path.open(encoding="utf-8", errors="replace") as diagnostics:
        for line in diagnostics:
            match = re.fullmatch(r"eval-jobs: (\d+) jobs, (\d+) errors, .+\n?", line)
            if match:
                summaries.append(tuple(map(int, match.groups())))
    assert summaries == [(jobs, errors)], (name, summaries, jobs, errors)
    assert len(names) == jobs + errors, (name, jobs, errors)
    assert jobs > 70_000, f"{name}: expected the release matrix, got {jobs} jobs"
    assert saw_deliberate_failure, f"{name}: missing the deliberate Nixpkgs evaluation error"
    assert observations.keys() == oracle["jobs"].keys() == selectors.keys(), (name, observations, oracle)
    for job, expected in oracle["jobs"].items():
        assert observations[job] == expected, f"{name} {job}: Iets {observations[job]!r}, stock Nix {expected!r}"
    derivations = {job: observed["drvPath"] for job, observed in observations.items()}
    assert f".{revision['shortRev']}.drv" in derivations["tarball"], derivations
    print(json.dumps({
        "revision": revision["rev"],
        "elapsedSeconds": round(elapsed, 2),
        "maxRssKiB": int(maximum_rss.read_text().strip()),
        "jobs": jobs,
        "nonfatalDiagnostics": errors,
        "deliberateDiagnostic": list(deliberate_failure),
        "reports": len(names),
        "successfulSystems": dict(systems),
        "derivations": derivations,
        "stockNixOracle": oracle,
    }, sort_keys=True))
  '';
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name = "hydra-nixpkgs-release-matrix";

  nodes.evaluator = {
    virtualisation = {
      memorySize = 4096;
      cores = 2;
      additionalPaths = [
        pins.earlier.source
        pins.later.source
        iets
        runRelease
      ];
    };
    # Each evaluator reserves a demand-paged 4 GiB virtual stack.
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
  };

  testScript = ''
    import json
    import os
    from datetime import timedelta
    from pathlib import Path

    def evaluate(revision):
        observed = evaluator.succeed(
            f"${pkgs.python3}/bin/python ${runRelease} {revision}",
            timeout=timedelta(seconds=560),
        )
        summary = json.loads(observed)
        print(json.dumps(summary, sort_keys=True))
        return summary

    with subtest("Traverse the first-parent Nixpkgs release jobset"):
        earlier = evaluate("earlier")
        assert earlier["revision"] == "${pins.earlier.rev}", earlier

    with subtest("Traverse the next Nixpkgs release jobset"):
        later = evaluate("later")
        assert later["revision"] == "${pins.later.rev}", later

    with subtest("Compare selected derivations across adjacent sources"):
        previous = earlier["derivations"]
        current = later["derivations"]
        assert previous["tarball"] != current["tarball"], (previous, current)
        assert previous["ivm"] != current["ivm"], (previous, current)
        for job in ("hello", "coreutils"):
            assert previous[job] == current[job], (job, previous, current)

    output = Path(os.environ["out"])
    output.mkdir(exist_ok=True)
    (output / "summary.json").write_text(json.dumps(
        {"earlier": earlier, "later": later}, indent=2, sort_keys=True
    ) + "\n")
  '';
}
