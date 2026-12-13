import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Consecutive Nixpkgs revisions" =>

The two-guest `nixpkgs-release-journal` test imports `pkgs/top-level/release.nix` from two fixed-output sources on `release-26.11`. The later Git commit is a direct first-parent successor. [Earlier revision](https://github.com/NixOS/nixpkgs/commit/cb426f0cdcffaae95cf5c64330371880c16b0243) [Later revision and first parent](https://github.com/NixOS/nixpkgs/commit/c8885d2a398f53541d10ffc942829889bb43c941)

On each revision the driver runs pinned Iets followed by pinned `nix-eval-jobs` with `--no-instantiate` and the same release arguments. Each must report exactly `hello.x86_64-linux`, `coreutils.x86_64-linux` and `tarball`, once each with no error reports. The driver checks the system and compares derivation paths and all named output paths by segmented name.

Only Iets runs again to register the derivations and journal the reports. The driver checks the same fields in the SQLite rows. A controller reads the names, derivations and output mappings over native Lean gRPC. The test checks distinct source bindings, unchanged package derivations, revision-sensitive tarball derivations and recovery of both revisions' receipts after a service restart.

After restart, a fresh reader feeds the later successful seal into the {bpref "standing-evaluation-snapshot-plan"}[standing policy] first. The two accepted rechecks are discharged, and the exact request for the earlier revision remains outstanding. Reading the earlier successful seal discharges that request. The fixture supplies the accepted requests and controls the order of report observations.

# Traverse the unfiltered release

The opt-in `nixpkgs-release-matrix` VM runs pinned Iets on the unfiltered release expression at both revisions, with the package systems argument set to x86-64 Linux. Upstream bootstrapping and cross jobs remain in that expression. The recorded run produced 79,331 derivation reports and 4,408 nonfatal diagnostics per revision, with unique attribute paths and totals matching the producer's summary. The traversal uses `--no-instantiate` and disables import from derivation.

An independent stock Nix evaluation compares the derivation path, system, and named output paths for `hello`, `coreutils`, `ivm`, and `tarball` on both revisions. It also confirms that the deliberate upstream attribute fails. The selected comparisons passed in a focused VM run. The `ivm` and tarball derivations change across the revisions while `hello` and `coreutils` remain stable. Coverage of the intended job names and general agreement with stock Nix remain open.

# Comparing the full streams
%%%
tag := "full-release-streams"
%%%

To compare both pinned revisions on x86-64 Linux, choose a new results directory and run

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-compare-releases -- --output _out/release-trial
```

For each revision the driver runs Iets, `nix-eval-jobs`, `nix-eval-jobs` and Iets in sequence with `--no-instantiate`. Use `--release earlier` or `--release later` for one revision. Each invocation uses fresh configuration and cache directories. The host store and page cache are shared.

The defaults are `--workers 4 --max-memory-size 1280 --timeout 960`. Iets uses the memory setting as a worker restart threshold. `nix-eval-jobs` also enforces a combined worker budget. Allow additional memory for evaluation and comparison and several hundred MiB of disk for the raw reports.

Eight invocations can take over two hours. GNU `timeout` applies the deadline to each invocation and allows up to ten seconds for termination. The driver kills remaining process group members when the wrapper exits. It assumes the provider joins its report writers and keeps them in that group.

Inspect `results.json` for the comparison exit code per revision. Command-line errors can exit before writing that file. Each run keeps `reports.jsonl`, `stderr` and `status.json` with the command, exit status, elapsed seconds and available GNU time measurements. Maximum resident size is not an aggregate peak across workers. Under each revision, `comparison/summary.json` covers all six pairs of runs and `comparison/differences.jsonl` points to individual discrepancies.

For each revision, comparison exit 0 requires complete streams with matching segmented names, systems, job or diagnostic status, derivation paths and named outputs including nulls. The comparison checks diagnostic severity and records wording and warning differences separately. It ignores report order for equality.

Each complete stream must include the four positive controls above and the deliberate nonfatal diagnostic. Duplicate names, invalid reports or a mismatch give exit 1. An incomplete comparison without such a failure gives exit 2. A name missing from a timed-out stream remains unobserved. Agreement alone cannot certify coverage.

The `evaluator-comparison` check exercises the driver on small expressions in `ReleaseComparison.py`. It replaces a known output path with a null value and interrupts a report stream. A surviving writer would prevent the next invocation from acquiring its file lock.

## Read the comparison results and limits

For each revision, all six serial comparisons agreed on jobs and diagnostic status. The four runs also shared the same set of 18 distinct warning lines on standard error. The two `nix-eval-jobs` runs varied in how they attached those warnings to reports. On `cb426f0cdcff` they attached 39 warnings to 29 reports and 33 to 25, with differences at five names. On `c8885d2a398f` they attached 35 warnings to 26 reports and 33 to 25, with differences at three names.

An earlier experiment ran both pinned executables directly on Linux. It used the unfiltered release matrix arguments with `--workers 4 --max-memory-size 1280`, separate cache directories and a 960 second deadline. The processes ran concurrently. Measuring relative speed requires controlled runs in both orders.

On each revision each provider returned 83,739 distinct segmented names. Only three names appeared at the same position in both streams. Matching by name gave the same system, derivation path and named output mapping for all 79,331 jobs. All 134,005 named output entries had known paths. They referred to 119,411 distinct paths. The reports included 36 jobs for platforms other than x86-64 Linux. Both providers identified six changed derivation paths and seven changed output entries between revisions.

The remaining 4,408 names on each revision had nonfatal diagnostics from both providers. All full error messages differed. For each pair, the first nonempty message following an `error:` prefix agreed after trimming whitespace. In addition, `nix-eval-jobs` attached 31 warnings to 24 reports. Iets emitted the same warning messages with the same multiplicities on standard error. That observation alone does not associate a warning with a particular job. A caller requiring this association needs a stronger provider contract.

The smaller budget gives a counterexample to treating a few successful checks as evidence of completeness. With `--workers 2 --max-memory-size 768`, both Iets runs completed. Both `nix-eval-jobs` runs hit the 480 second deadline. The earlier stream contained all four jobs checked with stock Nix but lacked 49 names present in the completed comparison. The later stream lacked 272. The positive observations can still support builds. An unreported name remains unknown.

These experiments did not independently certify discovery coverage, exercise nonempty aggregate membership, or realize the release. The paired scheduled tests separately exercise output paths first learned at build time.
