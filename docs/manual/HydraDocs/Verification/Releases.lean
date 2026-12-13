import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Consecutive Nixpkgs revisions" =>

`nixpkgs-release-journal` imports `pkgs/top-level/release.nix` on two guests from fixed-output sources on `release-26.11`, an [earlier commit](https://github.com/NixOS/nixpkgs/commit/cb426f0cdcffaae95cf5c64330371880c16b0243) and its [direct first-parent successor](https://github.com/NixOS/nixpkgs/commit/c8885d2a398f53541d10ffc942829889bb43c941).

1. Per revision, run pinned Iets then `nix-eval-jobs` with identical arguments and `--no-instantiate`. Require exactly `hello.x86_64-linux`, `coreutils.x86_64-linux` and `tarball` once each without errors. Check system and compare derivation and all output paths by segmented name.
2. Rerun only Iets for registration and journaling. Check those fields in SQLite. A controller reads names, derivations and outputs over native Lean gRPC. Source bindings differ, package derivations match and tarball derivations change.
3. Restart the service and recover both revisions' receipts. A fresh reader presents the later successful seal to the {bpref "standing-evaluation-snapshot-plan"}[standing policy]. Both accepted rechecks clear. Only the earlier revision's exact request remains until its successful seal arrives. The fixture controls accepted requests and observation order.
4. For each recovered binding select `hello.x86_64-linux` and compare its derivation and `out` path with an independent stock Nix evaluation. The evaluator guest has the build inputs. Require the first output to be absent before a local sandboxed build with substitution disabled. Both revisions select the same derivation. Use `--rebuild` on the second to check reproducibility.
5. Copy each result through a signed HTTP cache into a separate empty controller store. Require verification to fail without the public key. Stop the cache and verify a trusted signature on every path and compare the contents with the expected closure by path, NAR hash, size and references. Run the greeting inside each receiving root.

Run `nix build -L --no-link .#checks.x86_64-linux.nixpkgs-release-journal`. The driver hands the journal selection to Nix and supplies the verification key. Automatic scheduling, publication authority and long-term retention remain separate obligations.

# Traverse the unfiltered release

The opt-in `nixpkgs-release-matrix` VM runs pinned Iets with `--no-instantiate` and import from derivation disabled. The x86-64 Linux package systems argument retains upstream bootstrap and cross jobs.

* Each revision yielded 79,331 derivations and 4,408 nonfatal diagnostics with unique attribute paths and totals matching the producer summary.
* Stock Nix matched system, derivation and named output paths for four jobs per revision. `hello` and `coreutils` stayed stable. `ivm` and `tarball` changed derivations. The deliberate upstream failure reproduced. Intended name coverage and general agreement remain open.

# Comparing the full streams
%%%
tag := "full-release-streams"
%%%

Use a new results directory on x86-64 Linux.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-compare-releases -- --output _out/release-trial
```

* Order. Per revision, run Iets, `nix-eval-jobs`, `nix-eval-jobs`, Iets serially with `--no-instantiate`. `--release earlier` or `--release later` selects one revision. Each run has fresh configuration and cache directories but shares host store and page cache.
* Defaults. `--workers 4 --max-memory-size 1280 --timeout 960`. Iets uses a worker restart threshold. `nix-eval-jobs` also limits combined worker memory. Allow extra memory for evaluation and comparison and several hundred MiB for reports.
* Deadline. Eight runs can exceed two hours. GNU `timeout` allows ten additional seconds per invocation for termination. The driver kills remaining process group members on wrapper exit. Providers must keep writers in that group and join them.

:::table +header
* * Evidence
  * Contents
* * `results.json`
  * Comparison exit per revision. CLI errors can precede file creation.
* * `reports.jsonl`, `stderr`, `status.json`
  * Per-run streams, command, status, elapsed seconds and available GNU time measurements. Maximum resident size cannot establish the combined worker peak.
* * `comparison/summary.json`
  * All six pairs per revision
* * `comparison/differences.jsonl`
  * Individual discrepancies
:::

:::table +header
* * Exit
  * Condition per revision
* * 0
  * Complete streams agree by segmented name on system, job or diagnostic status, severity, derivation path and named outputs including nulls. Each includes all four positive controls and the deliberate nonfatal diagnostic.
* * 1
  * Duplicate name, invalid report or mismatch
* * 2
  * Incomplete without a detected failure. Missing names after timeout remain unobserved.
:::

Order is immaterial. Wording and warning differences are recorded separately. `evaluator-comparison` uses `ReleaseComparison.py` on small expressions to substitute null for a known path and interrupt a stream. A surviving writer would block the next invocation's file lock.

## Read the comparison results and limits

All six serial comparisons per revision agreed on jobs and diagnostic status. All four runs shared 18 distinct stderr warning lines. Warning attachments varied between `nix-eval-jobs` runs.

:::table +header
* * Revision
  * Warnings attached / reports affected
  * Names differing
* * `cb426f0cdcff`
  * 39 / 29 then 33 / 25
  * Five
* * `c8885d2a398f`
  * 35 / 26 then 33 / 25
  * Three
:::

An earlier Linux experiment ran both pins concurrently with unfiltered matrix arguments, `--workers 4 --max-memory-size 1280`, separate caches and a 960 second deadline. Relative speed requires controlled runs in both orders.

* Each provider returned 83,739 distinct segmented names per revision. Only three positions matched. All 79,331 jobs agreed by name on system, derivation and output mapping, including 36 jobs targeting other platforms. All 134,005 output entries had known paths spanning 119,411 distinct paths. Both found six derivation and seven output changes across revisions.
* Both reported 4,408 nonfatal diagnostics per revision. All full messages differed. The first nonempty message after `error:` agreed after whitespace trimming. `nix-eval-jobs` attached 31 warnings to 24 reports. Iets stderr matched messages and multiplicities. Job attribution requires a stronger contract.
* At `--workers 2 --max-memory-size 768`, Iets completed twice. Both `nix-eval-jobs` runs timed out at 480 seconds. The earlier stream included all four stock Nix controls yet lacked 49 names. The later lacked 272. Positive reports can support builds while missing names remain unknown.

Agreement leaves discovery coverage uncertified. These runs exercised neither nonempty aggregate membership nor release realization. Paired scheduled tests cover paths first learned at build time.
