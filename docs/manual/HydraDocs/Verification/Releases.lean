import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Consecutive Nixpkgs revisions" =>

`nix build -L --no-link .#checks.x86_64-linux.nixpkgs-release-journal` imports `pkgs/top-level/release.nix` on two guests from two consecutive fixed-output commits on `release-26.11`.

:::table +header
* * Check
  * Injected fault / variation
  * Checked invariant
  * Open assumptions
* * Preview & binding parity
  * Cross invocation, executable, arguments, or tarball preview against stock `nix-instantiate --eval`
  * Rejected before journal/registry creation; `hello.x86_64-linux`, `coreutils.x86_64-linux`, and `tarball` match once each by segmented name and output map
  * Trusted installed policy, fixed-output sources, and evaluation tools
* * Listener restart & standing recheck
  * Restart `hydra-lean-evaluator`; query with wrong authority; reverse preview rows
  * Recovers original receipts and seals; wrong authority rejected; reversed preview preserves original ordinals
  * Single unforked SQLite history
* * Signed cache transfer & joint assembly
  * Remove public key; swap earlier receipt; alter rank, epoch, or NAR size; drop referenced row
  * All tampered copies rejected; valid copy passes `verify-copy` and runs greeting after cache shutdown; ranked result selects only the later revision
  * Driver supplies release inputs, signing key, and quiescent receiving interval
* * Scheduled Nixpkgs UI (`nix run .#hydra-nixpkgs-release`)
  * Submit earlier and later jobsets on port 3002; check with `--check`
  * Both bounded runs return 8 reports and complete the same 7 selected outputs; changed tarball creates no realization entry
  * Outputs pre-cached in fixture
:::

# Compare two evaluators on the pinned releases
%%%
tag := "full-release-streams"
%%%

Compares Iets and `nix-eval-jobs` full release streams on consecutive Nixpkgs pins in both execution orders, verifying report-file growth ordering, per-job derivation/output agreement, and surfacing memory/timing overhead without assuming complete coverage of unconfigured names.

:::table +header
* * Fixture
  * Scope
  * Result / Invariant
  * Limits
* * Release build pilot & matrix
  * Vary release input, worker budget, and source warmup
  * Realized outputs match stock declarations; capacity budget respected across two settings
  * Bounded job subset
* * {ref "release-cache-matrix"}[Source page residency]
  * Measure guest page cache residency across cold/warm runs
  * Reports residency and timing deltas per configuration
  * Advisory measurement, not a correctness proof
:::

# Measure source page residency in a guest
%%%
tag := "release-cache-matrix"
%%%

Measures cold vs warm source page residency inside an isolated NixOS guest across consecutive pinned Nixpkgs revisions to inform evaluator memory sizing and scheduling budgets.
