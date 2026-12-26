import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Evaluation, realization, and transfer" =>

# Two evaluators on the same snapshots
%%%
tag := "evaluator-comparison-check"
%%%

`nix build --no-link -L .#checks.x86_64-linux.evaluator-comparison` runs pinned `iets eval-jobs` and `nix-eval-jobs` in both orders across two immutable revisions sharing a fresh store (`--no-instantiate`, no caching/substitution/IFD). It compares systems, derivations, output maps, and diagnostic metadata, emitting `evaluator-sample` JSON with monotonic milestones (`firstReportNs`, `firstKnownOutNs`, `selectedDevNs`, `elapsedNs`, `localSealNs`) and `waitedChildTicks`.

# Starting work from an open producer
%%%
tag := "check-open-producer"
%%%

* *Gateway & daemon store.* `iets-evaluator` realizes `out` through the {bpref "single-job-controller"}[one-shot controller] before releasing the next report; separate-store handoff stages derivations before evaluation resumes.
* *Sharded gateway.* `sharded-inventory-gateway` verifies `mixed`, `protected`, and direct profile checks, rejecting unsettled audits, range reassignment, and offline evaluators.
* *Generated derivation.* `iets-evaluator` (`--generated-derivation`) checks nested `out`/`dev` realization and {bpref "nix-exact-publication-selection"}[exact selection receipts] across cold destination stores.
* *Cache vs. registration.* `lean-denotation` distinguishes daemon registration from store validity, Iets IR reuse, and raw file readability.

# Managed evaluator retries and PostgreSQL recovery
%%%
tag := "managed-iets-postgres-check"
%%%

`managed-iets-retry` verifies {bpref "managed-replacement-settlement"}[retry] transfers charges from assignment 0 to 1, blocks cancellation while a detached descendant remains in the cgroup, and requires the matching join archive. `managed-iets-postgres` replays open reports and reads the original join after listener replacement.

## Recover an open report after evaluator host loss
%%%
tag := "managed-iets-postgres-loss-check"
%%%

`nix build -L --no-link .#hydraJobs.nixosTests.managed-iets-postgres-loss.x86_64-linux` forces the evaluator VM off after report zero of `89/1`, starts a cold listener against the surviving PostgreSQL journal, replays the exact open report without relaunch, and verifies the signed derivation closure offline.

# Building an existing derivation with Iets
%%%
tag := "iets-grpc-direct-check"
%%%

`iets-grpc-direct` runs pinned Iets `plumbing build` over native gRPC with substitution and daemon access disabled, verifying `AddMultipleToStore`/`BuildDerivation` without `FetchNars`, then `--fetch-to` via `FetchNars` without rebuilding. `tribuchet-realization` supplies the external-builder comparison in {ref "distribution-study"}[component studies].
