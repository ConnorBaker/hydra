import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Evaluation across hosts" =>

Commands for {ref "check-jobset-commands"}[admission checks] and {ref "check-comparison-commands"}[provider comparisons].

# A scheduled web submission
%%%
tag := "scheduled-web-checks"
%%%

`scheduled-jobset` submits the Perl form against a gateway/scheduler/SQLite/worker guest and a separate managed `iets` guest, with a blocked sibling holding discovery open. In independent-slot mode, hiding the export yields HTTP 404 with both grants charged and no build launch; once available, the same grant imports and builds before seal. In `scheduled-jobset-shared-slot`, realization waits until evaluation joins and releases the slot. `scheduled-jobset-release` verifies the same ordering on `hello.x86_64-linux` (778-path closure). `scheduled-jobset-repair` verifies startup export repair across evaluator API restarts without mutating journal, citation, or grants.

## Observing a release job without a gate
%%%
tag := "scheduled-release-live"
%%%

`scheduled-jobset-release-live` runs Nixpkgs `cb426f0cdcff` (`hello.x86_64-linux` plus unselected Haskell set) with three recurring scheduler loops and no test gates. Both trials built `hello`, matched all 8,204 ordered report digests between producer and controller, observed worker join before journal seal, and released both grants. Single-transfer staging served 778 distinct GETs (down from 1,542).

# Competing destinations across hosts
%%%
tag := "scheduled-host-competition"
%%%

`scheduled-jobset-competition` runs two jobsets across two evaluator/worker guests with opposite preferences. `DurableQueue.lean --highs` verifies HiGHS selects 2, 4, and 8 requests (versus 1, 3, and 6 for first fit) on 3, 7, and 14 offers. Stopped-builder checks confirm evaluator paths survive while worker observations disappear.

# Observing continuous scheduling
%%%
tag := "scheduled-live-comparison"
%%%

`scheduled-evaluator-comparison` compares Iets and `nix-eval-jobs` across two revisions on isolated guests (gated post-seal, lease-held overlap, and live 50 ms polling). Both match derivations, systems, and outputs by segmented name, reject tampered input sizes, and preserve refusal/grant history on replay.

# Transferring scheduled work between hosts
%%%
tag := "scheduled-cross-host-checks"
%%%

Cross-host comparisons pair a controller/builder guest with an evaluator/cache guest and two input-replica guests across two revisions (one floating CA output, one static). Gated cuts verify HTTP 303 registration persistence across disconnect/restart/replay, cold-store staging, `reportedPath` vs. `outputPath` rules, HiGHS substitution, producer reboot recovery (`scheduled-jobset-comparison-producer-recovery`), and shared-slot serialization.

## Observing live cross-host scheduling
%%%
tag := "scheduled-paired-live"
%%%

`scheduled-jobset-comparison-live` runs three independent 50 ms loops across both providers without leases or FIFOs. Reservations overlapped in all four provider/revision pairs, all eight builds recorded `builderOrder = after-seal`, and offline receivers verified closures after worker shutdown.

### Compare queue wake policies
%%%
tag := "scheduled-wake-policies"
%%%

`scheduled-jobset-comparison-wake` compares polling against file hints across dropped replies, gateway restart, and controller VM crash/reboot. Both policies recovered pending grant `(1, 0, 17)`, completed both revisions, returned 404 on crossed epoch/invocation requests, and matched closures offline.

## Receiving the selected closures
%%%
tag := "scheduled-receiver-checks"
%%%

With evaluators stopped and cold receivers configured without substituters, `--receive-named` rejects untrusted caches and swapped worker references. Offline `--observe-received` and `--recheck-received` verify hashes, sizes, and direct references, refuse altered dependencies or dropped roots without restoring links, and preserve sibling closures through GC.

## Publishing selected outputs through niks3
%%%
tag := "scheduled-niks3-checks"
%%%

`scheduled-jobset-comparison-niks3` validates `--issue-named`, `--resume-named`, `--serve-named-receiver`, `--deliver-named`, `--check-named-delivery`, and `--reconcile-named` against niks3 (PostgreSQL + RustFS). Checks cover segmented-name isolation, export failure recovery, blocked confirmation writes, gRPC size limits (status 8), damaged dependencies (status 14), cross-history rejection, timer recovery, and historical Perl reads through worker replacement.

## Compare direct delivery with the same four cached selections
%%%
tag := "scheduled-direct-checks"
%%%

`scheduled-jobset-comparison-delivery` compares direct authenticated delivery against cached niks3 delivery for the same four selected closures. Both retained matching paths, NAR identities, and references independently through offline GC and root-loss checks (392.32 s on x86-64 Linux).

# Checking shard recovery
%%%
tag := "check-shard-recovery"
%%%

`evaluation-shards` and `sharded-jobset-gateway` verify static sharding, open-page citation recovery, explicit replacement across independent protected journals, sealed replay after reboot, and refusal of omitted producers or incompatible reports.
