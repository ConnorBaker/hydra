import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Placement, admission and dispatch recovery" =>

Bounded reconciliation (`lean-tests/control/denotation.lean`) checks zero-concurrency failure, empty-discovery silence, failed-work pending preservation, stale replacement rejection, and terminal-generation invariance.

# Atomic reservation and grant
%%%
tag := "check-grant-retry"
%%%

`grant-retry` / `ReservationGrant` verifies exact retry recovery after lost grant replies, replacement fencing, capacity bounds, staging pin checks, and GC retention under external locks.

## Lose the evaluator journal with a slot held
%%%
tag := "check-routed-journal-loss"
%%%

Deleting or replacing the evaluator journal while a slot is held never rearms Start or frees capacity without verified journal identity and whole-attempt drain evidence.

## Compare delivery routes for the same order
%%%
tag := "check-delivery-routes"
%%%

Direct and named sender delivery replay exact bindings on retry, return `.need` only on cache miss, refuse reinstallation after release, and accept only complete verified closures.

## Check the direct delivery channel
%%%
tag := "check-delivery-channel"
%%%

Verifies the direct authenticated sender–receiver channel for a single output binding, rejecting mismatched scope, foreign order identity, or tampered closure metadata.

# Measurements behind a placement decision
%%%
tag := "check-load"
%%%

Managed-build sample attribution binds samples to exact occurrences (leaving missing readings unknown, not zero), accounts for recording gaps via interval brackets, rejects stale forecasts, and subtracts held charges before admitting new proposals.

# Standalone gRPC placement
%%%
tag := "check-planner"
%%%

Reference planner and HiGHS checks enforce reply limits, validate every proposed plan against snapshot offers and limits, bound queue keyset revisit (`2m` pages), and require complete declared requests on upload finish.

## Compare planned costs with live measurements
%%%
tag := "check-measurement"
%%%

Compares HiGHS/reference planned CPU and memory allocations against live telemetry samples for matching execution occurrences, preserving missing readings as unknown.

# Comparing worker stores
%%%
tag := "worker-locality-checks"
%%%

Cold-store and shared-prerequisite checks count shared inputs once per destination store and reject altered NAR hashes or dropped direct-reference edges.

# Worker admission after controller replacement
%%%
tag := "check-worker-recovery"
%%%

Verifies replacement recovers durable claims without rearming Start and releases holds only on confirmed whole-attempt quiescence.

# Managed settlement
%%%
tag := "check-managed-settlement"
%%%

Verifies immutable version-2 terminal records persist only after whole-group exit, reconciling unsettled failures solely under `terminalJoinedFailure` policy.

# CPU arbitration
%%%
tag := "check-cpu-arbitration"
%%%

Verifies pause/resume arbitration and watchdog bounds against registered managed executions, keeping lease ownership single-use across recovery.

# Native publication providers
%%%
tag := "check-native-publication-providers"
%%%

Requires joint coherent observation for multi-root publication and refuses reinstall after a released marker.

# Native publication handoff
%%%
tag := "check-native-publication-handoff"
%%%

Verifies atomic handoff from provisional worker root to durable receiving registry pin, leaving both roots intact on interruption for idempotent retry.
