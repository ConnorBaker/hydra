import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Placement, admission and dispatch recovery" =>

Bounded reconciliation (`lean-tests/control/denotation.lean`) checks injected discovery, in-memory grants, and caller-supplied work/evidence predicates: zero concurrency fails, failed or empty discovery performs zero lookups, failed work stays pending, replaced grants return stale, replacement grants commit with accepted evidence, and terminal generations never start work.

:::table +header
* * Decision
  * Verification section
* * Can the grant survive a retry?
  * {ref "check-grant-retry"}[Grant, journal loss, and delivery]
* * Which demand counts?
  * {ref "check-load"}[CPU/memory forecasts and partial recordings]
* * Is the proposal feasible?
  * {ref "check-planner"}[Standalone gRPC planner] and {ref "check-measurement"}[live cost comparison]
* * What is missing from each store?
  * {ref "worker-locality-checks"}[Worker locality and prerequisites]
* * How are builds supervised?
  * {ref "check-worker-recovery"}[Worker recovery], {ref "check-managed-settlement"}[managed settlement], and {ref "check-cpu-arbitration"}[CPU arbitration]
:::

# Atomic reservation and grant
%%%
tag := "check-grant-retry"
%%%

:::table +header
* * Fixture / Command
  * Injected fault
  * Checked invariant
  * Open assumptions
* * `grant-retry` / `ReservationGrant`
  * Lost grant reply; competing replacement; withdrawal before/after grant
  * Exact retry recovers original receipt; replacement fences old claimant; capacity bounds held slots
  * Single protected history; physical launch quiescence separate
* * Worker binding & staging
  * Route mismatch; missing derivation path; cache unavailable
  * Rejects foreign ledger/scope; pins staged inputs before claim consumption
  * Trusted Nix store and immutable inputs
* * Retention across GC
  * `nix-store --gc` while bound; dropped leaf bytes
  * Registered root keeps transitive closure intact; verify catches missing leaf
  * External lock exclusion during handoff
:::

## Lose the evaluator journal with a slot held
%%%
tag := "check-routed-journal-loss"
%%%

Deleting or replacing the evaluator journal while a slot is held must not silently rearm Start or free capacity without verified quiescence. Recovery requires authenticated journal identity matching the planned authority and whole-attempt drain evidence before releasing the hold.

## Compare delivery routes for the same order
%%%
tag := "check-delivery-routes"
%%%

:::table +header
* * Fixture / Route
  * Injected fault
  * Checked invariant
  * Open assumptions
* * Direct / named sender delivery
  * Lost sender ack; receiver restart after install; duplicate order
  * Exact retry replays original binding; probe returns `.need` only on miss; released markers refuse reinstallation
  * Authenticated order export and continuous receiver history
* * Partial publication recovery
  * Interrupted transfer before final ack
  * Receiver accepts only complete verified closures; retries preserve prior confirmation
  * Retention through subsequent consumer use
:::

## Check the direct delivery channel
%%%
tag := "check-delivery-channel"
%%%

Verifies the direct authenticated sender–receiver channel for a single output binding, rejecting mismatched scope, foreign order identity, or tampered closure metadata before acknowledging installation.

# Measurements behind a placement decision
%%%
tag := "check-load"
%%%

:::table +header
* * Fixture
  * Injected fault
  * Checked invariant
  * Open assumptions
* * Managed-build sample attribution
  * Unrelated process noise; missing exit sample
  * Samples bind to exact execution occurrence; missing readings remain unknown (not zero)
  * Exclusive cgroup/PID visibility
* * Partial recording forecast
  * Truncated tail; clock skew; overlapping windows
  * Settled CPU bounds account for gaps via interval brackets; stale forecasts rejected
  * Monotonic clock within sampling host
* * Replanning with charged assignments
  * Active grant still holding resources during replan
  * Held charges subtracted from headroom before admitting new proposals
  * Complete authority snapshot
:::

# Standalone gRPC placement
%%%
tag := "check-planner"
%%%

:::table +header
* * Fixture
  * Injected fault
  * Checked invariant
  * Open assumptions
* * Reference planner vs HiGHS
  * Oversized reply; receive limit hit; invalid solver proposal
  * Client validates every proposed plan against snapshot offers and limits before acceptance
  * Solver optimality not required for safety
* * Queue reads & snapshot upload
  * Truncated page; out-of-order append; expired idle upload
  * Keyset cursor bounds revisit (`2m` pages); upload finish requires every declared request
  * Listener memory bounds
:::

## Return capacity around a page visit
%%%
tag := "scheduler-capacity-on-visit"
%%%

Returning idle capacity around a bounded queue page visit preserves held assignments and allows subsequent visits to resume strictly from the committed keyset cursor without dropping waiting generations.

## Compare planned costs with live measurements
%%%
tag := "check-measurement"
%%%

Compares HiGHS/reference planned CPU and memory allocations against live telemetry samples for the exact same execution occurrences, checking headroom conservation and surfacing unattributed overhead rather than silently rounding missing readings to zero.

# Comparing worker stores
%%%
tag := "worker-locality-checks"
%%%

:::table +header
* * Fixture
  * Injected fault
  * Checked invariant
  * Open assumptions
* * Cold store & shared prerequisites
  * Empty destination cache; shared leaf across two offers
  * Shared inputs counted once per destination store; missing paths reported accurately
  * Snapshot metadata matches actual daemon store
* * Source & destination verification
  * Substituted path with altered NAR hash or dropped edge
  * Direct-reference and verify checks reject tampered closures
  * Trusted signing key and cooperative GC lock
:::

# Worker admission after controller replacement
%%%
tag := "check-worker-recovery"
%%%

:::table +header
* * Fixture
  * Injected fault
  * Checked invariant
  * Open assumptions
* * Launch / retirement restart
  * Controller crash after Bind, after claim, and before settlement reply
  * Replacement recovers durable claim; never rearms Start after active/retired claim; releases only on confirmed quiescence
  * Exclusive supervisor handle and subreaped group exit
:::

## Alternate service across held pages
%%%
tag := "check-paired-held-visits"
%%%

Alternating admission and realization sweeps across bounded held pages preserves progress when each sweep advances its own cursor, retries after lost replies, and rechecks grant authority before issuing worker commands.

# Managed settlement
%%%
tag := "check-managed-settlement"
%%%

Verifies that managed local Nix execution persists immutable version-2 terminal records only after whole-group exit, reconciles unsettled failures solely under `terminalJoinedFailure` policy, and holds capacity until confirmed quiescence matches the exact dispatch, occurrence, and epoch.

# CPU arbitration
%%%
tag := "check-cpu-arbitration"
%%%

Verifies pause/resume arbitration and watchdog bounds against registered managed executions: suspended intervals are accounted for in telemetry, lease ownership stays single-use across recovery, and unpinned or wrong-origin commands are rejected. Store-lock delays experienced by peer builds remain an external scheduling effect.

# Native publication providers
%%%
tag := "check-native-publication-providers"
%%%

:::table +header
* * Fixture
  * Injected fault
  * Checked invariant
  * Open assumptions
* * Multi-provider publication
  * Competing release; missing root at destination; delayed write
  * Joint coherent observation required for multi-root publication; released marker blocks reinstall
  * Single lock identity per receiving registry
:::

# Native publication handoff
%%%
tag := "check-native-publication-handoff"
%%%

Verifies atomic handoff from provisional worker root to durable receiving registry pin: releasing the worker handle succeeds only after the receiving reference is verified active under lock, leaving both roots intact on interruption and allowing safe idempotent retry.
