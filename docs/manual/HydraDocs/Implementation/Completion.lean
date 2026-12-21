import HydraCompletionPostgres.Store
import HydraCompletionLaws.RecoverableRows
import HydraCompletionLaws.PromotionRoute
import HydraCompletionPostgres.Reserved
import HydraCompletionPostgres.ResourceReserved
import HydraCompletionPostgresLaws.Store
import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.Store
import HydraCompletionSQLite.Evidence
import HydraAdmissionSQLite.SharedRealization
import HydraAuthority.CompletionJournal
import HydraCompletionLaws.Execution.Persistence
import VersoBlueprint
import VersoManual
import HydraCompletionSQLiteLaws.Store

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Grants and completion" =>

A grant receipt records a decision. In reservation modes, capacity remains charged until settlement.

:::table +header
* * Operation
  * Implementation
  * Limit
* * Resolve
  * {bpref "sql-completion-adapters"}[PostgreSQL guard]
  * No grant replay
* * Retry a grant
  * {bpref "sql-completion-adapters"}[PostgreSQL] or {bpref "sql-completion-adapters"}[SQLite]
  * Exact operation
* * Change writer
  * {bpref "sqlite-promotion-route-refinement"}[SQLite] or {bpref "postgres-route-authority"}[PostgreSQL] route ledger
  * External fencing and replication
* * Charge work
  * {bpref "sql-completion-adapters"}[Unit pool] or named limits in {bpref "postgres-named-capacity-ledger"}[SQLite or PostgreSQL]
  * Holds survive resolution
* * Record evidence
  * {bpref "shared-evidenced-realization-lease"}[SQLite] or {bpref "web-native-worker-realization"}[managed PostgreSQL] pool
  * Caller retains evidence
:::

# SQL completion adapters
%%%
tag := "sql-completion-adapter"
%%%

Both engines implement basic and recoverable {ref "completion-interfaces"}[stores] with separate schemas per mode. The {ref "check-grant-retry"}[replay checks] cover specific histories. Concurrent calls and failures remain part of {bpref "sql-completion-refinement"}[SQL refinement].

Under `packages/storage/completion/`, `api/` defines the contract, `core/` coordinates promotion handoff, and `laws/` contains the history models. `implementations/sqlite/` and `implementations/postgres/` implement the contract independently. They share row decoding in `implementations/sql/`. The PostgreSQL client proofs live in `implementations/postgres-laws/`. Deployments that select a route ledger at runtime use `implementations/routing/`.

:::group "sql-backend"
SQL completion
:::

:::definition "sql-completion-adapters" (parent := "sql-backend") (uses := "completion-store-interface, guarded-completion-store, recoverable-completion-store, unit-reserved-completion-store, atomic-reservation-and-grant, grant-proposal-journal-interface") (lean := "Hydra.Completion.Postgres.openStore, Hydra.Completion.SQLite.openStore, Hydra.Completion.Postgres.openGuardedStore, Hydra.Completion.Postgres.openRecoverableStore, Hydra.Completion.SQLite.openRecoverableStore, Hydra.Completion.ReservedPostgres.openStore, Hydra.Completion.ReservedSQLite.openStore")
SQLite and PostgreSQL both classify resolution under serialization (PostgreSQL row locks; SQLite write transactions) across basic, guarded, recoverable, unit-reserved, and caller-proposal modes:

* *Guarded and recoverable stores.* `openGuardedStore` locks one assignment and completion row and returns receipts after confirmed commit. `openRecoverableStore` serializes grants and resolutions per generation (SQLite enforces 16 KiB UTF-8 descriptors and rollback-journal synchronization, rolling back on suppressed updates or readback mismatches).
* *Dispatch discovery.* `openDispatchDiscovery` lists distinct pending generation keys with recorded grants across a ledger or request; callers reread dispatch after discovery because replacement can intervene.
* *Unit-slot reserved grants.* `ReservedSQLite.openStore` and `ReservedPostgres.openStore` commit assignment and unit hold together in one lock, leaving capacity-refused operations fresh and returning exact replay receipts even at quota while keeping superseded and resolved holds visible until settlement.
* *Caller-side grant proposal journals.* `SQLiteGrantProposalJournal.openJournal` and `PostgresGrantProposalJournal.openJournal` bind claimant, expectation, and descriptor per generation and operation within a caller scope (16 KiB UTF-8 limits on scope/descriptor in PostgreSQL; `READ COMMITTED` on one protected writer) so restarted callers recover pending calls or settled receipts without duplicating operations.
:::

## Routing writes through promotion

:::theorem "sqlite-promotion-route-refinement" (parent := "authority-promotion") (uses := "fenced-route-refinement, authority-handoff-history, protected-authority-promotion-history") (lean := "Hydra.Completion.PromotionRoute.State.history_preserves, Hydra.Completion.PromotionRoute.coordinator_retry_after_handoff, Hydra.Completion.PromotionRoute.Decoded.sqlite_linearization, Hydra.Completion.PromotionRoute.SQLite.completed_retry")
Promotion route ledgers preserve journal watermarks, prior receipts, and nondecreasing epochs across reservations and installations:

* Reserving an exact request withdraws the scope’s route until installation, while exact retries recover the pending reservation or first published receipt without mutation.
* Even when the route service itself changes writers and closes an old epoch, a coordinator retrying a pending operation or lost installation reply recovers the first published receipt at the later authorized snapshot, and re-reading an unchanged active view triggers release while preserving historical receipts.
* Equal writer and epoch can mask different watermarks, receipt histories, or pending reservations (established by ablation counterexamples); dropping the pending pointer alone exposes the old writer across interrupted installations.
* For one retained SQLite file (`PromotionRoute.SQLite.openStore`), every finite history of decoded transactions linearizes to the sequential ledger’s replies and final snapshot across all scopes, provided clients share one locking domain, use faithful SQL effects and codecs, and have physical writer fencing and durable storage.
:::

:::proof "sqlite-promotion-route-refinement"
Start with empty tables or reopen the retained rows. An insert initializes both copies of the binding with no pending operation, retries check immutable columns, and the locked transaction checks counts and contents of each required companion write before emitting a post-commit completion marker.

Applying decoded comparison laws at the selected scope and inducting over committed transactions (ordered by commit or read snapshot, ignoring rollbacks and retaining lost-reply commits) preserves the initial binding, epoch, watermark bounds, and prior receipts. SQLite locking, the SQL interpreter, and durable recovery supply the physical premises.
:::

## Recovering a guarded decision or grant

:::theorem "sql-completion-refinement" (parent := "sql-backend") (uses := "sql-completion-adapters, persistence-contract, grant-receipt-replay, managed-worker-recovery, authority-handoff-history, current-dispatch-recovery") (lean := "Hydra.Persistence.Sql.basic_history, Hydra.Persistence.Sql.recoverable_history, Hydra.Completion.GrantRecovery.guarded_write_iff, Hydra.Completion.Journal.commit_refines")
For either SQL engine, every finite history of decoded transactions from empty (separately for basic and ordinary recoverable completion, including reads, dispatch queries, and lost-reply commits) linearizes to the sequential authority model while preserving strict reply-before-start precedence:

* *Basic and guarded callbacks.* Each basic store decodes exact observation, comparison, or absence tokens; guarded resolution requires matching pending generation, winner, claimant, and assignment without collateral changes, returning `alreadyCommitted` on exact retry after a lost reply while treating superseded grants as stale even for the same worker.
* *Post-close PostgreSQL recovery.* On a locally routed pool after a writer closes, dispatch reads and receipt lookups/replays select a newer epoch than the closed one, returning the current grant iff its slot is held and preserving recorded grants or rejections unchanged across restarts.
* *Committed completion journal.* Interpreting a committed append on the finite completion journal yields the modeled reply and state and preserves grant retries across extensions, whereas forgetting prior refusals reverses retry outcomes.
* *Assumptions and scope.* Linearization assumes unique keys, exact codecs, faithful SQL execution, atomic transactions without collateral writes, one protected writable authority (plus {bpref "database-failover-refinement"}[failover evidence] for replacement writers), and independent slot-hold accounting.
:::

:::proof "sql-completion-refinement"
PostgreSQL locks the generation row; SQLite checks eligibility under its writer lock. Using the read snapshot for missing rows or observations and the commit point for locked changes orders every answered call once (discarding rollbacks while retaining committed lost-reply operations).

In recoverable completion, joining the latest operation recovers its assignment, guarded updates and locked reads yield identical receipts and successors, and historical retries classify the original request without altering current dispatch. Inducting over decoded batches establishes agreement with the sequential model, terminal stability, and receipt preservation.
:::

## Reservation authority variants

### Prepared placement retirement & named capacities

:::definition "postgres-named-capacity-ledger" (parent := "sql-backend") (uses := "sql-completion-adapters, scoped-capacity-composition, atomic-reservation-and-grant, bounded-prepared-grant-progress") (lean := "Hydra.Completion.ReservedSQLite.Retirement.openStore, Hydra.Completion.ResourceReservedSQLite.openStore, Hydra.Completion.ResourceReservedPostgres.openWith")
Reservation authorities extend unit-slot completion with per-operation retirement and multi-resource named capacity vectors:

* *Prepared placement retirement.* `ReservedSQLite.Retirement.openStore` serializes retirement and comparison per key, allowing trusted callers to retire uncompared operations while preserving existing grant comparisons and blocking late ordinary grants with an insertion guard.
* *SQLite and PostgreSQL named capacities.* `ResourceReservedSQLite.openStore` and `ResourceReservedPostgres.openWith` bind a pool identity and ordered resource limits (nonnegative signed 64-bit quantities, 16 KiB UTF-8 descriptors), atomically checking and committing the full charge vector on grant while keeping holds through supersession and resolution until exact assignment release.
* *Open scope.* Worker activation, named queue integration, transaction refinement, and promotion of named-capacity histories remain separate obligations.
:::

:::theorem "postgres-named-grant-decision" (parent := "sql-backend") (uses := "postgres-named-capacity-ledger, grant-receipt") (lean := "Hydra.Completion.ResourceReservedPostgres.HeldPage.read_ok, Hydra.Completion.ResourceReservedPostgres.HeldPage.pages, Hydra.Completion.ResourceReservedPostgres.Decision.read_consistent, Hydra.Completion.ResourceReservedPostgres.Decision.granted")
Both read-only PostgreSQL projections observe physically held grants and grant decisions under the original ledger lineage, pool, limits, and mode:

* *Paginated held inventory.* `HeldPage` reads one page of physically held grants alongside the pool binding and ledger identity, ordering request IDs numerically and breaking ties by generation and operation text; concatenating consecutive pages under consistent snapshots gives a prefix of the ordered inventory, though independent statement snapshots can change between pages.
* *Grant decision lookup.* `Decision` reads a generation’s current authority, winning grant, and receipt for a supplied comparison in one statement; a granted receipt witnesses either the exact winning call with its own hold or a strictly earlier assignment (which may stay charged after the winner settles), while rejected or mismatched calls yield no hold.
* *Boundaries.* Ordinary and {bpref "managed-worker-recovery"}[managed pools] are checked separately; neither read conveys permission to launch, release, or publish, and gateways must independently bind registration histories to the ledger.
:::

## Evidence-bearing completion

:::definition "shared-evidenced-realization-lease" (parent := "jobset-web-implementation") (uses := "sql-completion-adapters, evidenced-completion-store, unit-reserved-completion-store, managed-worker-recovery") (lean := "Hydra.Completion.SQLiteEvidence.openStore, Hydra.Completion.ReservedSQLite.openEvidenceStore, Hydra.Controller.SharedRealization.openEvidenceSQLite, Hydra.Controller.SharedRealization.Pool.recoverCompleted")
Evidence-bearing SQLite adapters (`SQLiteEvidence.openStore`, `ReservedSQLite.openEvidenceStore`) commit an opaque terminal success reference alongside guarded resolution and optional unit capacity holds without releasing capacity on settlement, rejecting conflicting references on retry.

`SharedRealization.openEvidenceSQLite` binds matching grant and launch namespaces (checking the reservation ledger identity when opening the launch journal so a swapped file with the same pool name and capacity is refused) to yield one launch permission per held grant and enable replacement recovery via `Pool.recoverCompleted`. The {bpref "evidenced-terminal-history"}[history] fixes the success reference; later availability or retention requires separate evidence.
:::
