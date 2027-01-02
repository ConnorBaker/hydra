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
import HydraAuthority.PreparedPlacement
import HydraAuthorityLaws.Execution.GrantRecovery
import HydraCompletionLaws.Execution.ReservedEvidence
import HydraCompletionLaws.Execution.Persistence
import VersoBlueprint
import VersoManual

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
  * {bpref "sqlite-promotion-route-refinement"}[SQLite] or {bpref "promotion-route-authority"}[PostgreSQL] route ledger
  * External fencing and replication
* * Charge work
  * {bpref "sql-completion-adapters"}[Unit pool] or named limits in {bpref "postgres-named-capacity-ledger"}[SQLite or PostgreSQL]
  * Holds survive resolution
* * Record evidence
  * {bpref "sql-completion-adapters"}[SQLite] or {bpref "native-http-historical-publication"}[managed PostgreSQL] pool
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

:::definition "sql-completion-adapters" (parent := "sql-backend") (uses := "completion-store-interface, atomic-reservation-and-grant") (lean := "Hydra.Completion.Postgres.openStoreWith, Hydra.Completion.SQLite.openStore, Hydra.Completion.Postgres.openRecoverableWith, Hydra.Completion.Sql.dispatchBytes, Hydra.Completion.ResourceReservedPostgres.encodeDispatchDescriptorPg")
SQLite and PostgreSQL both classify resolution under serialization (PostgreSQL row locks; SQLite write transactions) across basic, guarded, recoverable, unit-reserved, and caller-proposal modes. The descriptor limit applies to its original UTF-8 bytes, before provider tags or hex encoding. A checked encoding does not confer current authority:

* *Guarded and recoverable stores.* PostgreSQL `openGuardedWith` locks one assignment and completion row. A fresh commit requires exactly one returned row with the requested key, assignment and decision, then transaction confirmation. `openRecoverableWith` serializes grants and resolutions per generation (SQLite enforces 16 KiB UTF-8 descriptors and rollback-journal synchronization, rolling back on suppressed updates or readback mismatches).
* *Dispatch discovery.* `openDispatchDiscoveryWith` lists distinct pending generation keys with recorded grants across a ledger or request; callers reread dispatch after discovery because replacement can intervene.
* *Unit-slot reserved grants.* `ReservedSQLite.openStore` and `ReservedPostgres.openWith` commit assignment and unit hold together in one transaction, leaving capacity-refused operations fresh and returning exact replay receipts even at quota while keeping superseded and resolved holds visible until settlement.
* *Caller-side grant proposal journals.* `SQLiteGrantProposalJournal.openJournal` and `PostgresGrantProposalJournal.openWith` bind claimant, expectation, and descriptor per generation and operation within a caller scope (16 KiB UTF-8 limits on scope/descriptor in PostgreSQL; `READ COMMITTED` on one protected writer) so restarted callers recover pending calls or settled receipts without duplicating operations.
:::

:::theorem "guarded-resolution-frame" (parent := "sql-backend") (uses := "sql-completion-adapters") (lean := "Hydra.Completion.Authorized.State.resolve_commits_iff, Hydra.Completion.Authorized.State.resolve_target_and_frame")
In the sequential model a first commit requires exactly the pending assignment. Given that precondition, the committed successor is characterized by the exact terminal entry and preservation of every other key. A matching SQL `RETURNING` row cannot alone establish this second condition: a trigger could also change a neighbor.
:::

:::theorem "reserved-replay-observation" (parent := "sql-backend") (uses := "grant-receipt-replay, atomic-reservation-and-grant") (lean := "Hydra.Completion.GrantRecovery.State.lookupGrantReceipt_survives_steps, Hydra.ReservedGrant.State.replay_of_lookup")
Any recorded classification for an exact query, including rejection or mismatch, determines the result of repeating that reservation call after a finite legal extension of the completion history. Replay preserves the entire later state, even with changed capacity. Absence gives no such result. Neither the classification nor the proof grants current writer or dispatch authority.
:::

:::theorem "fresh-reservation-outcomes" (parent := "sql-backend") (uses := "reserved-replay-observation") (lean := "Hydra.ReservedGrant.State.reserveGrant_known, Hydra.ReservedGrant.State.fresh_grant_iff, Hydra.ReservedGrant.State.reservation_refusal_unchanged, Hydra.ReservedGrant.State.fresh_grant_refusal")
An existing classification takes precedence over capacity. With no prior record, a grant requires both an admissible reservation and the corresponding assignment. Reservation refusal changes nothing. If the reservation would succeed but assignment fails, the model records rejection without keeping new allocations. This is one decision over the same state, not permission to use a stale miss during a concurrent write.
:::

:::theorem "proposal-retirement-order" (parent := "sql-backend") (uses := "reserved-grant-proposal") (lean := "Hydra.ProposalRetirement.submit_retired, Hydra.ProposalRetirement.changed_retirement_conflicts, Hydra.ProposalRetirement.grant_then_retire")
In the transition model, submitting an exactly retired operation preserves the state; changing its request conflicts. If a fresh admissible call wins the assignment first, subsequent retirement of that call observes the comparison without releasing the hold.
:::

:::theorem "prepared-offer-recovery" (parent := "sql-backend") (uses := "proposal-retirement-order") (lean := "Hydra.PreparedPlacement.Caller.unobserved_preserves, Hydra.PreparedPlacement.committed_offer_recovers_after_withdrawal, Hydra.PreparedPlacement.withdrawn_offer_unblocks_alternative, Hydra.ProposalRetirement.retire_preserves_authority")
An absent or unavailable observation does not settle a preparation. In the model, if a fresh admissible call wins the assignment before withdrawal, its exact dispatch and charge survive. If authorized retirement wins, even a lost reply can be recovered by reading the fence. A different fresh operation for that generation can then win under its own admissibility and successful assignment comparison. It adds only its allocations to the prior held set, retains the policy context and installs its own dispatch. Retrying the retired call changes nothing. These are alternative histories, not a promise of selection or service.
:::

:::definition "sql-receipt-confirmation" (parent := "sql-backend") (uses := "sql-completion-adapters, proposal-retirement-order") (lean := "Hydra.Sql.commitOnSuccess, Hydra.Sql.PostgresFfi.Connection.commit, Hydra.Sql.confirmedOutput, Hydra.Completion.ReservedSQLite.Retirement.openStore")
A result row need not survive commit. With exclusive, transaction-preserving callbacks, the libpq transaction runner requires the `COMMIT` tag: a caught statement error can leave a transaction that answers `ROLLBACK`. The ordinary and repeatable psql transaction runners and SQLite line, strict and large fallback batches require a final confirmation line, reserved by the adapter after trimming. Missing confirmation leaves the effect uncertain. Recover by the exact operation, not by guessing whether the write committed.
:::

In a PostgreSQL unit pool, `reserve_slot_grant` keeps the pool lock and checks the operation tag before checking quota. With an intact history, a retained tag, even after release, identifies one immutable comparison. The ordinary unfiltered `READ COMMITTED` writer can classify that receipt without a placeholder insert or a generation lock. The {bpref "reserved-replay-observation"}[replay law] explains why. The shortcut requires `READ COMMITTED`, the relevant table and function privileges and no active row filters on the skipped relations. Otherwise the original comparison path applies. Both paths require writer admission. Placement still needs independent launch authority. Provision all writers with the same version; older openers can reinstall the previous SQL functions.

## Routing writes through promotion

:::theorem "sqlite-promotion-route-refinement" (parent := "authority-promotion") (uses := "fenced-route-refinement, protected-authority-promotion-history") (lean := "Hydra.Completion.PromotionRoute.State.history_preserves, Hydra.Completion.PromotionRoute.coordinator_retry_after_handoff, Hydra.Completion.PromotionRoute.Decoded.sqlite_linearization")
Promotion route ledgers preserve journal watermarks, prior receipts, and nondecreasing epochs across reservations and installations:

* Reserving an exact request withdraws the scope’s route until installation, while exact retries recover the pending reservation or first published receipt without mutation.
* If the protected prefix includes the matching installation, the old epoch is fenced and a later authorized read observes the retained history, a retry recovers the first published receipt. A pending reservation alone does not imply installation: the coordinator may still wait or refuse.
* Equal writer and epoch can mask different watermarks, receipt histories, or pending reservations (established by ablation counterexamples); dropping the pending pointer alone exposes the old writer across interrupted installations.
* For one retained SQLite file (`PromotionRoute.SQLite.openStore`), every finite history of decoded transactions linearizes to the sequential ledger’s replies and final snapshot across all scopes, provided clients share one locking domain, use faithful SQL effects and codecs, and have physical writer fencing and durable storage.
:::

:::proof "sqlite-promotion-route-refinement"
Start with empty tables or reopen the retained rows. An insert initializes both copies of the binding with no pending operation, retries check immutable columns, and the locked transaction checks counts and contents of each required companion write before emitting a post-commit completion marker.

Applying decoded comparison laws at the selected scope and inducting over committed transactions (ordered by commit or read snapshot, ignoring rollbacks and retaining lost-reply commits) preserves the initial binding, epoch, watermark bounds, and prior receipts. SQLite locking, the SQL interpreter, and durable recovery supply the physical premises.
:::

## Recovering a guarded decision or grant

:::theorem "sql-completion-refinement" (parent := "sql-backend") (uses := "sql-completion-adapters, persistence-contract, grant-receipt-replay, managed-worker-recovery, protected-authority-promotion-history") (lean := "Hydra.Persistence.Sql.basic_history, Hydra.Persistence.Sql.recoverable_history, Hydra.Completion.Journal.commit_refines")
For either SQL engine, every finite history of decoded transactions from empty (separately for basic and ordinary recoverable completion, including reads, dispatch queries, and lost-reply commits) linearizes to the sequential authority model while preserving strict reply-before-start precedence:

* *Basic and recoverable callbacks.* Basic stores decode observation, comparison, or absence tokens. Recoverable resolution requires matching generation, winner, claimant and assignment; an exact retry of a committed decision returns `alreadyCommitted`. A superseded assignment is stale even for the same worker. The separate {bpref "guarded-resolution-frame"}[assignment-only store] does not check a claimant.
* *First divergence.* After each preparation command, the SQLite and PostgreSQL fixture compares the actual reply with both a fixed expectation and the executable Lean journal, then reads status and dispatch for that generation and its neighbor via a peer. A stale reply can be correct even if a collateral write changed the neighbor. The test technique is inspired by [Bernardo Meurer Costa’s Rio Build fenced-writes test](https://github.com/lovesegfault/rio-build/blob/59e832144d67c1b1973272ef394ffc6ef2629f4b/rio-scheduler/src/db/tests/mbt_fence.rs#L791-L875) (Rio Contributors); no Rio implementation is used.
* *Committed completion journal.* Interpreting a committed append on the finite completion journal yields the modeled reply and state and preserves grant retries across extensions, whereas forgetting prior refusals reverses retry outcomes.
* *Assumptions and scope.* Linearization assumes unique keys, exact codecs, faithful SQL execution, atomic transactions without collateral writes, one protected writable authority (plus {bpref "database-failover-refinement"}[failover evidence] for replacement writers), and independent slot-hold accounting.
:::

:::proof "sql-completion-refinement"
PostgreSQL locks the generation row; SQLite checks eligibility under its writer lock. Using the read snapshot for missing rows or observations and the commit point for locked changes orders every answered call once (discarding rollbacks while retaining committed lost-reply operations).

In recoverable completion, joining the latest operation recovers its assignment, guarded updates and locked reads yield identical receipts and successors, and historical retries classify the original request without altering current dispatch. Inducting over decoded batches establishes agreement with the sequential model, terminal stability, and receipt preservation.
:::

Closing a routed PostgreSQL writer can leave no available route. Recovering through a successor requires independent evidence that it covers the old history and that its writer gate admits the operation. The {bpref "assignment-grant-recovery"}[unit-pool dispatch criterion] requires both a current pending assignment and its live hold, not a historical receipt alone. The decoded-history theorem does not establish promotion or availability.

## Reservation authority variants

### Prepared placement retirement & named capacities

:::definition "postgres-named-capacity-ledger" (parent := "sql-backend") (uses := "sql-completion-adapters, scoped-capacity-composition, atomic-reservation-and-grant, scheduler-progress") (lean := "Hydra.Completion.ReservedSQLite.Retirement.openStore, Hydra.Completion.ResourceReservedSQLite.openStore, Hydra.Completion.ResourceReservedSQLite.openPinnedStore, Hydra.Completion.ResourceReservedPostgres.openWith")
Reservation authorities extend unit-slot completion with per-operation retirement and multi-resource named capacity vectors:

* *Prepared placement retirement & named capacities.* The SQLite {bpref "named-retirement-adapter"}[reservation adapters] serialize retirement and comparison per operation, while `ResourceReservedSQLite.openStore` and `ResourceReservedPostgres.openWith` bind the pool and named limits. SQLite compares the mapping, not input order. Held assignments count until exact release. SQLite checks the fresh comparison, winner and hold when granted, and the exact named charges (including explicit zero). This assumes an intact schema, protected writers and no collateral changes.
* *Read-only projections.* `HeldPage` reads physically held grants under ledger lineage and limits, while `Decision.read_consistent` returns winning grants and receipts in one statement. Neither read conveys permission to launch, release, or publish.
:::

## Evidence-bearing completion

The SQLite adapters `SQLiteEvidence.openStore` and `ReservedSQLite.openEvidenceStore` record an opaque success reference at guarded resolution. An authorized retry with a different reference conflicts. In the reserved store, resolution leaves capacity held until the exact physical attempt settles.

`SharedRealization.openEvidenceSQLite` binds matching grant and launch namespaces (checking the reservation ledger identity when opening the launch journal) to yield one launch permission per held grant and enable replacement recovery via `Pool.recoverCompleted`. The {bpref "completion-status-erasure"}[evidence-bearing history] fixes the success reference; later availability or retention requires separate evidence.
