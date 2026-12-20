import HydraCompletionPostgres.Store
import HydraCompletionLaws.RecoverableRows
import HydraCompletionPostgresLaws.RecoverableResolution
import HydraCompletionPostgresLaws.RoutedDispatch
import HydraAuthorityLaws.Execution.GrantRecovery.Assignment
import HydraCompletionSQLite.PromotionRoute
import HydraCompletionLaws.PromotionRoute
import HydraCompletionPostgres.Reserved
import HydraCompletionPostgres.ResourceReserved
import HydraCompletionPostgres.ResourceReserved.Decision
import HydraCompletionPostgresLaws.Runtime.ResourceReserved.HeldPage.Pagination
import HydraCompletionSQLite.Reserved
import HydraCompletionSQLite.Reserved.Retirement
import HydraCompletionApi.ResourceReservation.Json
import HydraCompletionSQLite.ResourceReserved
import HydraCompletionSQLite.History
import HydraCompletionSQLite.Store
import HydraCompletionSQLite.Evidence
import HydraAdmissionPostgres.GrantProposalJournal
import HydraAdmission.Recoverable
import HydraAdmissionSQLite.GrantProposalJournal
import HydraAdmissionSQLite.SharedRealization
import HydraAuthority.CompletionJournal
import HydraAuthorityLaws.CompletionJournal
import HydraCompletionLaws.Execution.Persistence
import VersoBlueprint
import VersoManual
import HydraCompletionPostgresLaws.ResourceReserved.Decision
import HydraCompletionPostgresLaws.Store
import HydraCompletionSQLiteLaws.PromotionRoute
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
  * {bpref "postgres-guarded-completion"}[PostgreSQL guard]
  * No grant replay
* * Retry a grant
  * {bpref "postgres-recoverable-grants"}[PostgreSQL] or {bpref "sqlite-recoverable-grants"}[SQLite]
  * Exact operation
* * Change writer
  * {bpref "sqlite-promotion-route"}[SQLite] or {bpref "postgres-route-authority"}[PostgreSQL] route ledger
  * External fencing and replication
* * Charge work
  * {bpref "sql-unit-reserved-grants"}[Unit pool] or named limits in {bpref "sqlite-named-capacity-ledger"}[SQLite] or {bpref "postgres-named-capacity-ledger"}[PostgreSQL]
  * Holds survive resolution
* * Record evidence
  * {bpref "sqlite-reserved-evidence"}[SQLite] or {bpref "postgres-evidenced-launch-authority"}[managed PostgreSQL] pool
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

:::definition "sql-completion-adapters" (parent := "sql-backend") (uses := "completion-store-interface") (lean := "Hydra.Completion.Postgres.openStore, Hydra.Completion.SQLite.openStore")
Both command-line clients classify resolution under serialization. PostgreSQL locks the generation row. SQLite uses its write transaction.
:::

:::theorem "basic-sql-callbacks" (parent := "sql-backend") (uses := "sql-completion-adapters") (lean := "Hydra.Completion.SQLite.basicSchema, Hydra.Completion.SQLite.readStatement, Hydra.Completion.SQLite.basicResolution, Hydra.Completion.SQLite.basic_queries, Hydra.Completion.Postgres.readStatement, Hydra.Completion.Postgres.basicResolution, Hydra.Completion.Postgres.basic_queries, Hydra.Completion.Sql.observationToken, Hydra.Completion.Sql.resolutionToken, Hydra.Completion.Sql.read_token, Hydra.Completion.Sql.resolve_token, Hydra.Completion.Sql.query_failed")
After a successful open, each basic store reads and resolves the requested generation through the specified statements. SQLite uses the path returned by initialization. PostgreSQL sends both statements to the configured writer. Successful scalar answers decode to their exact observation or comparison receipt. A client error propagates unchanged. A successful absence token decodes to an unknown generation.

These equations expose the client actions. The provider must still justify transaction results, atomicity and history continuity across reopen.
:::

## Routing writes through promotion

:::theorem "promotion-route-history" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.PromotionRoute.State.history_preserves, Hydra.Completion.PromotionRoute.State.begin_denotesWithdraw, Hydra.Completion.PromotionRoute.State.pending_exclusive, Hydra.Completion.PromotionRoute.State.unobserved_install_recovery, Hydra.Completion.PromotionRoute.State.install_denotesPublish")
Reserving an exact request withdraws the scope’s route until installation, preserving journal and epoch. Finite histories preserve receipts and covered watermarks. Epochs never decrease. Exact retries recover the pending reservation or first published receipt without mutation. Installation publishes at the closed journal cut given authoritative fence and candidate replication prefixes.
:::

:::theorem "route-service-recovery" (parent := "authority-promotion") (uses := "promotion-route-history, authority-handoff-history") (lean := "Hydra.Completion.PromotionRoute.State.begin_pending_replay, Hydra.Completion.PromotionRoute.State.reservation_survives, Hydra.Completion.PromotionRoute.replay_prefix, Hydra.Completion.PromotionRoute.route_service_recovery")
A coordinator can retry a reservation after the route service itself changes writers. Interpret committed route transactions from one provisioning state. Protect the authorized snapshot and close the old service epoch. At any later authorized snapshot the cached epoch cannot admit transactions. Prior receipts survive and an exact retry of a pending operation returns pending or its first publication receipt without changing state. A different reservation can now withhold the route while the old receipt remains readable.

A stable service name can resolve to another endpoint. Providers must establish one protected route history and exclusive admission across endpoints, independently of fencing the data writer.
:::

:::theorem "coordinator-retry-after-handoff" (parent := "authority-promotion") (uses := "route-service-recovery, promotion-coordinator-guard") (lean := "Hydra.Completion.PromotionRoute.coordinator_retry_after_handoff")
Protect a route log ending in the first installation of an exact pending request. Suppose the reply is lost and the old route service epoch closes. At a later snapshot eligible for authorization, the old epoch cannot admit a client. An exact retry leaves the modeled state unchanged. If the provider’s `begin` returns the answer from that snapshot, `Promotion.run` returns the first published receipt with the IO state returned by `begin`, for any promotion backend. The provider still has to establish that the observed answer belongs to this history.
:::

:::theorem "promotion-release-after-install" (parent := "authority-promotion") (uses := "promotion-route-history, coordinator-retry-after-handoff") (lean := "Hydra.Completion.PromotionRoute.Store.releaseIfCurrent, Hydra.Completion.PromotionRoute.State.active_interval, Hydra.Completion.PromotionRoute.release_after_install")
After the first installation, read the route again before enabling writer admission. Assume the read returns the view at a committed extension of that same route history. Matching active views force every intervening state to agree. A new reservation withholds the route and the next installation advances the epoch.

For the original checked receipt, the unchanged state runs the release callback on the IO state returned by the read. The result wraps its Boolean answer and propagates errors. Any changed state skips release and returns `none`. A historical publication receipt can therefore survive the loss of routing authority. The writer still has to check admission at the effect because another close can intervene after the read.
:::

:::theorem "promotion-route-ablations" (parent := "authority-promotion") (uses := "promotion-route-history") (lean := "Hydra.Completion.PromotionRoute.State.watermark_matters, Hydra.Completion.PromotionRoute.State.receipt_history_matters, Hydra.Completion.PromotionRoute.State.reservation_matters, Hydra.Completion.PromotionRoute.same_route_different_retry")
Equal writer and epoch can mask different watermarks and reservation decisions. Erasing receipts preserves the route but can turn a completed promotion’s retry into refusal after the predecessor advances. Losing just the pending request lets a rival reserve the same writer and watermark even with every receipt intact. Two independent histories can install the same request with the same writer and watermark yet record different applied positions at activation. Retrying through the coordinator returns different checked receipts.
:::

:::definition "sqlite-promotion-route" (parent := "authority-promotion") (uses := "promotion-route-history") (lean := "Hydra.Completion.PromotionRoute.SQLite.openStore, Hydra.Completion.PromotionRoute.pendingView_exact, Hydra.Completion.PromotionRoute.receiptView_exact")
SQLite commits writer, watermark and receipt together. The decoder checks pending scope, operation, route and watermark, then reconstructs receipts from checked requests and evidence. The route ledger requires durable synchronized storage and locking. Safe promotion of data writers also requires fencing and replication.
:::

:::theorem "decoded-route-comparisons" (parent := "authority-promotion") (uses := "promotion-route-history") (lean := "Hydra.Completion.PromotionRoute.Decoded.observe_project, Hydra.Completion.PromotionRoute.Decoded.begin_project, Hydra.Completion.PromotionRoute.Decoded.install_project, Hydra.Completion.PromotionRoute.Decoded.replay_project, Hydra.Completion.PromotionRoute.Decoded.interrupted_install, Hydra.Completion.PromotionRoute.Decoded.missing_pointer")
For one provisioned scope, project a reachable route history to the mutable route columns and the operation table. Assume unique keys, exact decoding and comparisons, and atomic companion writes. The decoded join yields the routing view. Reservation and installation yield the modeled reply and the full projected successor. Replaying a finite list of committed operations commutes with this projection.

Immediately after an interrupted first installation, a retry of the exact reservation distinguishes the precommit snapshot from the committed one. Dropping the pending pointer alone exposes the old writer and breaks the retry.
:::

:::theorem "sqlite-promotion-route-refinement" (parent := "authority-promotion") (uses := "sqlite-promotion-route, decoded-route-comparisons") (lean := "Hydra.Completion.PromotionRoute.Decoded.transaction_ledger, Hydra.Completion.PromotionRoute.Decoded.run_ledger, Hydra.Completion.PromotionRoute.Decoded.sqlite_linearization, Hydra.Completion.PromotionRoute.Decoded.recovered_binding, Hydra.Completion.PromotionRoute.SQLite.completed_retry")
For one retained SQLite file, every finite history of decoded transactions gives the sequential ledger’s replies and final snapshot across all scopes. Provisioning binds the initial writer and position once. Reservation withdraws that scope’s route. Publication commits its replacement with the protected position and first receipt. Reopening and retrying an exact request recovers that receipt when the reservation batch returns its completed tag and exact encoded evidence. A delayed answer describes the original snapshot.

Assume the declared schema, exact key and blob comparisons, faithful SQL statement effects, complete client output and exact codecs. All clients must share one locking domain. Order each transaction once by its commit or read snapshot within its call interval, with strictly separated times for nonoverlapping calls. Covered interruptions recover either the state before commit or the entire commit, retaining every earlier commit. A cloned ledger can admit two competing reservations. Loss of durable storage, other writers bypassing the protocol and physical fencing of data writers are outside this guarantee.
:::

:::proof "sqlite-promotion-route-refinement"
Start with empty tables or reopen the retained rows. An insert initializes both copies of the binding with no pending operation. A retry checks the immutable columns. The locked transaction saves eligibility before writing and checks the count and contents of each required write. An ignored companion update would otherwise leave an orphan operation or an unpublished receipt. The {ref "verification"}[fixture] injects both ignored writes and statement errors. The client sends separate lines and requires a completion marker after commit.

Apply the decoded comparison laws at the selected scope. Induct over the transactions, leaving all other scopes unchanged. Rollback contributes no answer or change. Reply loss hides the answer but keeps the commit. The ordered points rule out reversing disjoint calls. From any recovered snapshot the same induction preserves the initial binding, epoch and watermark bounds and all prior receipts. SQLite locking, the SQL interpreter and durable recovery supply the physical premises.
:::

:::theorem "recoverable-resolution-rows" (parent := "sql-backend") (uses := "recoverable-completion-store") (lean := "Hydra.Completion.GrantRecovery.State.assigned_iff, Hydra.Completion.GrantRecovery.resolve_project, Hydra.Completion.GrantRecovery.resolve_orders_agree, Hydra.Completion.GrantRecovery.postgres_resolve_refines, Hydra.Completion.GrantRecovery.sqlite_resolve_refines, Hydra.Completion.GrantRecovery.grant_unique, Hydra.Completion.GrantRecovery.committed_grant, Hydra.Completion.GrantRecovery.stale_even_for_same_worker, Hydra.Completion.GrantRecovery.mismatched_assignment")
Interpret ordinary recoverable resolution on exact decoded rows from a reachable authority history. The winning operation and immutable grant determine its assignment. A guarded update followed by classification and a lock followed by classification yield the same receipt and projected successor. Both refine the abstract decision operation under a stable transaction view, successful writes and equivalent field comparisons.

Within a request generation, each granted assignment identifies a unique operation and original request across all recorded grants. A first commit fixes that winner, assignment and decision through every legal extension of the history. Replaying the grant recovers its receipt without reviving dispatch. Repeating the resolution returns `alreadyCommitted`.

A superseded grant for the same worker is stale even after the winning request commits. A projected store with an inconsistent assignment can disagree with the abstract guard. Reachability rules that case out. Actual SQL execution, encoding and durability remain obligations of the adapters.
:::

:::theorem "postgres-recoverable-resolution-client" (parent := "sql-backend") (uses := "postgres-recoverable-grants, recoverable-resolution-rows") (lean := "Hydra.Completion.Postgres.resolutionClient, Hydra.Completion.Postgres.resolutionToken, Hydra.Completion.Postgres.resolve_returned_iff, Hydra.Completion.Postgres.resolve_of_decoded_transaction")
After opening the ordinary store, a resolution returns the given reply exactly when the specified read-write client call exits successfully and ASCII trimming leaves empty diagnostics and that reply token. If the token and resulting rows match the decoded transaction on a reachable history, the reply and projected successor agree with the sequential operation.

The SQL function requires one returned row matching the key, winner and decision. A suppressed update or substituted decision aborts the tested transaction. Later trigger effects, the selected writer and storage durability require independent evidence.
:::

:::theorem "sqlite-recoverable-resolution-client" (parent := "sql-backend") (lean := "Hydra.Sql.SQLite.linesInput, Hydra.Sql.SQLite.markedReply, Hydra.Sql.SQLite.queryLines_returned_iff, Hydra.Completion.SQLite.resolutionBatch, Hydra.Completion.SQLite.resolution_query, Hydra.Completion.SQLite.resolutionToken, Hydra.Completion.SQLite.resolve_returned_iff")
After opening the ordinary SQLite store, a guarded resolution returns a typed answer exactly when the specified invocation on the initialized path exits successfully with no diagnostics beyond ASCII whitespace and the trimmed output contains exactly that answer’s token followed by the completion marker. The input places the marker query after `COMMIT`. Interpreting that marker as evidence of transaction completion requires a faithful SQLite interpreter and a marker outside the reply vocabulary.

The transaction selects `committed` before committing. In `RecoverableResolution.lean`, a successful CLI exit just before or just after `COMMIT` gives the same token without a marker. The checked batch rejects both replies. Reopening the file reveals a pending request in the first case and a terminal decision in the second. The exact retries return `committed` and `alreadyCommitted`, respectively. Neither the marker nor this test establishes that concurrent updates preserve the authority history.
:::

:::theorem "guarded-resolution-retry" (parent := "sql-backend") (uses := "recoverable-resolution-rows, postgres-recoverable-resolution-client, sqlite-recoverable-resolution-client") (lean := "Hydra.Completion.GrantRecovery.Projection.GuardedWrite, Hydra.Completion.GrantRecovery.guarded_write_iff, Hydra.Completion.GrantRecovery.retryResult, Hydra.Completion.GrantRecovery.retry_after_write, Hydra.Completion.Postgres.lockedReply, Hydra.Completion.Postgres.decode_after_write, Hydra.Completion.Postgres.resolve_after_write")
In ordinary recoverable completion, a pending generation must join its own winning operation, claimant and granted assignment. Read back the same winner and proposed decision. Require separately that every other generation retains its status and winner and that all grant records stay unchanged. Together these field conditions characterize a first commit and the entire projected successor in both decoded transaction orders.

Starting from a reachable history, extend that commit by any legal steps. The original command now returns `alreadyCommitted` even if the first reply was lost. A different claimant or assignment is stale even when the proposed decision also differs. With the original authority, a different decision conflicts. These comparisons preserve the modeled rows.

The opened SQLite store sends the guarded batch to the initialized path and passes the text to the shared decoder. Assume the transaction reports the comparison of the locked fields at that later cut. The decoder then yields the stated answer. PostgreSQL additionally requires the specified client invocation to exit successfully without diagnostics. The providers must establish the physical row effects, write count, writer identity, protected history and correspondence between fields and reply text. A replay token alone cannot exclude a copied writer or collateral updates.
:::

:::theorem "postgres-dispatch-after-close" (parent := "sql-backend") (uses := "postgres-routed-launch-authority, authority-handoff-history, current-dispatch-recovery, recoverable-resolution-rows") (lean := "Hydra.Agent.RecoveryPostgres.dispatchTransaction, Hydra.Agent.RecoveryPostgres.dispatch_returned_iff, Hydra.Agent.RecoveryPostgres.dispatch_after_close")
For a managed pool opened with the locally routed authority, even an empty dispatch answer requires the locator to select a client and the scoped writer transaction and decoder to succeed. The query joins a pending generation to the winning grant and its own slot by operation.

After a writer closes, suppose this transaction reflects admission and the decoded join at one served snapshot of the same authority. For a pending assigned generation the selected epoch differs from the closed epoch. A protected comparison survives for lookup and exact replay in the recovered history. Dispatch returns the current grant exactly when its slot is held. An earlier operation’s hold cannot substitute.

The {ref "check-promotion"}[physical handoff] exercises these conditions. The deployment must justify route and client identity, fencing, applied history, row decoding and slot accounting. The theorem concerns one dispatch read. A later receipt lookup or launch needs its own admission and evidence.
:::

:::theorem "postgres-replay-after-close" (parent := "sql-backend") (uses := "postgres-routed-launch-authority, authority-handoff-history, grant-receipt-replay") (lean := "Hydra.Agent.RecoveryPostgres.receiptTransaction, Hydra.Agent.RecoveryPostgres.receiptField, Hydra.Agent.RecoveryPostgres.replay_after_close, Hydra.Agent.RecoveryPostgres.same_offset_different_receipt")
After closure, look up and retry a protected comparison on a locally routed pool. Supply the same generation, operation, claimant, expected assignment and descriptor within the 16 KiB limit. The first selected epoch is newer than the closed epoch. The second can advance again. Both calls return the original assignment or recorded rejection. Replay leaves the modeled completion state unchanged.

Each call needs a successful scoped transaction on its selected client. Assume the corresponding admitted snapshots follow one handoff history that protects the lookup before retry. For each matching record, the SQL answer must encode its assignment as numeric text distinct from the status words or its rejection as `rejected`. The Lean proof checks the client commands and both decoders. The deployment must establish the snapshot and field correspondence, durability and physical slot accounting.

Two journals of equal length can show the same replacement dispatch after ordering the original contenders differently. The same historical operation then returns a grant in one journal and rejection in the other. The {ref "check-promotion"}[physical handoff] checks both kinds of retained receipt at full capacity. Current {bpref "postgres-dispatch-after-close"}[dispatch] requires a separate observation.
:::

:::theorem "sql-completion-refinement" (parent := "sql-backend") (uses := "sql-completion-adapters, postgres-recoverable-grants, sqlite-recoverable-grants, persistence-contract, recoverable-resolution-rows, postgres-recoverable-resolution-client, guarded-resolution-retry") (lean := "Hydra.Completion.SQLite.grant_query, Hydra.Completion.Postgres.grant_query, Hydra.Completion.GrantRecovery.reserve_project, Hydra.Completion.GrantRecovery.grant_project, Hydra.Completion.GrantRecovery.dispatch_project, Hydra.Persistence.Sql.Cuts.schedule, Hydra.Persistence.Sql.Batches, Hydra.Persistence.Sql.basic_history, Hydra.Persistence.Sql.execute_project, Hydra.Persistence.Sql.recoverable_history, Hydra.Persistence.Sql.recovered_reads")
For either engine, take the decoded transactions in one retained database from empty, separately for basic and ordinary recoverable completion. Include authoritative reads, dispatch queries and every committed operation whose reply was lost. The resulting order explains all definitive replies and respects every strict reply-before-start precedence. The basic table retains exposed decisions. In the recoverable table, replaying just the ordered commands reproduces every status, winning operation and grant receipt. Each later journal extension retains terminal reads and all recorded grants and refusals. A terminal generation cannot dispatch again.

Index invocation starts by distinct events in the history. Place each included snapshot or commit within its call and account for every effect across failures. Require faithful SQL execution, unique keys, exact codecs and comparisons, authenticated claimants, atomic transactions, no collateral writes and complete client input and output. One authority must preserve every exposed snapshot and its dependencies on restart. A writable copy can give the same terminal answer while disagreeing about a rejected grant. Replacement writers additionally need {bpref "database-failover-refinement"}[failover evidence]. Slot holds and success references use separate schemas.
:::

:::proof "sql-completion-refinement"
PostgreSQL locks the generation. SQLite checks eligibility under its writer lock. Use the read snapshot for a missing row or an observation and the commit for a locked change. Sort the selected occurrences by these points. Keep every answered call exactly once. A rollback contributes no change. An unanswered call can contribute a commit without a definitive reply.

For basic completion, both comparison orders give the sequential decision and successor. For recoverable completion, join the latest operation to recover its assignment. A first grant inserts the comparison and advances the winner only on success. An operation recorded before reservation keeps its rejection. A historical retry classifies the original request and leaves the current dispatch unchanged. The {ref "check-grant-retry"}[fixture] suppresses and substitutes writes, including the winner update. Without that check both engines could return a grant while dispatch found no assignment.

Induct over the decoded batches. Each reply and full successor agree with the model. Reads and dispatches leave replay unchanged. Apply terminal stability and receipt preservation to any retained suffix.
:::

## Recovering a guarded decision or grant

:::definition "postgres-guarded-completion" (parent := "sql-backend") (uses := "guarded-completion-store") (lean := "Hydra.Completion.Postgres.openGuardedStore")
PostgreSQL locks one assignment and completion row for resolution. One SQL command compares and updates assignment. Lean returns a receipt after confirmed commit. Trusted controllers control writes and associate proposals with assignments. Successor overflow can raise an I/O error.
:::

:::definition "postgres-recoverable-grants" (parent := "sql-backend") (uses := "recoverable-completion-store") (lean := "Hydra.Completion.Postgres.openRecoverableStore")
PostgreSQL serializes grants and resolutions per generation. The first result, including refusal, commits with claimant, expectation, descriptor and any assignment change. Replies follow commit. Receipts survive replacement and resolution. Polling covers one known generation. Descriptor and assignment sizes are bounded.
:::

:::definition "sqlite-recoverable-grants" (parent := "sql-backend") (uses := "recoverable-completion-store") (lean := "Hydra.Completion.SQLite.openRecoverableStore, Hydra.Completion.SQLiteHistory.resolveUsing")
SQLite records receipt and successful assignment change in one immediate transaction. Stamps use canonical decimal text. Descriptors allow 16 KiB of UTF-8. Storage uses a rollback journal with extra synchronization.

Under the writer lock, resolution saves the pending generation’s winning operation only when claimant and assignment match. With no match it classifies the unchanged row. Otherwise it requires one update and reads back the same key, winner, claimant, assignment and decision, including any evidence reference. A failed check rolls back. The {ref "check-grant-retry"}[mutation tests] cover suppressed updates and specific substitutions. The adapter relies on immutable grant data, independent hold accounting and durable storage.
:::

Replacement races require {bpref "guarded-outcome-refinement"}[authorized resolution]. Recoverable stores also require {bpref "assignment-grant-recovery"}[receipt and dispatch recovery]. Live writer tests leave failure coverage open.

The native Lean gRPC fixture exposes reserve, grant, pending dispatch, resolve and read. The store checks the {bpref "worker-completion-session"}[worker report’s] trusted generation, claimant and assignment against the grant. This fixture must still justify the authenticated route and common protected history required by {bpref "completion-session-refinement"}[session recovery].

## Discover current grants

:::definition "sql-dispatch-discovery" (parent := "sql-backend") (uses := "current-grant-discovery-interface, postgres-recoverable-grants, sqlite-recoverable-grants") (lean := "Hydra.Completion.Postgres.openDispatchDiscovery, Hydra.Completion.SQLite.openDispatchDiscovery")
Both engines list distinct pending generation keys with recorded grants across a ledger or one request. Order is unspecified. Terminal and ungranted generations are absent. Reread dispatch after discovery because replacement can intervene.
:::

## Completion with a unit-slot pool

:::definition "sql-unit-reserved-grants" (parent := "sql-backend") (uses := "unit-reserved-completion-store, atomic-reservation-and-grant") (lean := "Hydra.Completion.ReservedSQLite.openStore, Hydra.Completion.ReservedPostgres.openStore")
A separate ledger names one fixed pool. PostgreSQL locks its row. SQLite takes an immediate write transaction. A successful grant commits assignment and unit hold together. Capacity refusal leaves the operation fresh. Exact replay returns the receipt even at quota.
Authority reads retain the current or terminal assignment. Settled pending assignments remain visible until replacement. Discovery and dispatch require a held current pending assignment. Inventory includes superseded and resolved holds. Trusted callers establish that the exact attempt stopped before settlement. Its authority remains recorded.
Historical lookup selects the receipt by request ID, generation and operation. It checks the claimant, expected assignment and descriptor exactly as replay does, even after settlement. It cannot grant new work or change capacity.
SQL probes and the {ref "verification"}[reserved-grants VM] cover independent ledgers, one-slot contention, lost replies, takeover and settled pending reads on both engines. The quota bounds holds. Repeated launches need separate controls. SQL history refinement remains open.
:::

## Caller-side grant proposals

:::definition "sqlite-grant-proposal-journal" (parent := "sql-backend") (uses := "grant-proposal-journal-interface") (lean := "Hydra.Controller.SQLiteGrantProposalJournal.openJournal")
Within a SQLite file and scope, the generation and operation bind claimant, expectation and descriptor. Reopening recovers the pending call or settled receipt. Changed calls conflict. Trusted callers supply the exact comparison for settlement. Capacity refusal leaves the call pending.

A process killed after authority commit left a prepared call. Its replacement recovered, replayed and settled it against the separate authority. Tests cover scope isolation and call or receipt conflicts. Concurrent and failure refinement remains open.
:::

:::definition "postgres-grant-proposal-journal" (parent := "sql-backend") (uses := "grant-proposal-journal-interface, sql-unit-reserved-grants") (lean := "Hydra.Controller.PostgresGrantProposalJournal.openWith, Hydra.Controller.PostgresGrantProposalJournal.openJournal")
Controllers using one PostgreSQL caller scope share the first proposal for each request, generation and operation. Separate caller scopes can prepare different calls with the same key. They must still agree on operation identities at a shared authority. Preserve both histories across replacement and authenticate each receipt. Use `READ COMMITTED` transactions on one protected writer. This adapter limits the scope and descriptor to 16 KiB of UTF-8 each.

A journal handle retains a database-local scope number. Two databases can allocate the same number to different labels. Redirecting settlement after a lookup on the first writer can record its answer against an identical prepared call on the second writer, even if the second authority rejected that call. A reservation identity check at lookup alone cannot protect this later settlement.

The admission test loses a grant reply, restarts PostgreSQL and runs two controllers. Both recover the receipt while the slot remains charged. The direct web path reconstructs its calls separately. Failover and general SQL refinement remain open.
:::

# Committed completion journal

:::group "completion-journal-representation"
Completion journal representation
:::

:::theorem "completion-journal-refinement" (parent := "completion-journal-representation") (uses := "grant-receipt-replay") (lean := "Hydra.Completion.Journal.commit_refines, Hydra.Completion.Journal.replay_grant_of_append")
Interpreting a committed append yields the reply and state of executing the command on the interpreted finite journal. Exact grant retries recover the original receipt across extensions. Each backend must justify commit, visibility and survival.
:::

:::theorem "completion-journal-refusal-counterexample" (parent := "completion-journal-representation") (uses := "completion-journal-refinement") (lean := "Hydra.Completion.Journal.forgetting_refusals_changes_retry")
Two pending histories lack dispatch. One rejected a grant before reservation. Retry repeats the rejection there and grants in the other.
:::

# Reservation authority variants

## Prepared placement retirement

:::definition "sqlite-prepared-placement-retirement" (parent := "sql-backend") (uses := "sql-unit-reserved-grants, prepared-placement-policy-change") (lean := "Hydra.Completion.ReservedSQLite.Retirement.openStore, Hydra.ProposalRetirement.Ledger.retire, Hydra.ProposalRetirement.Ledger.observe, Hydra.ProposalRetirement.Ledger.submit")
The retirement interface requires one protected history for the pool, including previously opened grant writers. Its SQLite implementation serializes retirement and comparison at one key. A trusted caller may retire an uncompared operation with current permission. Existing comparisons retain their original result. Replies distinguish retirement from rejection. An insertion guard blocks late ordinary grants after retirement.

A one-slot process test recovers either winner after reply loss. Retirement permits a separately keyed alternative. A winning grant retains dispatch and allocation. Dynamic enrollment and caller-side retirement history remain open.
:::

## Completion with named capacities

:::definition "sqlite-named-capacity-ledger" (parent := "sql-backend") (uses := "named-capacity-headroom, atomic-reservation-and-grant") (lean := "Hydra.Completion.ResourceReservedSQLite.openStore, Hydra.Completion.ResourceReservation.Binding.encode, Hydra.Completion.ResourceReservation.Store.capacity")
A separate SQLite history fixes named limits. One write transaction checks every resource and commits comparison and charges together. Reordering charges preserves the proposal. Changed demand conflicts on replay. Holds count through supersession and resolution until exact assignment release.

Two offers race for one I/O quota. Tests cover refusal without partial charges, replay, release after takeover and signed maximum arithmetic. One protected SQLite authority is required.
:::

:::definition "postgres-named-capacity-ledger" (parent := "sql-backend") (uses := "postgres-recoverable-grants, named-capacity-headroom, atomic-reservation-and-grant") (lean := "Hydra.Completion.ResourceReservedPostgres.openWith, Hydra.Completion.ResourceReservation.Store.winnerWhileHeld")
One PostgreSQL namespace binds a pool identity and ordered limits. A grant locks the pool before reading held totals under `READ COMMITTED`. Replay checks the original request even at full capacity. Fresh comparisons commit with the entire vector, distinguishing omitted resources from zero. Only successful comparisons hold capacity. Exact release takes the same lock.

The store requires one protected writable history, trusted schema and clients, durable commits and authenticated settlement. Quantities fit nonnegative signed 64-bit integers. A descriptor fits 16384 UTF-8 bytes. Worker activation, named queue integration, transaction refinement and promotion of this history remain open.
:::

:::theorem "postgres-held-page" (parent := "sql-backend") (uses := "postgres-named-capacity-ledger") (lean := "Hydra.Completion.ResourceReservedPostgres.HeldPage.Window, Hydra.Completion.ResourceReservedPostgres.HeldPage.Position, Hydra.Completion.ResourceReservedPostgres.HeldPage.Cursor, Hydra.Completion.ResourceReservedPostgres.HeldPage.Row, Hydra.Completion.ResourceReservedPostgres.HeldPage.Row.position, Hydra.Completion.ResourceReservedPostgres.HeldPage.Position.before, Hydra.Completion.ResourceReservedPostgres.HeldPage.Window.contains, Hydra.Completion.ResourceReservedPostgres.HeldPage.Row.exact, Hydra.Completion.ResourceReservedPostgres.HeldPage.Window.binding, Hydra.Completion.ResourceReservedPostgres.HeldPage.checked, Hydra.Completion.ResourceReservedPostgres.HeldPage.Observation, Hydra.Completion.ResourceReservedPostgres.HeldPage.parse, Hydra.Completion.ResourceReservedPostgres.HeldPage.query, Hydra.Completion.ResourceReservedPostgres.HeldPage.window, Hydra.Completion.ResourceReservedPostgres.HeldPage.read, Hydra.Completion.ResourceReservedPostgres.HeldPage.checked_ok, Hydra.Completion.ResourceReservedPostgres.HeldPage.query_scope, Hydra.Completion.ResourceReservedPostgres.HeldPage.read_ok, Hydra.Completion.ResourceReservedPostgres.HeldPage.Ordered, Hydra.Completion.ResourceReservedPostgres.HeldPage.inventory, Hydra.Completion.ResourceReservedPostgres.HeldPage.mem_inventory, Hydra.Completion.ResourceReservedPostgres.HeldPage.continuation, Hydra.Completion.ResourceReservedPostgres.HeldPage.Reflects, Hydra.Completion.ResourceReservedPostgres.HeldPage.pages")
The PostgreSQL reader observes one page of physically held grants. The same statement reads the pool binding and ledger identity even for an empty page. Each successful observation preserves the comparison inputs and assignment, checks the descriptor against the entire charge vector and keeps the cursor in its original request interval and pool. A superseded or terminal assignment remains visible until its hold settles.

The reader orders request IDs numerically and breaks ties by generation and operation as decimal text, matching SQLite. The next page starts strictly after the last returned tuple. If both SQL projections give the requested prefixes of the same ordered inventory, concatenating the first two pages gives its combined prefix. Independent statement snapshots can change between pages. SQL projection, protected writer continuity and progress across changing holds remain provider obligations.

`lean-tests/control/HeldPage.lean` compares both providers across a PostgreSQL restart. It includes maximum unsigned IDs, supersession, settlement at the cursor, crossed history and range, and malformed charges and assignment text. These observations supply no launch permission. Named worker activation and queue startup remain separate work.
:::

:::theorem "postgres-named-grant-decision" (parent := "sql-backend") (uses := "postgres-held-page, read-only-grant-receipt") (lean := "Hydra.Completion.ResourceReservedPostgres.Decision.Call, Hydra.Completion.ResourceReservedPostgres.Decision.Grant, Hydra.Completion.ResourceReservedPostgres.Decision.View, Hydra.Completion.ResourceReservedPostgres.Decision.consistent, Hydra.Completion.ResourceReservedPostgres.Decision.read, Hydra.Completion.ResourceReservedPostgres.Decision.read_consistent, Hydra.Completion.ResourceReservedPostgres.Decision.granted")
One PostgreSQL statement reads a generation’s current authority, the winning grant and the receipt for a supplied comparison under the original ledger lineage, pool, limits and mode. A successful read with a granted receipt identifies either the exact winning call with its own hold or a strictly earlier assignment. The earlier grant can remain charged after the winner settles. A rejected comparison, conflicting request, different claimant or unrecorded operation supplies no hold observation for the requested call.

`lean-tests/compute/NamedDecision.lean` compares these answers with the reservation store across restart. It settles the winner between statement return and decoding, then checks the next read. The first response retains the snapshot taken before settlement.

The reader defaults to the ordinary pool. The {bpref "postgres-managed-named-launch"}[managed pool] requires explicit selection. `lean-tests/compute/NamedLaunchPostgres.lean` rejects both crossed modes and observes a pending assignment, terminal success with a hold and the same success after settlement. The status projection omits the managed success reference.

This read conveys no permission to launch, release or publish. SQL projection and the protected writer remain provider obligations. A gateway must separately bind the registration histories to this ledger and check that the caller’s offer came from the original enrollment. Reading several decisions independently supplies no common page snapshot.
:::

# Evidence-bearing completion

:::definition "sqlite-evidenced-completion" (parent := "sql-backend") (uses := "evidenced-completion-store, guarded-completion-store") (lean := "Hydra.Completion.SQLiteEvidence.openStore, Hydra.Controller.Recoverable.runEvidenced")
The guarded runner submits the full decision. In SQLite a terminal success commits with its opaque reference. Exact retry recovers it. Changed references conflict and stale assignments fail. Deployment retains the record. SQLite refinement remains open.
:::

:::definition "sqlite-reserved-evidence" (parent := "sql-backend") (uses := "reserved-evidence-store") (lean := "Hydra.Completion.ReservedSQLite.openEvidenceStore")
Separate SQLite tables combine unit holds, grants and terminal history without changing existing modes. Transactions serialize competing grants. Guarded resolution records outcome and reference without releasing capacity. Settlement preserves the reference. Active work requires migration or retirement before switching authorities. History refinement and release policy composition remain open.
:::

:::definition "shared-evidenced-realization-lease" (parent := "jobset-web-implementation") (uses := "sqlite-reserved-evidence, durable-worker-launch-permission") (lean := "Hydra.Controller.SharedRealization.openEvidenceSQLite, Hydra.Controller.SharedRealization.Pool.recoverCompleted")
Matching grant and launch namespaces give one launch permission per held grant. A replacement can recover a claim and settle from accessible preparation without another launch. Evidence requires observation that the same realization call ended.
The SQLite setup passes the reservation ledger identity when opening the launch journal. The native fixture swaps in an independent file with the same pool name and capacity between those calls. Both the status and evidence constructors refuse the replacement before launch tracking activates. A deployment must also preserve history across restores with the same identity.
:::

The {bpref "evidenced-terminal-history"}[history] fixes the success reference. The {bpref "evidenced-completion-store"}[optional interface] also projects ordinary status. Later availability or retention requires separate evidence at the requested time or throughout the interval.
