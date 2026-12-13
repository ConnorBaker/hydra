import Hydra.Completion.Postgres
import Hydra.Completion.PromotionRoute.SQLite
import Hydra.Completion.PromotionRoute.Spec
import Hydra.Completion.ReservedPostgres
import Hydra.Completion.ReservedSQLite
import Hydra.Completion.ReservedSQLite.Retirement
import Hydra.Completion.ResourceReservation
import Hydra.Completion.ResourceReservedSQLite
import Hydra.Completion.SQLite
import Hydra.Completion.SQLiteEvidence
import Hydra.Controller.Recoverable
import Hydra.Controller.SQLiteGrantProposalJournal
import Hydra.Controller.SharedRealization
import Hydra.Denotation.CompletionJournal
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Grants and completion" =>

When a reply is lost, the caller needs to know which operation it can retry and which decision it can recover. Read the {ref "completion-interfaces"}[authority contracts] alongside the {ref "check-grant-retry"}[grant replay checks].

# SQL completion adapters
%%%
tag := "sql-completion-adapter"
%%%

PostgreSQL and SQLite provide basic and recoverable variants of the {ref "completion-interfaces"}[completion store interface]. PostgreSQL also provides an assignment guard without durable grant replay. Each mode has its own history schema. The {bpref "sql-completion-refinement"}[SQL correspondence] tracks how transactions and receipts implement the common history under concurrent calls and failures.

:::group "sql-backend"
SQL completion
:::

:::definition "sql-completion-adapters" (parent := "sql-backend") (uses := "completion-store-interface") (lean := "Hydra.Completion.Postgres.openStore, Hydra.Completion.SQLite.openStore")
The PostgreSQL and SQLite adapters expose the same interface through their respective command-line clients. PostgreSQL locks the request generation while classifying a resolution, and SQLite classifies it within its write transaction.
:::

## Routing writes through promotion

:::theorem "promotion-route-history" (parent := "authority-promotion") (uses := "fenced-route-refinement") (lean := "Hydra.Completion.PromotionRoute.State.history_preserves, Hydra.Completion.PromotionRoute.State.begin_denotesWithdraw, Hydra.Completion.PromotionRoute.State.pending_exclusive, Hydra.Completion.PromotionRoute.State.unobserved_install_recovery, Hydra.Completion.PromotionRoute.State.install_denotesPublish")
A scope reserves one exact request and withholds its route while that request is pending. The first reservation denotes withdrawal of a serving route while the journal and writer epoch stay fixed. Finite ledger histories preserve earlier receipts, advance epochs monotonically, and retain covered watermarks. After an unobserved installation, an exact retry recovers either the existing reservation or the first published receipt without changing state. A new installation denotes publication at the already closed journal cut when the deployment interprets the fence and the candidate's applied positions as authoritative prefixes.
:::

:::theorem "promotion-route-ablations" (parent := "authority-promotion") (uses := "promotion-route-history") (lean := "Hydra.Completion.PromotionRoute.State.watermark_matters, Hydra.Completion.PromotionRoute.State.receipt_history_matters")
Two states with the same current writer and epoch can give different reservation decisions when their retained watermarks differ. Erasing the receipt history leaves the active route unchanged and turns an exact retry of a completed promotion into a refused reservation after its predecessor has advanced.
:::

:::definition "sqlite-promotion-route" (parent := "authority-promotion") (uses := "promotion-route-history") (lean := "Hydra.Completion.PromotionRoute.SQLite.openStore, Hydra.Completion.PromotionRoute.pendingView_exact, Hydra.Completion.PromotionRoute.receiptView_exact")
The SQLite transaction publishes the writer, watermark, and receipt together. The checked decoder validates a pending request against its joined scope, operation, route, and watermark. It reconstructs the exact receipt after checking the recorded request and evidence. The ledger requires durable SQLite storage that honors locks and synchronization. The deployment supplies physical fencing and replication.
:::

:::theorem "sqlite-promotion-route-refinement" (parent := "authority-promotion") (uses := "sqlite-promotion-route") (tags := "open-obligation")
*Open obligation.* Relate each committed SQLite snapshot to one ledger state. Establish a linearization for calls and unresolved replies that preserves exact reservation, withdrawal, publication, and receipt recovery. Account for interruption around the commit and storage failures covered by the deployment. The {ref "verification"}[differential fixture] exercises bounded histories.
:::

:::proof "sqlite-promotion-route-refinement" (uses := "promotion-route-history")
Interpret the committed comparisons as steps of the checked route history. Recover an unobserved install by its exact retained receipt. The history theorem then preserves prior receipts and the protected watermark.
:::

:::theorem "sql-completion-refinement" (parent := "sql-backend") (uses := "sql-completion-adapters, persistence-contract") (tags := "open-obligation")
*Open obligation.* For each adapter, interpret its persisted rows and its receipts as observations of the sequential completion history. Show that concurrent successful calls admit a legal order consistent with real time, and account for unresolved calls that may have committed before losing their reply. State the storage and visibility assumptions under which acknowledged decisions survive and remain readable after a covered failure. The VM scenario exercises specific histories for these obligations.
:::

## Recovering a guarded decision or grant

:::definition "postgres-guarded-completion" (parent := "sql-backend") (uses := "guarded-completion-store") (lean := "Hydra.Completion.Postgres.openGuardedStore")
The guarded PostgreSQL adapter stores the assignment and completion in the same row and classifies resolution while holding that row's lock. A grant compares the expectation and updates the assignment in one SQL command. A receipt returns to Lean after the database client reports a successful commit. Trusted controllers hold write access and bind worker proposals to the corresponding assignment. The numeric representation bounds successors. An allocation beyond that bound can fail with an I/O error.
:::

:::definition "postgres-recoverable-grants" (parent := "sql-backend") (uses := "recoverable-completion-store") (lean := "Hydra.Completion.Postgres.openRecoverableStore")
The PostgreSQL adapter serializes grant and resolution operations on the generation row. It records the first grant result, including a refused comparison, together with the claimant, expectation, and descriptor. A successful grant changes the current assignment in the same transaction. Each confirmed operation returns after commit. The adapter polls one known generation at a time and bounds the work descriptor and assignment representation. Its stored receipts identify earlier grants even after replacement or resolution.
:::

:::definition "sqlite-recoverable-grants" (parent := "sql-backend") (uses := "recoverable-completion-store") (lean := "Hydra.Completion.SQLite.openRecoverableStore")
SQLite exposes the same recoverable operations through a local database. An immediate write transaction records the original receipt and advances the current assignment on a successful comparison. The adapter checks claimant and assignment in the transaction that resolves a proposal. Assignment stamps use canonical decimal text, and the descriptor is limited to 16 KiB of UTF-8. This mode uses a rollback journal with extra synchronization.
:::

The guarded adapter must establish {bpref "guarded-outcome-refinement"}[authorized resolution] across concurrent replacement and completion. The recoverable adapter also needs to establish {bpref "assignment-grant-recovery"}[receipt and dispatch recovery]. The fixtures exercise committed operations against a live writer. Both obligations require a precise account of which database failures preserve that history.

The native Lean gRPC fixture exposes reserve, grant, pending dispatch, resolve, and read through the recoverable store. A worker report carries its generation, claimant, and assignment in the {bpref "worker-completion-session"}[local session type]. The fixture supplies trusted identities, and the store compares them with the durable grant. Relating their RPC histories to the completion contract remains part of {bpref "completion-session-refinement"}[runtime refinement].

## Discover current grants

:::definition "sql-dispatch-discovery" (parent := "sql-backend") (uses := "current-grant-discovery-interface, postgres-recoverable-grants, sqlite-recoverable-grants") (lean := "Hydra.Completion.Postgres.openDispatchDiscovery, Hydra.Completion.SQLite.openDispatchDiscovery")
Each SQL adapter can enumerate generation keys that currently have a pending assignment with a recorded grant. The caller selects the configured ledger or the generations of one request. Results contain distinct keys in unspecified order. Terminal generations and reservations without grants are excluded. After discovery the runner reads the current dispatch for the chosen generation, since its grant can change between observations.
:::

## Completion with a unit-slot pool

:::definition "sql-unit-reserved-grants" (parent := "sql-backend") (uses := "unit-reserved-completion-store, atomic-reservation-and-grant") (lean := "Hydra.Completion.ReservedSQLite.openStore, Hydra.Completion.ReservedPostgres.openStore")
Each configured ledger owns one named pool with a fixed quota. Its reserved history is separate from the ordinary recoverable ledger, including when the two use the same numerical request keys. PostgreSQL serializes capacity changes at the pool row. SQLite uses an immediate write transaction. A fresh successful grant records the assignment and its unit hold together. A capacity refusal leaves the operation fresh. An exact retry of an earlier comparison returns its durable receipt even while the pool is full.
Authority reads recover the current or terminal assignment for one generation, including the predecessor after a pending assignment has settled. The held inventory separately observes all outstanding holds, including superseded assignments and resolved generations. Discovery and dispatch require a current pending assignment with a hold. Settlement releases the exact attempt's hold and preserves the recorded authority. The trusted caller must establish that the work charged to that hold has stopped.
The historical receipt lookup reads one operation in the configured authority and applies the same exact comparison as replay, including claimant mismatch and descriptor conflict. It can observe a prior grant after the hold is settled. It performs no comparison for new work and leaves capacity unchanged.
Pinned SQL probes exercised competing grants, independent ledgers, receipt replay, takeover, and exact settlement. The {ref "verification"}[reserved-grants VM fixture] also exercises contention for one slot, recovery after a lost grant reply, and reads of settled pending authority on both engines. The pool bounds held slots. Repeated physical invocations under one grant can consume separate resources, so a bound on physical work needs corresponding launch or accounting guarantees. Relating the SQL operations and failures to the abstract reservation history remains a backend refinement obligation.
:::

## Caller-side grant proposals

:::definition "sqlite-grant-proposal-journal" (parent := "sql-backend") (uses := "grant-proposal-journal-interface") (lean := "Hydra.Controller.SQLiteGrantProposalJournal.openJournal")
SQLite stores the original generation, operation, claimant, expected assignment, and descriptor under a caller-supplied scope. Reopening the same file and scope recovers the exact pending call or its settled receipt. A changed call at that identity conflicts. Settlement accepts a recorded comparison associated with the exact call by the trusted caller. Capacity refusals leave the call pending.

The pinned SQLite probe reopened a prepared call in a fresh process, committed its grant against a separate authority ledger, and killed that process before it recorded settlement. A fresh caller recovered the full original call, retried it against the same authority, and settled the recovered receipt. The probe also exercised scope isolation and conflicts on changed calls and receipts. The storage interpretation for concurrent calls and failures remains open.
:::

# Committed completion journal

:::group "completion-journal-representation"
Completion journal representation
:::

:::theorem "completion-journal-refinement" (parent := "completion-journal-representation") (uses := "grant-receipt-replay") (lean := "Hydra.Completion.Journal.commit_refines, Hydra.Completion.Journal.replay_grant_of_append")
A finite sequence of committed commands provides another representation of the recoverable authority state. Interpreting a committed append produces the same reply and next state as executing the command on the interpreted state. Recovering an extension of the journal preserves the original receipt for an exact grant retry. A storage adapter still has to establish which appends commit, which observations see them, and which appends survive failure.
:::

:::theorem "completion-journal-refusal-counterexample" (parent := "completion-journal-representation") (uses := "completion-journal-refinement") (lean := "Hydra.Completion.Journal.forgetting_refusals_changes_retry")
Two recovered histories have the same pending observation and no pending dispatch. One recorded a refused grant before reservation. Repeating that grant returns the original refusal in that history and grants an assignment in the history that omitted the refusal.
:::

# Reservation authority variants

## Prepared placement retirement

:::definition "sqlite-prepared-placement-retirement" (parent := "sql-backend") (uses := "sql-unit-reserved-grants, prepared-placement-policy-change") (lean := "Hydra.Completion.ReservedSQLite.Retirement.openStore, Hydra.Completion.ReservedSQLite.Retirement.Ledger.retire, Hydra.Completion.ReservedSQLite.Retirement.Ledger.observe, Hydra.Completion.ReservedSQLite.Retirement.Ledger.submit")
The opt-in SQLite port binds retirement and grant comparisons to the same operation key and writer transaction. It stores one exact retirement only where there is no comparison, and returns an existing comparison with its original result. Typed replies distinguish retirement from a recorded rejection. A database insertion guard also fences a delayed grant sent through the ordinary reserved port after an exact retirement. Trusted callers supply current permission for a fresh retirement.

The separate-process fixture stages both orders on a one-slot ledger, leaves the winning reply out of the caller's journal, and reopens the authority to observe the original decision. It checks that retirement permits a separately keyed alternative and that the original grant keeps its dispatch and allocation when it wins. Dynamic fleet enrollment and a caller journal that archives retirement remain open.
:::

## Completion with named capacities

:::definition "sqlite-named-capacity-ledger" (parent := "sql-backend") (uses := "named-capacity-headroom, atomic-reservation-and-grant") (lean := "Hydra.Completion.ResourceReservedSQLite.openStore, Hydra.Completion.ResourceReservation.Binding.encode, Hydra.Completion.ResourceReservation.Store.capacity")
This SQLite adapter provisions immutable named limits in a separate reservation history. A fresh grant checks all demanded resources in one writer transaction and commits the comparison and its exact charge rows together. Named charge order does not affect the encoded proposal. Changing a demand at the same operation conflicts with its retained comparison. Capacity observations count current, superseded, and logically resolved assignments while their holds remain. Exact release clears the charge for one assignment.

The SQLite fixture races two separate worker offers that share one I/O quota. It checks capacity refusal without partial charges, replay, exact release after takeover, and arithmetic at the largest supported signed quantity. The adapter requires one protected SQLite authority. A PostgreSQL vector implementation and correspondence across writer promotion remain open.
:::

# Evidence-bearing completion

:::definition "sqlite-evidenced-completion" (parent := "sql-backend") (uses := "evidenced-completion-store, guarded-completion-store") (lean := "Hydra.Completion.SQLiteEvidence.openStore, Hydra.Controller.Recoverable.runEvidenced")
The runner can submit a full evidenced decision through the existing guarded execution path. In the SQLite evidence history a terminal success and its exact opaque reference commit in the same update. Exact retry recovers the decision. A changed reference conflicts, and a stale assignment cannot resolve the request. The deployment retains the referenced record. General SQLite history refinement remains open.
:::

:::definition "sqlite-reserved-evidence" (parent := "sql-backend") (uses := "reserved-evidence-store") (lean := "Hydra.Completion.ReservedSQLite.openEvidenceStore")
The SQLite adapter keeps the unit pool, exact grants, and terminal history in one ledger. Competing connections compare capacity and record grants in transactions. Guarded resolution records the outcome and reference together without changing a hold. Exact settlement keeps the original terminal reference observable. Its dedicated tables leave existing status-only and unreserved evidence histories intact. Active work needs an explicit migration or retirement before changing authorities. SQLite history refinement and the composition with a release policy remain open.
:::

:::definition "shared-evidenced-realization-lease" (parent := "jobset-web-implementation") (uses := "sqlite-reserved-evidence, durable-worker-launch-permission") (lean := "Hydra.Controller.SharedRealization.openEvidenceSQLite, Hydra.Controller.SharedRealization.Pool.recoverCompleted")
The evidenced shared realization pool opens matching grant and launch namespaces. An exact held grant provides launch authority once. A replacement can recover an already claimed dispatch and complete settlement from prepared evidence without receiving another launch permission. A missing or inaccessible preparation cannot justify completion. Presenting evidence still requires the caller to have observed the end of the same issued realization call.
:::

The {bpref "evidenced-terminal-history"}[checked model] binds an immutable success reference in the guarded completion transition. Its {bpref "evidenced-completion-store"}[opt-in signature] can read that reference and project it to the ordinary completion status. When the reference names an external record, preserving access to that record is a separate deployment requirement. Later availability and retention need evidence for the requested observation or interval.
