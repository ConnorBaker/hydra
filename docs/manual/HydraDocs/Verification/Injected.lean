import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Local checks with injected dependencies" =>
%%%
tag := "local-injected-checks"
%%%

Use {ref "check-registry-fork"}[interrupted page delivery] to test what survives a retry and {ref "check-notification-inbox"}[the inbox tests] to trace an acknowledgement. Check the setup for each case. Some substitute one dependency while running real stores, servers or guests.

A focused Lean run of the {bpref "controller-with-evaluator"}[backend-driven controller] uses an alternate typed evaluator. It starts work from an accepted report before allowing the invocation to finish. The run checks suppression of duplicate dispatch, retention of diagnostics and accepted reports across late failure, and separate evaluation and work outcomes.

`lean-tests/DurableEvaluator.lean` registers a trigger in SQLite and attaches a typed provider through the {bpref "durable-jobset-evaluator-adapter"}[ordinary jobset evaluator session]. The fixture withholds its seal until a realization has been registered.

It checks that equal logical reports and unselected reports add no registrations, and that the evaluation's late failure leaves the first request visible. A reopened trigger registry and session recover the exact key without restarting the producer. A journal with a different source binding cannot supply the run's status.

A focused Lean run of the {bpref "recoverable-generation-runner"}[recoverable runner] uses an in-memory instance of the grant model, including a structured work descriptor. It exercises missing or rejected evidence, worker and checker errors, replacement during execution, and a lost reply after a simulated commit. This checks the control path with the supplied evidence policy. The SQL scenarios above exercise persistence directly through the store interface.

# Replay a missing answer against competing registry histories
%%%
tag := "check-registry-fork"
%%%

The `lean-laws` check runs the {bpref "realization-registration-recovery"}[registration reference test] in `lean-tests/RealizationHandoff.lean`. It loses a wakeup and a registration reply, then recovers the same citation and generation. Model-backed realization succeeds while the evaluator remains open and stays recorded after the evaluator fails. `lean-tests/ReportMaterialization.lean` checks that exact replay recovers the same keys after a lost registration reply, notifies dispatch of the recovered receipt, and advances the cursor once.

Moving a contradictory report across a page boundary preserves the earlier receipt notifications and rejects report accounting with either page size. A later report may permute the entries of the same output mapping. Changing an output path or changing the retained record at an existing ordinal still fails. The same materializer also consumes a typed journal fixture without Iets records.

For an {bpref "ordered-runtime-lost-reply"}[unanswered registration], the same fixture interrupts the second selection on row zero, once before and once after the in-memory registry commits. Both runs report the same error, return only the `out` receipt and keep the original checkpoint. Neither reaches the third selection or the contradictory next row.

With fresh allocation disabled, `out` replays in both registries. Only the committed case can also replay `debug`. The separate {bpref "ordered-runtime-resumed"}[retry theorem] relates a successful step to the interrupted prefix under explicit hypotheses about repeated rows and preserved registry bindings.

`RegistryFork.lean` tests why the {bpref "ordered-runtime-hidden-receipt"}[lost receipt guarantee] needs a continuous history. After two `out` receipts for request 3, the test copies the SQLite registry. It then commits `debug` as request 4 and drops the reply.

Reopening the original registry and restoring the pre-commit snapshot give indistinguishable retry results. Both return `out` twice at 3 and `debug` at 4, propose cursor 1 and finish with the same inventory. Only the intact branch still has 4 before retry. The {bpref "ordered-runtime-inventory"}[continuity check] detects the loss between the committed and rolled-back inventories. Comparing just the committed and final inventories misses it.

A third branch assigns 4 to `extra` and 5 to `debug`. It extends the common prefix but fails the continuity check against the committed inventory even before retry, when both high-water marks are 4. Before each retry `Inventory.confirm` rereads the current registry for `debug` at request 4, generation 0. Only the intact history confirms it.

A boundary case accepts a single binding at the last `UInt64` key, rejects a duplicate row and checks exhaustion on a different intent.

A separate {bpref "ordered-runtime-page"}[checkpoint case] in `ReportMaterialization.lean` starts at cursor 1. It selects the same output twice and interrupts the page notification after both receipt callbacks. The consumer must return the previous checkpoint. With the original registry, the {bpref "ordered-runtime-retry"}[retry] must deliver the same intent and registration key twice more without allocating another key.

Two controls replace the registry with an empty one. One allocates a different key and one allocates the original number again. The driver checks the allocation cursor and stored bindings to distinguish these cases. All three retries advance to cursor 3 and recover the evaluator's late failure. The empty terminal page adds no notification.

# Recover evidence and publication across processes

The evidenced completion check drives the runner against pinned SQLite and loses the reply after committing a success reference. An independent process recovers the exact bytes. Competing evidence and assignment replacement races admit legal outcomes. The live admission check uses separate work classes and one real slot pool. It recovers an uncertain grant, rechecks capacity after a competitor claims the last slot, and later retries the exact prepared operation.

The {bpref "retained-publication-runner"}[retained publication] cases lose the preparation and completion replies and reopen the original binding without repeating the work. A private Nix store exercises transitive garbage collection protection, release, a late GC-root installation attempt, and stale-reference rejection after replacing the registry. The store and trust configuration stay fixed for each authority during the test.

Two Lean processes exercise the {bpref "gateway-retained-publication"}[gateway publication adapter] with pinned SQLite and separate private Nix stores. The fixture injects a checked build report, rejects a mismatched accepted output, verifies the copied closure, and reopens the historical success and exact published path. Removing the managed root leaves historical success visible and withdraws the current path. The SQLite registry refuses another completion policy or a different destination binding on reopen.

The same fixture runs the combined reservation and publication policy in a separate registry. It compares the typed work descriptor with the previous byte encoding and keeps the existing grant readable. The first process rejects a different checked realization before any artifact reaches the destination.

It then verifies the correct receiving closure and persists the preparation while leaving the decision pending and the only slot held. A cold process rejects a different report ordinal, recovers the original preparation, commits the exact success reference, and releases the slot without issuing the build again. A claim without a prepared result supplies no settlement evidence. The fixture supplies checked worker reports.

The cold process also serves the configured remote gateway over loopback HTTP. A client checks historical success, the exact output path, and current verified retention. After unlinking the indirect GC root while the artifact bytes remain readable, the same route still reports historical success and the named destination.

It withholds the output path and reports that current retention could not be confirmed. The Perl template fixture `gateway-publication.t` separately checks both renderings and distinguishes the worker from the publication destination.

The `NativeWorkerGateway.py --published` case exercises the {bpref "web-dynamic-worker-realization"}[native worker route] with a synthetic producer that waits after one report. The test withholds the native worker's reply after SQLite records success, kills the gateway and stops the worker. It checks that no publication row, managed root or receiving file exists yet.

While the journal remains open, a replacement gateway must show the successful build and retained output path with the run and evaluation still pending. Before releasing the producer, the driver compares the NAR hashes, sizes and references of the two-path closure in both stores and reads the received output and its referenced input.

After the seal, replaying the trigger must recover the original run. The driver checks for one producer invocation, one success receipt and one build invocation. Deleting the source output leaves publication visible. Removing the destination's GC root and reopening the gateway must hide the path while preserving historical success, even though the bytes remain readable. The test exercises a direct worker and supplies no evidence that its descendants have stopped.

# Change retention authorities and routes

The {bpref "sqlite-retention-authority"}[managed retention] fixture tries to retire work before and after grant replacement, races hold admission against retirement, and reopens a durable hold. It checks that a delayed completion, confirmation, or hold cannot cross its fence.

The {bpref "managed-nix-publication"}[private Nix store scenario] loses a staging reply before any root is installed, then replays the same preparation. Collection respects the active hold and a separate root. The fixture recovers a lost release reply, releases the separate root, and observes collection. Historical success still cites the original reference.

The same route fixture runs against the {bpref "sqlite-promotion-route"}[SQLite] and {bpref "postgres-route-authority"}[PostgreSQL] authorities. It compares every reply and a separate reader's snapshot with the Lean ledger through 18 generated histories of 20 commands each. It varies epoch size, watermark size, and reuse of the writer address across epochs.

It checks long scope and operation identities and a receipt whose transaction exceeds the command argument limit. It also restarts Lean processes with a pending and a published operation, races competing reservations, and races two installations of the same request with different valid evidence. The general refinements remain open. See the {bpref "sqlite-promotion-route-refinement"}[SQLite] and {bpref "postgres-route-provider-refinement"}[PostgreSQL] obligations.

## Recover a route after writer loss

The independent route composition fixture starts three private PostgreSQL processes. It provisions through the promotion CLI and configures the same external provider used by gateway and worker code. It rejects a route service aliased to the data cluster, wrong cluster or database identity, conflicting provider options, and a launch pool opened under another authority. After fencing the old writer a fresh client still observes the pending route while the old endpoint is down.

A coordinator publishes from the candidate's applied cutoff while the fixture drops the reply. Fresh CLI invocations recover the first receipt and release the staged writer. A separate process decodes the prepared executor descriptor and recovers its exact consumed launch on the successor. Restarting the old data writer exposes its stale snapshot to the test's independent SQL query while the epoch gate refuses that observation through the adapter. The focused run covers process and endpoint loss.

The four-guest `postgres-external-route-gateway` case passed with application binaries built by pinned Lake and installed in a Nix wrapper. The route authority ran on a separate guest from both data writers. The two gateways and managed worker shared the fourth guest. The test crashed the old data guest after the exact close and cutoff had applied.

The gateways recovered the original trigger, and the managed worker finished the original build while that guest stayed down. The restarted old writer still held the stale claim and rejected access through its closed epoch. This case covers loss of a data-writer guest after the cooperative close. Failover of the route authority, ingress redundancy, and loss of the writer before closure require separate cases.

In a private PostgreSQL primary and standby, the {bpref "promotion-coordinator-guard"}[Lean coordinator] waits for replay through the fenced final watermark, recovers lost activation and route-install replies, and rejects stale application reads and writes even after the old primary restarts. The fixture controls the physical replication pair and fences one application role with persistent access rules.

# Reconcile a missed notification
%%%
tag := "check-notification-inbox"
%%%

The notification check reconciles a complete injected inventory with duplicate and missing hints and lost delivery and acknowledgement replies. The capability workflow check rejects incomplete generated selections and preserves a checked selection across a failed destination observation. The publication proof fixtures reject incompatible provenance and observations from separate destination snapshots.

In `NotificationInbox.lean`, two {bpref "notification-subscriber-recovery"}[subscribers] receive equal payloads for one event. Every sweep runs without hints. The first inbox commits a deposit before its reply is lost. The sender commits the second acknowledgement before losing that reply too. Both calls report errors. After reopening SQLite, only the first subscriber should receive a retry. The inbox must replay its receipt without undoing a downstream acknowledgement. Each inbox must have one admission and the sender must retain both receipts.

# Verify inputs and resume a gated evaluation

In a focused pinned Nix probe the verified transfer accepts a signed closure copied into an empty store. A second destination already has the same selected path and root NAR but a dependency with different bytes. Nix copy can leave the destination's existing dependency in place. The checker rejects that receiving closure when the request requires the exact origin identities.

The Linux `lean-laws` {bpref "nix-verified-derivation-replica"}[replica fixture] records an attributed job from stock Nix evaluation and verifies its signed derivation closure while the primary store is available. It moves the primary directory away and prevents its selector from reopening before staging begins. The report replays with its original attempt, binding, ordinal, and name.

A replica with an unchanged registration table and corrupted dependency bytes is rejected before copy. The destination check also rejects a worker with corrupted bytes already registered there. The clean worker verifies the closure from a healthy replica and realizes the selected output while the original selector remains unavailable.

The same fixture uses distinct `hydra-run` processes to exercise the {bpref "nix-durable-derivation-origin"}[SQLite origin witness]. The first process stores the checked closure from the primary with an attributed admission. After losing the primary, later processes refuse a missing witness, a different invocation with the same derivation and output, and reassignment of the protected registry to a replica.

An exact recording retry leaves the original witness intact. A cold worker rejects a corrupt candidate and realizes the selected output through a healthy replica. The stored metadata and admission are byte-for-byte unchanged. The stores have isolated roots on one host. The deployment supplies storage durability and protection against collection.

A gated evaluation in `nixos-tests/lean-denotation.lean` makes its first committed report readable while the producer waits. An open retry starts no second producer. After its SQLite seal commits and the test drops the receipt, a reopened reader recovers the exact seal.

The injected completion authority rejects a proposal from the superseded assignment, and the replacement resolves with a fresh attempt. In the failure cases, the caller can abstain, a stale assignment cannot commit its classified failure, and a current failure can commit while the runner reports an uncertain receipt. The fixture observes the journal seal and the guarded completion decision separately.

# Check which adapters the portable modules import

`PortableImports.lean` examines the transitive imports of selected queue, evaluation and forecast modules, including private dependencies. It rejects five named adapters for Linux cgroups, systemd telemetry, managed Iets execution and sampling, and Nix execution. This checks a specific dependency boundary. It does not establish portability of the entire runtime.

`EvaluatorProfileConfig.lean` checks the combined import closure of evaluation prelaunch and recovery against six named modules for concrete profiles, producers, input staging and Nix. It decodes a retained UTF-8 grant, checks the attributed source and passes the expected rejection bytes to a substitute journal. A changed profile or a 31-byte operation token must fail validation. This checks example bytes and imports without exercising durable storage.
