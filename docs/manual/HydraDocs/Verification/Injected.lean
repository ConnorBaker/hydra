import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Local checks with injected dependencies" =>
%%%
tag := "local-injected-checks"
%%%

The fixtures vary one or more dependencies. {ref "check-registry-fork"}[Registry histories] isolate recovery after a lost reply. {ref "check-notification-inbox"}[Inbox histories] separate delivery from acknowledgement.

:::table +header
* * Fixture
  * Required observation
* * {bpref "single-job-controller"}[Controller] with alternate typed evaluator
  * Accepted work starts before finish. Duplicate dispatch is suppressed. Reports and diagnostics survive late failure. Evaluation and work outcomes remain distinct.
* * `lean-tests/gateways/DurableEvaluator.lean` with SQLite trigger and typed {bpref "durable-jobset-evaluator-adapter"}[provider]
  * Register realization before seal. Equal logical reports and unselected reports add nothing. Late failure preserves the first request. Reopen registry and session to recover its exact key without producer restart. A different source binding cannot supply status.
* * {bpref "recoverable-generation-runner"}[Runner] with in-memory grants and structured work descriptor
  * Exercise missing or rejected evidence, worker and checker errors, replacement during execution and lost reply after simulated commit. This checks control under the supplied policy. SQL fixtures check persistence.
:::

# Replay a missing answer against competing registry histories
%%%
tag := "check-registry-fork"
%%%

In `lean-laws`, `lean-tests/gateways/RealizationHandoff.lean` tests {bpref "named-report-checkpoint"}[registration recovery]. Losing a wakeup and registration reply preserves citation and generation. Model realization succeeds before evaluation closes and survives its failure.

`RealizationRegistryRecovery.lean` runs one ordered registration history against SQLite and PostgreSQL with the same Lean model as an oracle. Drop a reply after the first commit and register the next citation. After PostgreSQL restarts immediately and SQLite reopens in a fresh process, require the exact inventory before replay. Exact retries preserve both keys, changed ordinals or evidence conflict, and exhaustion refuses fresh origins.

`lean-tests/control/ReportMaterialization.lean` recovers exact keys after reply loss, notifies dispatch and advances the cursor once. Earlier receipts remain notified when a contradiction moves across a page boundary. Both page sizes reject accounting. Later reports may reorder output entries. Changing a path or replacing a retained record at its ordinal fails. The materializer also accepts a typed journal without Iets records.

* {bpref "ordered-runtime-retry"}[Interrupted selection]. Interrupt row zero's second selection immediately before or after in-memory commit. Both runs return the same error, only the `out` receipt and the original checkpoint. Neither reaches selection three or the contradictory next row.
* {bpref "ordered-runtime-retry"}[Resumption]. With fresh allocation disabled both replay `out`. Only the committed case replays `debug`. The retry theorem relates a successful step to the interrupted prefix given repeated rows and preserved registry bindings.

`RegistryFork.lean` tests the history premise of {bpref "ordered-runtime-retry"}[lost receipt recovery]. Snapshot SQLite after two `out` receipts at request 3. Commit `debug` at 4 and drop its reply. Before each retry, `Inventory.confirm` looks for `debug` at 4, generation 0.

:::table +header
* * History
  * Before retry
  * Retry
* * Intact
  * Confirms 4
  * Returns `out` twice at 3 and `debug` at 4
* * Restored snapshot
  * Missing 4
  * Same receipts, proposed cursor 1 and final inventory as intact history
* * Divergent
  * `extra` at 4
  * `debug` at 5
:::

The {bpref "ordered-runtime-retry"}[continuity check] detects rollback and divergence against committed inventory before retry, even with equal high-water marks of 4 in the divergent case. Comparing committed and final inventories alone misses rollback. At the last `UInt64` key, one binding succeeds, a duplicate row fails and a different intent exhausts allocation.

The {bpref "ordered-runtime-retry"}[page check] in `ReportMaterialization.lean` selects one output twice at cursor 1. Interrupting page notification after both receipt callbacks returns checkpoint 1.

* Original registry. {bpref "ordered-runtime-retry"}[Retry] delivers the same intent and key twice more without allocation.
* Empty replacements. One allocates a different key, one reuses the number. Allocation cursor and stored bindings distinguish the histories.
* All three retries reach cursor 3 and recover late evaluator failure. The empty terminal page adds no notification.

# Recover evidence and publication across processes

* Evidenced completion. Drop the reply after committing a success reference in pinned SQLite. An independent process recovers exact bytes. Competing evidence and replacement races must yield legal decisions.
* Live admission. Separate work classes share one slot pool. Recover an uncertain grant, recheck capacity after a competitor takes the last slot and retry the exact prepared operation.
* {bpref "recoverable-generation-runner"}[Retained publication]. Lost preparation and completion replies reopen the original binding without repeating work. A private Nix store tests transitive GC protection, release, late root installation and stale-reference rejection after registry replacement. Each authority keeps fixed store and trust settings.

Two Lean processes test the {bpref "web-native-worker-realization"}[gateway adapter] with injected checked reports, pinned SQLite and separate private Nix stores.

:::table +header
* * Policy or interface
  * Checks
* * Publication
  * Reject mismatched accepted output. Verify copied closure. Reopen historical success and exact path. Removing the managed root withdraws only the path. Reject changed completion policy or destination binding on reopen.
* * Reservation with publication, separate registry
  * Compare typed descriptor with prior encoding and read existing grant. Reject a different realization before transfer. Verify receiving closure, persist preparation and keep decision pending with sole slot held.
* * Cold recovery
  * Reject changed report ordinal. Recover preparation, commit exact success reference and release slot without rebuilding. A claim alone provides no settlement evidence.
* * Loopback HTTP from cold process
  * Show success, exact path and verified retention. Unlink indirect root while bytes remain readable. Keep historical success and named destination, hide path and report unconfirmed retention.
:::

`gateway-publication.t` checks the Perl template. A {bpref "native-http-historical-publication"}[recorded path] can outlive the output. The template names the destination separately from the worker and keeps the {bpref "native-http-historical-publication"}[retention check] separate from diagnostics. The page does not test the reader’s access to the files or establish a {bpref "native-http-historical-publication"}[joint observation] across outputs.

## Retain a published output after gateway replacement
%%%
tag := "retained-publication-check"
%%%

```
nix build -L --no-link .#checks.x86_64-linux.lean-laws.tests.retained-publication
```

This Linux check runs the same `NativeWorkerGateway.py --published` cases as `lean-laws`. Both exercise the {bpref "web-native-worker-realization"}[native worker route] with the packaged gateway, evaluator and worker, local SQLite and private Nix stores. The {ref "native-joint-history-check"}[two-output case] checks both paths together at one receiver.

The single-output case submits one job at a time with one evaluator slot and gates the synthetic producer after one report. At producer entry and immediately before each Nix build, the scripts record the sole pending grant holding a slot. The worker grant must also have a claimed launch. Compare those records with the registered operation, journal source, report, selected derivation and output, terminal receipt and original grant. Check that each evaluator slot is released. These samples rely on serialized submissions.

1. Withhold the worker reply after SQLite records success. Kill gateway and stop worker. Require absence of publication row, managed root and receiving file.
2. Before producer release, the replacement gateway must show success and retained path while run and evaluation remain pending. Compare NAR hashes, sizes and references for both paths across stores. Read received output and referenced input.
3. After seal, trigger replay recovers the original run with one producer invocation, success receipt and build invocation each. Deleting source output preserves publication. Removing the destination root and reopening hides the path while success and readable bytes persist. Direct execution leaves descendant shutdown unverified.
4. Submit a third run that reports the same output and bytes as the first. Compare each run’s registration, grant, execution and independent retention record. Stop the replacement worker, delete the recreated source output and reopen the gateway. Replay of the first token preserves its original run and the third stays latest. The first run hides the path after losing its own root, while the third still shows the same path under its own retention. Crossing their epoch and run identifiers returns no run.
5. Give the first run the third run’s live retention reference without changing the terminal receipts. Its history must now report verification failure and hide the path. The third run must keep its path. Restore the first reference and require unconfirmed retention again. Compare both receiving files and the recursive closure with the original observation.
6. Keep the third root live and replace both stored copies of its receipt with the first receipt in one SQLite transaction. The third historical GET must still show success, with unconfirmed retention and no worker or path. Restore both copies, replay the third trigger and check that the original run shows the same worker and path. Neither replay may add a launch.

# Change retention authorities and routes

* {bpref "nix-retention-registry"}[Managed retention]. Attempt retirement before and after grant replacement, race hold admission against retirement and reopen a durable hold. Delayed completion, confirmation and hold cannot cross the fence.
* {bpref "nix-retention-registry"}[Private Nix store]. Lose staging reply before root installation and replay preparation. Active hold and independent root protect against collection. Recover lost release reply, release separate root and observe collection. Historical success retains the original reference.
* Route authorities. Compare every reply and an independent reader's snapshot against the Lean ledger for {bpref "sqlite-promotion-route-refinement"}[SQLite] and {bpref "postgres-route-authority"}[PostgreSQL] over 18 generated histories of 20 commands each. Vary epoch and watermark sizes and reuse writer addresses across epochs.

Route controls include long scope and operation identities, a receipt transaction exceeding command argument limits, process restarts with pending and published operations, competing reservations and competing installations with different valid evidence for one request. Both the {bpref "sqlite-promotion-route-refinement"}[SQLite proof] and the {bpref "postgres-route-provider-refinement"}[PostgreSQL proof] require faithful transactions and one retained history.

## Recover a route after writer loss

Four private PostgreSQL processes test the promotion CLI with the external provider used by gateway and worker. Reject a route service aliased to the data cluster, wrong cluster or database identity, conflicting provider options and a launch pool bound to another authority.

1. Pause data replay after the base backup. Through the {bpref "postgres-routed-transaction"}[routed client] at epoch zero, register a trigger and bind one selection to the sole realization key. Save the invocation outside PostgreSQL. Verify lookup, a one-row page and exact intent inventory. Independent SQL sees both rows on the writer and neither on the standby.
2. Fence the writer and take its endpoint down. A fresh client sees the pending route. Pause replay on the independent route standby. Publish from the data candidate's applied cutoff and discard the reply. Wait for the route standby to receive the publication WAL, then stop the route primary and leave it down. The promotion guard refuses while replay remains behind the cutoff.
3. Resume replay and verify the cutoff before promoting the route standby. The unchanged libpq service selects the new writable route endpoint. Recover the exact first receipt and release the staged data writer. At epoch one, before retrying either registration, compare the lookup and page to the original submission, binding and saved attempt. Check the entire realization inventory, including ordinal, evidence and key. These reads use separate transactions.
4. A changed submission conflicts. An exact retry with a new candidate returns the original binding. Changed ordinal or evidence conflicts, and the original intent replays at exhaustion. Another jobset with the same trigger gets a higher invocation from this PostgreSQL sequence but cannot reuse the realization key. The detached client recovers its consumed launch. A writable cluster with the same database name at the retired route endpoint fails the system identity check.
5. Restart the former data writer. Independent SQL sees one trigger there and two on the successor. The epoch gate refuses the stale writer. A fresh routed lookup recovers the second invocation.

This case checks {bpref "protected-registration-read"}[protected replay] for one controlled handoff. The driver controls both promotions. The {bpref "postgres-route-provider-refinement"}[route proof] requires the protected prefix and writer exclusion that the driver supplies. General {bpref "native-trigger-registry-refinement"}[handler and history correspondence] is proved in Lean under its stated assumptions.

The five-guest `postgres-external-route-gateway` test loses the route primary *before* route publication. The route and data clusters each have a primary and a standby. Two gateways and a managed worker share the fifth guest.

1. Pause data replay and route replay before reserving the handoff. Close the data writer. Verify the pending reservation has the requested scope, operation, predecessor and watermark, with no receipt.
2. Crash the route primary after its standby receives the reservation WAL. Refuse promotion until replay reaches the cutoff. While the route service has no writable endpoint, the promotion CLI fails and the original builder still holds its slot.
3. Promote the route standby and compare both route and operation rows with the saved reservation. Reject a changed request under the same key and a rival operation. An exact retry reaches the data replay check and fails there. The closed writer rejects admission and the peer gateway returns no trigger receipt.
4. Compare the applied close record on the data standby with the closed writer’s record. Crash the writer, then crash and reboot the standby from its retained disk. Before promotion, check its cluster, timeline, replay position and exact closed gate. The route reservation and held grant must be unchanged. Check the original gated builder and one dispatch.
5. Complete promotion, discard the CLI reply and compare retries with the independently read receipt. Its fence must record the exact data cutoff, which advanced beyond the reserved watermark. Both gateways recover the original run. A second jobset sharing the slot cannot launch until the first action joins. After the old data writer restarts, check both run IDs and verify that only the successor recorded settlement.

The test driver controls the crashes, reboot and promotions. The route primary stays down. The companion `postgres-external-evidenced-worker-gateway` test loses it *after* route publication and checks the retained result. Neither test establishes automatic fencing, progress during a route outage or redundant ingress.

On a private PostgreSQL primary and standby, the {bpref "protected-authority-promotion-history"}[Lean coordinator] waits for replay through the fenced final watermark, recovers lost activation and route installation replies and rejects stale application reads and writes after primary restart. The fixture controls physical replication and fences one application role with persistent access rules.

# Reconcile a missed notification
%%%
tag := "check-notification-inbox"
%%%

The notification test reconciles complete injected inventory despite duplicate or missing hints and lost delivery and acknowledgement replies.

In `NotificationInbox.lean`, two {bpref "notification-subscriber-recovery"}[subscribers] receive equal payloads for one event. Every sweep omits hints. Both initial calls report errors.

:::table +header
* * Lost reply
  * After reopening SQLite
* * First inbox committed deposit
  * Retry only this subscriber. Replay receipt without undoing downstream acknowledgement.
* * Sender committed second acknowledgement
  * No retry. Require one admission per inbox and both sender receipts.
:::

Two independent {bpref "delivery-record-refinement"}[publishers] use local event 5 with separate sender journals and one shared inbox. For each publisher, interrupt the acknowledgement write and retry without wake-ups. Both record receipts for one inbox admission. Pairing the publishing authority with its local event gives two admissions.

Two independent sender and subscriber histories run the same build decisions. Polling alone and reordered duplicate hints give different admission orders. In each history lose one delivery reply after admission and one acknowledgement reply after commitment. On reopening, both have the same exact pending decision and durable receipts. Reconcile the pending decision and admit a fresh invocation without hints. This compares retained inbox admissions and leaves later subscriber effects to their own contract.

A second pair lets the first sender acknowledgement commit, loses its reply and blocks the next write. Both occurrences report the same error in both runs. Repeated hints reverse which receipt survives, although both inbox deposits succeeded. Reopen the pinned histories and retry only the remaining occurrence, once with no hints and once with stale hints. Both runs recover the same exact sender receipts without duplicate admission, as in {bpref "notification-backend-refinement"}[replay of the remaining inventory]. The fixture injects occurrence IDs directly into reconciliation. The gateway supplies no IDs. Its optional file hints only shorten the wait between passes.

Capability checks reject incomplete generated selections and preserve checked selection across failed destination observation. Publication proof fixtures reject incompatible provenance and mixed destination snapshots.

## Compare durable notification stores
%%%
tag := "check-notification-providers"
%%%

`NotificationProviders.lean` pairs a SQLite sender with a PostgreSQL inbox and a PostgreSQL sender with a SQLite inbox. In each pairing the fixture simulates reply loss after one inbox admission and a different sender acknowledgement. After an immediate PostgreSQL restart, reopen both journals by identity and retry only the sender's remaining occurrence. Check both sender receipts and the inbox's original consumer receipt. Reject a changed destination, payload, receipt or PostgreSQL history identity. Admit a fresh occurrence to the inbox with no hints.

For the {bpref "notification-subscriber-recovery"}[interrupted command], use a SQLite inbox with each sender provider. A test executable pauses one worker before sending the SQLite insert or after the real client exits successfully with `recorded`. Before any peer write, read the inbox independently and check that the sender still owes the exact occurrence. Run the peer sweep while the first worker remains blocked. Check that only the unsent case produces a fresh deposit and that both peers record a fresh sender acknowledgement. Release the first worker and require the same exit status 75 in both cases.

Use distinct subscriber generations for these controls. Save a separate consumer receipt. Reopen by identity after the PostgreSQL restart. The sweep must find an empty sender queue. Deliver the original occurrence directly and require replay with the exact returned row. Substituting the consumer receipt as the payload must conflict. Check both receipts and the inbox queue again. The fixture logs the underlying deposit replies. The proof assumes the correspondence of those calls with the protected histories.

The same fixture runs the gateway’s subscriber callback with all four choices of sender and inbox. Each pair starts with two fresh journals and uses the same publisher name, events, subscriber generations, payloads and failure points. The checks below apply independently to each pair.

For the first verified admission, the sender fails before writing. For the second, it loses the reply after committing. Both report the same error. After the restart, only the first occurrence reaches the inbox again. Its binding replays and its downstream receipt survives. The next sweep is empty. Before verification the fixture appends a line to a separate file on each successful deposit or replay. It contains three lines for two admissions. An independent recipient must protect its own effect against retries.

Repeat the first event for a second subscriber generation. Lose the confirming inbox lookup reply after admission, let the consumer finish, then restart. For four sweeps alternate between a verified replay followed by sender failure and an inbox failure with a ready sender. Each sweep must leave the exact sender occurrence pending and the consumer receipt intact. Then pause a worker at the verified submission. A replacement reopens both journals, verifies the replay and records the sender receipt. The paused worker resumes and gets a replay. Check the retained sender and inbox entries and an empty subsequent sweep.

For another event, deliberately violate the {bpref "notification-backend-refinement"}[service law] assumption on competing writers. After verification, let a writer submit the first event as the second event’s receipt. The correct submission conflicts. The inbox still verifies the second event, its sender inventory is empty and the exact retention check fails. A separate reconciliation with duplicate stale hints also returns no attempts. A wake can prompt a sweep, but only a pending inventory entry supplies work.

Redirect one endpoint of an earlier pairing to the corresponding journal in another pairing, keeping the original identity. The gateway must refuse even when that journal holds the same decisions. Check both sender and inbox redirection before and after restart.

The check uses independently retained histories. Distinct histories can have different receipts, and a copy can preserve an identity while rolling back its contents. The deployment must fence stale copies and preserve the observed prefix.

The packaged fixture passed seed and recovery for all four provider pairings on one host. SQLite 3.54.1 and PostgreSQL used retained journals. PostgreSQL shut down immediately and performed WAL recovery. In one new interleaving a verified submission pauses, the consumer writes its independent receipt, and a peer commits the sender acknowledgement but loses the response. The next sweep refuses a healthy, unrelated inbox under the original pin. After restoring the inbox, the delayed submission replays the original receipt. Another subscriber remains pending.

`BuildNotificationJournals.lean` exercises the gateway's configured polling. It projects from SQLite registrations into a PostgreSQL sender with an initially unavailable SQLite inbox, then restarts polling and recovers the receipt. It also delivers through a SQLite sender and PostgreSQL inbox, and rejects a changed provider in the bound roster.

## Change only the build notification inbox
%%%
tag := "check-paired-build-notifications"
%%%

`PairedBuildNotifications.py` runs two independent ordinary, unscheduled gateways with the same HTTP ingress, SQLite registry and sender configuration, subscriber generation and polling policy. One uses a SQLite inbox and the other uses PostgreSQL. Each starts with a cold local store at the same paths and its own pinned journals. The test changes no provider inside an existing roster.

For each of two revisions of one jobset, pre-instantiate the derivations and run the packaged Iets evaluator without instantiation. Select `dev` for the segmented name `["early","job"]` and the literal name `["early.job"]`. Hold the second import until the first build succeeds and the sender has its exact receipt while evaluation remains pending. Both outputs reference a shared prerequisite. The early job in revision one and its delayed sibling in revision two report unknown output paths. Check the resolved paths with Nix builds disabled and verify the selected closures. Compare the source bytes, evaluation arguments, selected intents, paths, hashes, sizes and references across deployments.

Before releasing the delayed sibling in revision one, prevent writes to the inbox while allowing reads. Hold a SQLite immediate transaction or a PostgreSQL share lock on the entries table. Require a lock failure for the second request in the live subscriber poll. The sender must retain the first receipt and the second pending occurrence. The inbox must contain only the first admission.

Release the lock without restarting the gateway or submitting a trigger. Wait for the second admission and interrupt its sender acknowledgement. Reopen the gateway at the same address with revision two’s source and profile. Require the pending receipt before submitting a fresh trigger. Replay the original trigger after both new builds complete. It must recover the original invocation and binding while revision two stays latest.

Check all four exact admissions and sender receipts under each deployment’s own publisher identity. Separate audits count successful inbox inserts and sender updates by occurrence. Deleting the second admission before restart would otherwise let a fresh insertion look like a replay. Inbox work remains pending for its consumer.

This check covers temporary loss of inbox write access and a gateway restart on one host with both histories retained. Scheduled dispatch, consumer effects and replacement of a lost authority have separate obligations.

## Replace the notification and completion writers
%%%
tag := "check-notification-handoff"
%%%

Run `nix build -L --no-link .#checks.x86_64-linux.notification-handoff`. The {ref "check-paired-build-notifications"}[ordinary gateway fixture] repeats the {ref "completion-plan"}[fixed workload] on three cold stores. Each run uses the same HTTP address, jobset and subscriber generation. Every run uses SQLite for its sender journal. The source controls the jobset registry, realization intents, guarded completions and notification publisher.

:::table +header
* * Source
  * Subscriber inbox
  * Replacement
* * SQLite
  * SQLite
  * Move the source, sender and inbox to independent SQLite backups.
* * SQLite
  * PostgreSQL
  * Move the source and sender. Promote the inbox standby.
* * PostgreSQL
  * PostgreSQL
  * Move the sender. Promote both databases on one standby.
:::

*Read before closing.* Hold back the sibling until the early job succeeds and its notification is acknowledged. Block the sibling’s inbox write, restore it, then interrupt the sender’s acknowledgement. Read the first successful historical run through its epoch and invocation. Stop the gateway and verify that the port has closed. Preserve both complete admission rows, the first sender receipt and the second pending row, including the original scope and JSON bytes. Save the publisher identity, roster, registrations, intents and decisions with assignments.

*Transfer under exclusive control.* Use SQLite backup after the gateway stops. Retire the original files and any journal or WAL sidecars. Verify distinct replacements and unchanged retired bytes. For PostgreSQL wait for standby replay through the primary’s flushed WAL position. Stop the primary in immediate mode, require the old endpoint to fail and recheck replay before promotion. Redirect the same service names to the writable successor. Compare the protected rows before allowing a retry.

*Replay through the original ingress.* Reopen the gateway on the same port. Polling must recover the pending receipt before any new trigger. Count successful inbox inserts and sender receipt writes independently. Read the original historical URL after evaluator accounting settles. Compare the complete response with the first observation, clearing only the ordinary gateway’s process-local output paths. Replay the original trigger and require the same durable reply with only the replay flag changed.

*Separate subscriber work.* Once both sender receipts exist the subscriber’s effect file is still absent. Have a test consumer record just the delayed sibling’s occurrence in that file. Recheck the file after the next revision. Both sender receipts coexist with unacknowledged inbox rows. This observation gives no exactly-once guarantee for external work.

*Fresh work.* Submit revision two through the same ingress. Check its successful historical response against both live build results. Cross its epoch with the original invocation and require an unknown run. Replay revision one again without displacing revision two. Check all four admissions and receipts, original decision rows and registered outputs. PostgreSQL can skip invocation numbers after promotion. Check the returned ID throughout each history before comparing the inputs, intent evidence and verified Nix closures by revision.

The fixture controls every writer on one host. It retains the evaluator, store and gateway configuration paths. It assumes exclusive access during replacement and keeps the old PostgreSQL primary stopped. It does not exercise automatic fencing or concurrent promotion. The {ref "check-native-publication-providers"}[managed publication comparison] separately checks worker grants, execution receipts and receiving roots through the Perl form.

# Verify inputs and resume a gated evaluation

* Verified transfer. Pinned Nix copies a signed closure into an empty store. Another destination has the same selected path and root NAR but different dependency bytes. Copy may preserve those bytes. Checking exact origin identities rejects that closure.
* Linux `lean-laws` {bpref "nix-cited-publication-bridge"}[replica]. Record an attributed stock Nix job and verify its signed derivation closure. Move the primary directory away and block reopening before staging. Replay preserves attempt, binding, ordinal and name. Before copying, reject corrupt dependency bytes despite unchanged replica registration. Reject corruption already registered at destination. A clean worker verifies the closure from a healthy replica and realizes the selection while the primary stays unavailable.
* {bpref "nix-exact-publication-selection"}[SQLite origin]. One `hydra-run` process records the primary's checked closure and admission. After primary loss, other processes reject missing witness, changed invocation with identical derivation and output, and registry reassignment to a replica. Exact recording retry preserves the witness. A cold worker rejects corruption and realizes through a healthy replica with metadata and admission byte-identical. Roots are isolated on one host. Deployment supplies durability and GC protection.
* Gated journal. `nixos-tests/lean-denotation.lean` exposes the first committed report while the producer waits. Open retry starts no second producer. Drop the committed SQLite seal receipt. A reopened reader recovers the exact seal.
* Independent completion decision. The injected authority rejects superseded proposals and stale classified failures. Replacement resolves with a fresh attempt. The caller may abstain. A current failure can commit despite an uncertain runner receipt.

# Check which adapters the portable modules import

* `PortableImports.lean` rejects the Linux metering package and three named modules for managed Iets execution, managed Iets sampling and Nix execution in selected queue, evaluation and forecast import closures including private dependencies. Whole-runtime portability remains open.
* `EvaluatorProfileConfig.lean` excludes six concrete profile, producer, input staging and Nix modules from combined prelaunch and recovery imports. It decodes a retained UTF-8 grant, checks attributed source and supplies expected rejection bytes to a substitute journal. Changed profiles and 31-byte operation tokens must fail. Durable storage is outside this check.
