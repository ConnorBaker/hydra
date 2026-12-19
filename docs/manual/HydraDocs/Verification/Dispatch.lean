import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Placement, admission and dispatch recovery" =>

:::table +header
* * Decision
  * Checks
* * Can the grant survive a retry?
  * {ref "check-grant-retry"}[Reservation and withdrawal], worker binding, staging, retention and delivery
* * Which demand counts?
  * {ref "check-load"}[CPU and memory forecasts], partial recordings and outstanding charges
* * Is the proposal feasible?
  * {ref "check-planner"}[Planner replies], queue paging, snapshot upload and {ref "check-measurement"}[comparison with live measurements]
* * What is missing from each store?
  * {ref "worker-locality-checks"}[Missing paths and shared prerequisites] per destination
* * How are builds supervised?
  * {ref "check-worker-recovery"}[Launch recovery], {ref "check-managed-settlement"}[managed settlement] and {ref "check-cpu-arbitration"}[pausing competing builds]
:::

The {bpref "bounded-dispatch-reconciliation"}[bounded reconciliation] `#eval` in `lean-tests/control/denotation.lean` passed with pinned Lean. One pass uses injected discovery, in-memory grants and caller-supplied work and evidence checks. It looks up each generation once, preserving first occurrence order. Two workers overlap at concurrency two. The third fills the first vacancy while worker one remains gated.

:::table +header
* * Generation
  * Observed result
* * First
  * Work fails. Generation stays pending.
* * Second
  * Grant replaced during work. Resolution returns stale and leaves work pending.
* * Third
  * Reads replacement grant and commits with accepted evidence.
* * Fourth
  * Already terminal at lookup. No work starts.
:::

Zero concurrency fails. Failed discovery propagates its error. Failed and empty discovery perform no dispatch lookups. The {bpref "dispatch-reconciliation-observations"}[typed trace] distinguishes stale resolution, commit, absent dispatch and successful empty inventory on these calls. A pinned SQLite adapter probe includes reply loss after commit.

# Atomic reservation and grant
%%%
tag := "check-grant-retry"
%%%

`lean-laws` checks atomicity and ledger identity.

:::table +header
* * Fixture
  * Interruption and required outcome
* * `PostgresLaunchRecovery.lean`
  * Two controller handles, two of three slots held. An exclusive pool lock blocks both fresh requests without assignments or receipts. Unlock permits one grant and one capacity refusal.
* * Reopen and restart
  * The same loser stays refused until unused winner retirement, then takes the slot. Both receipts survive retirement and PostgreSQL restart. Neither dispatch revives. Separate live frontends need another race test.
* * `RecoverableResolution.lean`
  * On SQLite and PostgreSQL, race identical resolutions and lose the commit reply. Require one exact replay. Reopen after PostgreSQL restart and check the decision, superseded assignment, changed outcome and independent adjacent generation.
* * Competing grants
  * On both stores, race two operations with the same claimant, expectation and work. Save the winner independently. After restart, a changed request under the losing operation must conflict before any exact retry could recreate a missing refusal. Check both original receipts and the terminal decision.
* * {bpref "guarded-resolution-retry"}[Recovery and copied histories]
  * Copy a closed SQLite ledger after reservation and grant two operations in opposite orders. Both histories commit and replay the same command. The same grant operation wins on one copy and stays rejected on the other. On both providers check stale claimant and assignment before comparing a changed decision.
* * SQLite resolution rollback
  * Suppress a matching update or replace the decision, winner or reserved success reference. Require an error and the original pending dispatch or evidenced request. Retry without the trigger and retain the reservation.
* * `SQLiteLineage.lean`
  * Two files contain identical grants. Replacement invalidates reads, decisions, releases and retirement through old unit, named capacity, scoped and evidenced reservation handles.
* * {bpref "worker-ledger-continuity"}[Ledger switch] during quiescence
  * After one evaluator seal, switch to a different operation and journal with identical key, assignment and claimant. The second request stays pending and charged. Restoring the first file allows original settlement.
:::

SQLite must roll back earlier writes on batch error. Before changing clients, run `python3 lean-tests/substrates/SQLiteTransactions.py /absolute/path/to/sqlite3` in the pinned development environment. The runtime accepts explicit executables without probing.

`lean-tests/substrates/SQLiteTransactions.py` commits a control row, then prints a tentative result after inserting another row and triggers a uniqueness error. A fresh process must see only the control. Both Nix shells returned errors for both command argument and single-line standard input. SQLite 3.54.1 rolled back both batches. 3.53.1 retained the second row twice. Multiline input concealed the defect.

## Recover the original grant or withdrawal

The three-guest `reserved-grants` run passed with both pinned SQL engines and the packaged Lean verifier. Two requests contend for the last {bpref "unit-reserved-completion-store"}[unit slot]. Settle the winner, retry the refusal, kill the caller between grant commit and reply.

:::table +header
* * Observation
  * Requirement
* * Fresh caller
  * Recover exact receipt and current hold.
* * Pending assignment after settlement
  * Stamp remains available. Old grant replay adds no hold. A fresh proposal with the stamp can install a successor.
* * Receipt lookup on both engines
  * Capacity refusal leaves no receipt. Recorded rejection or grant survives settlement and replacement.
* * Independent PostgreSQL reader
  * Both contenders blocked on pool lock give no receipts. Later read returns the committed winner. A snapshot cannot fence a later grant.
:::

Two independent Lean sweeps started both callbacks on one held assignment. Accounting bounds recorded holds. Linking each physical start to a hold requires execution admission.

The {bpref "postgres-managed-worker-launches"}[PostgreSQL launch fixture] races independent clients for one held grant. Lose the acquired permission reply and restart the writer immediately. A fresh Lean process recovers the occurrence and settles using the fixture’s supplied quiescence evidence. Delayed claims cannot reopen unused retirement. Another grant cannot reuse the occurrence. Unrelated capacity stays charged. Promoted-writer correspondence remains open.

The same fixture exercises the {bpref "postgres-evidenced-launch-authority"}[managed evidence pool]. A grant in a separate status history supplies no permission there. Exact terminal bytes survive restart while capacity stays held. A matching retired occurrence with fixture-supplied quiescence permits release. Wrong occurrence, mode, missing journal or disabled settlement trigger cause refusal.

The `postgres-evidenced-worker-gateway` VM exercises the {bpref "web-fixed-postgres-evidence"}[fixed managed gateway]. It replaces a worker and gateway during one real build, checks that the held slot survives until the detached executor joins, and checks the recovered receipt, exact settlement and receiving closure after restart. PostgreSQL remains the same writer throughout this scenario.

The four-guest `nixos-ha-routed-retained` check passed at `13c6ead0` with separate PostgreSQL {bpref "web-routed-postgres-evidence"}[route and data authorities] and no promotion. The data guest hosts a passive listener, a separately started reconciler and the protected receiving store. Registration and replay create no evaluation or build grants while reconciliation is stopped. The evaluator and managed worker each run on their own guest. The fixture stages the derivation at the controller. The worker fetches it from the evaluator's signed cache.

The check follows report zero for `ci.job` from the bound SQLite attempt through the registered `out` selection to the winning grant, joined launch and native receipt. Both holds clear. The receiver obtains the output and its one dependency from the worker's signed cache. Their bytes, NAR hashes, sizes and references match the worker's copies. With the reconciler, worker and both caches stopped, receiver garbage collection and listener restart preserve the build view, receipt and original root. Removing just that root hides the path while the closure remains present and the recorded success and publication link stay unchanged.

The `nixos-ha-routed-source-loss` variant passed at `7d819285`. Before the first grant, the fixture stopped the evaluator’s HTTP cache. The evaluator kept running and the fixture left its store in place. A direct copy from that endpoint failed. The worker still lacked the derivation, its input and the output. Its only configured derivation source was the controller’s independently signed mirror. Nix verified both input records with the mirror key and rejected them with the output cache key. The worker staged the closure and completed one granted build. The staged paths, NAR hashes, sizes and references matched the original closure. Mirror selection was fixed before worker startup.

The `nixos-ha-routed-retained-worker-loss` check passed at `b8308491`. After publication and grant retirement, the fixture powered off the worker guest. The receiver verified the output and its dependency after garbage collection. The restarted listener replayed the exact receipt and showed the same build. Removing the receiving root hid the path before a second collection reclaimed both objects. The recorded success survived. The fixture attempted no fresh realization.

The `postgres-routed-evidenced-worker-gateway` fixture uses two PostgreSQL guests with physical replication and a surviving SQLite route. During a charged detached build it promotes the standby and fences the former writer. It checks that the surviving authority recovers the original assignment, records exactly one release, and publishes the receiving closure. The check reads the former writer separately to detect stale settlement or publication.

The five-guest `postgres-external-evidenced-worker-gateway` fixture gives the data and route authorities separate PostgreSQL primary and standby pairs. After data handoff, it stops the route primary with the build still charged. Its WAL guard refuses promotion until replay catches up, then the fixture promotes the route standby. The replacement route writer must return the original route rows and receipt through the same service address. Both gateways recover the same run and receiving closure, with one release of the original slot. The fixture keeps the old route primary off and restarts the old data primary to check that it remains closed.

The configured worker uses native gRPC and SCRAM PostgreSQL. Despite conflicting ambient settings, supervisor and detached reader agree on authenticated service and claim. The reader rejects another pool. Injected systemd and Nix commands check absence of the ambient password and supply checked output for completion and settlement. The managed Nix VM exercises actual processes.

:::table +header
* * Recovery fixture
  * Required outcome
* * `SQLiteProposalRetirement.lean`
  * Lost commit reply leaves a hold. {bpref "reserved-grant-runtime-trace"}[Identical retry] at the same store recovers assignment zero. Confirmation offers no retry.
* * Executable admission
  * Omitting a prepared scope permits independent ready work. Matching fresh withdrawal prevents preparation. A mismatched retained payload leaves the call pending.
* * Withdrawal and restart
  * Exact withdrawal fences the operation and permits another alongside the competing hold. Empty policy restores fence and dispatch. Malformed policy or omitted initialized mode blocks startup.
* * `lean-laws` {bpref "sqlite-reserved-evidence"}[joint authority]
  * Three processes reopen one ledger. Committed success retains its reference despite reply loss and stale replacement attempts. Completion retains the charge. Separate cases release superseded work and race for the last slot.
:::

Status-only, scoped evaluation and unreserved evidence use separate authorities. With a verified private Nix closure, reopening the {bpref "shared-evidenced-realization-lease"}[shared lease] between commit and release recovers the prepared reference and settles without another launch permission.

## Lose the evaluator journal with a slot held
%%%
tag := "check-routed-journal-loss"
%%%

The four-guest NixOS check passed all six subtests at `5a2977f3` on x86-64 Linux. Run it from the repository root with KVM.

```
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-routed-journal-loss
```

The managed worker builds the first job and the controller retains its output and dependency. A second jobset leaves the reported job unselected. A wrapper holds the producer open after Iets emits the report. The test checks the committed report, absent terminal marker and occupied evaluation slot before cutting power to the evaluator guest.

The guest keeps its disk and address. Placing SQLite and its sidecars on `/run` models complete journal loss on reboot. The test provisions an empty journal with a new identity. The controller still requires the original identity. Its HTTP listener replays both trigger receipts and registers a third trigger. All three evaluation views remain pending with `wrong evaluator authority`, including the previously sealed evaluation.

The replacement journal contains no attempts or reports. Only the new registration changes the compared PostgreSQL histories. The original slot stays charged, the writer stays at epoch zero and the first output still matches the worker’s copy. The listener, reconciler, worker and both PostgreSQL services keep their original systemd invocation IDs. This check leaves authorization of a successor and eventual release of the outstanding charge open.

The six-guest {ref "bare-metal-nixos-ha"}[bare-metal NixOS] check passed at `59f3d752d` on x86-64 Linux in 58.55 s (59.18 s including cleanup). The first frontend withheld the committed redirect and lost power. Its successor took the same browser address. The worker built the first reported output from a pre-staged derivation while the evaluator journal was still open. Cutting power to the evaluator erased its tmpfs journal. The browser repeated the same form while the host was down and again after reboot. Both replies redirected to the original jobset with HTTP 303. The next page confirmed the original run, and the saved invocation, scope, token, submission and binding matched exactly.

The new journal at the old address stayed empty. The controller reported `wrong evaluator authority` and kept the original evaluation pending and charged. The worker’s output still verified. A separately enrolled spare on the builder host evaluated a different jobset with a fresh token. Both the derivation and the output were absent there before submission. The worker built and verified the new output. The spare’s evaluation and both builds released their slots. The controller, its SQLite registry and ledger, and the launch authority survived throughout. This check leaves recovery of the lost attempt and failover of those authorities open.

```
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-browser-journal-spare
```

The result was `/nix/store/6hgm1azaxy98kym0lbszwwa557y402jf-vm-test-run-hydra-nixos-ha-browser-journal-spare`.

## Bind the grant to a worker and ledger

:::table +header
* * Fixture
  * Admission and settlement controls
* * `NamedRealization.py`
  * Real Nix build across scheduler restarts. Changed scope or missing charge blocks fresh claims. Direct completion can retain capacity by default. Explicit whole-attempt success trust permits another full assignment. Managed joins must include descendants.
* * `NamedAuthorityGrpc.lean`
  * All 21 {bpref "named-authority-receipt"}[reply tags]. Invocation, scope or history drift invalidates replies. Throwing after permission consumption returns `UNAVAILABLE` without receipt. Retry reports `alreadyClaimed` for both claim forms.
* * Bound gRPC request
  * Repeat all three claim outcomes. Changing only `Pod-A` to `pod-A` breaks the echo. Reject missing, invalid, repeated or misplaced instance fields before calling the authority.
* * `NamedAuthority.lean`
  * Of two workers bound to one assignment only the current instance starts. After rebinding, the starter can commit, attest quiescence under explicit test trust and settle once. Its local result remains visible.
* * `BaselineRelay.lean`
  * Pressure activation checks the standby instance.
:::

Simulated replacement assumes truthful identity and starts no builder. Authentication, remote result recovery and migration correctness remain separate obligations.

`WorkerStartup.py` rejects remote authority with a local ledger, malformed routes or identities, misplaced trust and contradictory configuration. Managed remote execution rejects missing retention, direct trust and warm pool mode. Ordinary direct configuration reaches an intentionally invalid listen address. Offline Helm rendering and startup checks leave environment injection and SQL permissions to gate and K3s tests.

:::table +header
* * Chart input
  * Validation
* * Workers
  * Exact Pod field reference, both configurations and disabled token automount. Reject missing, false or string warm flags and static instance.
* * One cached worker
  * HTTP and HTTPS with per-worker trust. Reject credentials, query options, fragments, malformed keys, duplicate names and settings embedded in keys.
* * Probe
  * Accept 256-byte store ID. Reject 258-byte multibyte ID, empty or malformed values and an uncached second scope.
:::

## Stage the derivation before execution

`lean-tests/gateways/DerivationReplica.lean` leaves file-cache metadata online while disabling archives. Only a complete worker succeeds. Cold and locally corrupted workers fail. `lean-tests/control/WorkerStartup.py` checks direct mode and invalid routes before port binding.

:::table +header
* * Named consumer in `DerivationReplica.lean` with SQLite cursor
  * Result with fresh in-process handlers
* * No grant
  * No worker needed.
* * Held grant, archives offline
  * {bpref "named-staged-start"}[Preflight] fails. Assignment unchanged, no recorded permission, action or output.
* * Restore archives, change instance, repeat on same store
  * Replacement acts once. Expected bytes, original grant and operation settled.
* * Second grant, permission consumed directly without action, then instance changed
  * Fresh direct worker refuses Bind despite existing output. Sweep fails with claim and charge intact.
:::

A separate local trial in the same fixture copies a derivation to two replicas, then collects the original and both replicas. A direct temporary root on the complete replica preserves its derivation and prerequisites. The unprotected replica fails at the cold worker. The protected replica supplies the three missing paths, totaling 1,426,504 logical NAR bytes. After that replica drops the root and collects again, the worker still verifies the realization. This measures logical input size and uses fixture-owned roots.

The named consumer test sets the gate and trusts synchronous return. Network loss and Kubernetes replacement require other checks.

Linux `NamedRealization.py` uses direct workers with reservation gRPC routes only, loopback and shared files. Host isolation and authentication remain deployment obligations.

:::table +header
* * Relay intervention
  * Required outcome
* * Substitute authority with identical grant, claimant and descriptor
  * Both reservations charged, no launch.
* * Separate ledger, cut authority reply after claim commit
  * Live and fresh worker retries leave work pending and charged. Zero Nix builds.
* * Cut worker Start reply
  * Two fresh schedulers {bpref "worker-cache-uncertain-start"}[rebind the same active grant] on the original worker while the builder waits.
:::

The remote case passed on x86-64 Linux with the native worker from `d04d95e63` and `LEAN_NUM_THREADS=1` in each scheduler, worker and authority process. The relay releases both route checks together. Previously, one Bind blocked on the cache lock while the lock holder needed the same task pool to finish an authority call. The scheduler reported an unconfirmed command. With the worker handling each completed request on a dedicated task, both retries returned and the original grant settled after one Nix build. This test covers the direct worker. It establishes no general scheduling guarantee.

The {bpref "managed-nix-joined-failure"}[managed failure policy] uses supplied command records, a file-backed worker and real SQLite. Uncertain or unrelated observations cannot decide. Enabled policy recovers the same failure after resolution reply loss. Release still requires quiescence. Controls cover prior revocation and default policy. OS correspondence remains open.

In `NamedFailure.lean` two ledgers record identical grants and claims. The second worker rejects the first execution directory. The detached reader rejects the foreign claim. Losing the directory binding prevents a running worker from joining. The other request stays pending and charged.

## Retain the selected closure across collection

`NamedRetention.lean` tests {bpref "named-worker-retention"}[retention] with a named SQLite grant, managed journal, two private Nix stores and synthetic joined `dev` result. No builder runs.

:::table +header
* * Source state
  * Required outcome
* * Missing success, retirement or recorded quiescence
  * Refuse retention, including superseded grant with identical descriptor.
* * Changed demand, missing checked result, different store or mismatched reference
  * No binding.
* * Settled
  * Root only `dev`. Collection preserves it and its prerequisite, removes unrelated control. Reopened execution boundary and registry recover exact reference.
* * Manually registered provisional link beside a durable pin
  * A different target or noncanonical reference leaves the link in place. The exact retry removes it and preserves the pin.
* * Missing provisional link
  * Retry requires active binding. Wrong key or released binding blocks cleanup callback.
:::

{bpref "nix-publication-recovery"}[Publication recovery] simulates reply loss within one process. Cross-host crash recovery of this adapter remains open. The {ref "scheduled-niks3-checks"}[named receiver check] exercises a separate delivery path.

:::table +header
* * Receiving store
  * Observation
* * Copy and reserve key before root installation
  * Collection removes both paths.
* * Recopy, lose `ensure` reply and reopen
  * Read-only recovery returns prepared reference, root and closure metadata. Release source and collect both stores. Only receiver copy survives.
* * `checkRecovery` before source release and after source collection
  * Accept receiving observation. Reject changed key, source reference, wrong tag or source receipt substituted for receiving history.
* * Delete receiving root only
  * Pending while bytes verify and after collection removes both paths. Observation never reinstalls the root.
* * Explicit release
  * Distinct tombstone. Source rejects reuse of released reference and key, retains success and holds no capacity.
:::

## Compare delivery routes for the same order
%%%
tag := "check-delivery-routes"
%%%

Run `nix build --no-link .#checks.x86_64-linux.delivery-routes`. Two comparisons use independent worker stores so each can collect its source. Within each comparison, `DeliveryRoutes.py` supplies one worker receipt and one signed cache advertisement. It serves the original NARs over loopback HTTP. For the file cache, `hydra-nar-transfer` packs the same two trees and restores each NAR against the worker’s digest and size. A wrong digest leaves no output. Stock Nix checks both signed cache routes. The direct route uses the {bpref "named-delivery-push"}[sender’s publication adapter] with the isolated worker store and a Unix socket for a stock Nix daemon. The listener checks pre-staged paths. Each comparison uses HTTP as a control at the same configured receiver location before switching to the file cache or direct route. Across comparisons, compare the selected roots and complete closure tables byte for byte after sorting JSON keys. Each worker has its own retention identity. All routes use stock Nix for import and registration with plugins disabled and no SSH store.

A `hydra-nar-transfer` fixture packs two related NARs into 1,049,124 bytes of unique compressed frames, compared with 2,097,889 bytes packed separately. A corrupted shared frame prevents both restores. Repairing the frame uses 58,527 bytes and restores both against the stock Nix dumps. These counts measure frame files.

`DeliveryRoutes.lean` supplies fixture registration and grant readers to the issuer and reads the actual worker registry on each matching replay. Changing one segment `a.b` to two segments `a`, `b` produces the same order. The protected issuance rejects the substitution. It also rejects a changed assignment for the same offer. Detaching the worker root blocks reissue while both paths remain valid. The successful run compares the companion record, exported order and receiving order. The {bpref "issued-delivery-reads"}[proof for both endpoints] separately treats the SQLite worker reader.

The fixture runs the {bpref "named-delivery-session"}[same session] through the provisioned receiver. The caches are populated beforehand, so the publisher callback counts requests. For cache and injected dependency copies the fixture holds the selected source binding. A second exclusive lock attempt fails at the source and succeeds at the receiver before those copies. Each run starts with both paths absent from a fresh receiving store at the same configured location. A changed operation receives a refusal before publication. On the direct and file cache routes, inject a transfer callback that copies the dependency from the configured store and exits before copying the root. The sender record stays pending and the receiving store has only the dependency, with no managed link. Collect both stores. Require an empty receiver and a complete worker closure before continuing. The {ref "stock-delivery-checks"}[guest checks] separately cut the archive streams within a path. The {ref "scheduled-niks3-checks"}[niks3 test] interrupts a publisher after upload.

A transfer returning without importing, an untrusted advertisement and a missing root archive each cause an error and leave no binding. The cache copies import the dependency before failing on the root. The direct route first copies only the dependency and returns success. The {bpref "named-receiver-graph"}[receiver] still refuses to confirm the missing root. Both cache retries start with the dependency present.

*Direct daemon.* Point the configured socket at the wrong backing store. The guarded copy succeeds there, yet the intended receiver still lacks the root. Require an unchanged pending ACK and no binding. Stop the daemon, collect the intended store and check that both paths are absent. Start its daemon at the same socket and copy the complete closure. Stop that daemon before recovery. This exercises the configured sender and receiver operations with local callbacks and an explicit test store root.

Reject mixed sender or listener settings and a socket with store options. Changing the socket, receiver host or port in the pending inventory must yield one unresolved row without a probe. A socket name alone cannot authenticate the backing store.

After retry, compare the {bpref "retained-selection-transfer"}[receiving observation] with the worker’s root, NAR identities and complete references. Check destination, selector and store directory. Each route preserves its own receiving reference across collection. With the managed link detached and both paths still valid, the saved reference fails a fresh observation. Restoring the link permits observation again. Both receivers withhold publication for the HTTP sender’s saved state despite identical data. Handoff rejects the route change on the direct trial and the changed receiving reference on the file cache trial. Both reject a report mixing the current reference with a sibling’s closure.

On both routes lose the first successful installation reply. Retry with the receiving link detached and check that the pending record survives. Restore the link and run {bpref "named-delivery-reconciliation"}[reconciliation] with an empty inventory. All three counts are zero. No probe occurs and the sender record stays byte for byte pending. List that order and require exactly one probe and a fresh confirmation of the original pin. Repeat the pass and require one skip and no probe. The fixture supplies the inventory and opens the local receiver before each pass. Complete discovery remains an operator obligation.

On each route a new sender process also replays the saved pin through the local {bpref "named-delivery-unary-observation"}[unary payload handler]. Changing only the receiver name yields a correlated refusal. With the original order and a detached root the handler returns `unavailable` with no payload. Restoring the link recovers the same reference, root and closure without changing the sender record. This check runs the protobuf codecs and handler in process. It assumes the local callback connection and does not exercise HTTP/2.

On the direct and file cache routes, restart the sender with both stores holding the same closure. Supply the receiver’s store selector to the source release authority while keeping the worker handle and registry fixed. Check the {bpref "retention-release-selector"}[registry conflict], unchanged worker records and sender file, both worker links and absence of a release marker.

Restore the worker selector. The fixture authorizes release of this one source using the protected issuance and sender history. Exit after the {bpref "named-delivery-source-handoff"}[guarded handoff] succeeds and before sending the caller a report. Check the marker and retired directory.

With all preparers stopped, remove only that empty directory to reproduce the state between unlink and reservation. Both observation and resume must report `released`. Detach the receiver root and require handoff to fail without repairing the source reservation. Restore the link, collect the receiver store and check the same reference and full closure. The {bpref "retention-release-replay"}[retry] must recreate the reservation. Another retry must preserve it. Compare the saved sender record, protected association and receiving record byte for byte. Only the selected source key has a marker.

After collection the worker store reports the root invalid and its file is absent. The sibling retains the dependency. Detaching and restoring the sibling link changes its own observation.

Move the source registry, source store and caches out of the configured paths. After receiver collection another sender process observes the same reference and complete closure without transfer or publication. Explicit receiver release and collection invalidate both receiving paths. The fixture assumes exclusive control of these isolated stores and supplies no interval guarantee across concurrent replacement.

## Check the direct delivery channel
%%%
tag := "check-delivery-channel"
%%%

Run `nix build --no-link .#checks.x86_64-linux.delivery-channel`. The {ref "named-delivery-deployment"}[sender and receiver] use the native worker CLI, two HAProxy processes and a stock untrusted Nix daemon. The fixture issues an order from a real worker receipt with fixture registration and grant. Wrappers map explicit `local` selectors to two isolated stores and leave socket selectors unchanged. Both connections use loopback in one build sandbox. This trial does not exercise routing between machines.

With both target paths missing, refuse a different client or server identity signed by the same CA and refuse crossed ports. Check the store connection independently with a validity query. With the intended identities that query succeeds. Strip the independent content address from signed cache metadata before importing at the source. The daemon must refuse the resulting copy without the signer’s public key. Check that both paths remain absent and the acknowledgement remains pending.

Trust the signer and limit the listener’s reply size to lose the first successful confirmation. Check the exact order, roots and closure, a distinct receiving reference, the managed link, Nix root registration and recursive verification. Stop the daemon, move the source store and registry offline, collect the receiver and recheck the pin. Restart both proxies and the listener with a larger limit. Retry the pending delivery and require the same reference with a fresh tag and unchanged receiver record. Refuse another operation on identical data.

Repeat all three channel refusals with `--check-named-delivery` against the confirmed acknowledgement. This observation needs only gRPC, so a failed copy cannot mask a control connection to the wrong peer. Restore the correct profiles and check a fresh reply for the original reference and closure. Both saved records remain byte for byte unchanged.

## Recover delivery after a partial publication

The {ref "check-delivery-routes"}[`delivery-routes` check] also runs the following stream cuts with Nix plugins disabled. On the pinned test data the daemon relay forwarded 110 of 176 NAR bytes before interrupting the upload. The HTTP server sent 92 of 184 compressed archive bytes before interrupting the download. Each retry transferred the complete body. The {ref "scheduled-direct-checks"}[two-revision comparison] separately interrupts the sender after a successful niks3 upload.

`NamedDelivery.py` and `NamedDelivery.lean` count loopback cache archive response bytes for {bpref "named-receipt-recovery"}[receipt delivery]. Counts exclude metadata, headers and retries outside the fixture. The direct receiver exercises the same advertisement and copy operations as the {bpref "named-cache-installation"}[configured cache receiver]. This test invokes `NamedReceipt.receive` directly and omits the order protocol.

:::table +header
* * Receiver
  * Archive demand or outcome
* * Cold
  * Selected output and prerequisite once each.
* * Next output sharing prerequisite
  * Only its own archive.
* * Interrupted download for the next output
  * Receive part of its archive and lose the connection. The receiver has neither the selected path nor its retention record or root. Collect both private stores and check the source and previously retained receiver closure. Retry the same claim, receive the complete archive and verify the closure offline.
* * Signed cache and two local daemon endpoints
  * Reject an untrusted cache signature. Cut the trusted compressed response or the selected NAR entering the receiving Unix socket. The two trials use the same root and closure under different worker references. Each retries its own claim, checks the receiving closure, releases and collects the protected source separately, then rechecks and releases the receiving root under its own authority. The byte counts describe different transfer stages.
* * Warm store, new registry and missing prerequisite signature
  * Verify both paths locally. Keep the root signed and remove only its prerequisite’s signature. With content-address hints omitted and a fresh client cache, require a trust failure naming that prerequisite, zero archive bytes and no binding or pin. Restore the signature.
* * Another registry on same store after prerequisite archive removal
  * Zero archive bytes. A cold store fails.
* * Changed dependency metadata or corrupt local bytes
  * Reject before retention.
* * Active registration after cache shutdown
  * Original reference, fresh tag.
:::

For {bpref "native-retained-publication"}[historical publication], `NativePublication.lean` runs the same placement and worker code against SQLite and PostgreSQL. With one free slot, first fit skips a two-slot offer and selects the one-slot call. A direct in-process worker binds the exact dispatch. Repeated start reports the existing launch. Nix builds a content-addressed environment in a private store, resolving the output path at realization. The fixture discards the completion reply and checks the recovered receipt byte for byte within each authority.

After an interrupted publication and removal of the source store from its original path, compare the request, generation, operation, claimant, assignment, derivation, output name and path. Both receivers must retain the same two paths, NAR hashes, sizes and references. The local store selectors differ. This comparison covers one realization across two authorities. It does not exercise a managed worker restart or the full scheduled jobset.

The SQLite fixture adds these checks.

* Reject a pending ledger copy and a different ledger with identical terminal bytes before creating receiver store or roots.
* Abort publication commit by SQLite trigger after retention. A fresh process commits without the source and discards its reply. The next verifies destination root and dependency.
* Prefix the recorded reference with a space. Current observation and replay both fail. Restore the reference and remove the root. Bytes remain, current retention disappears.
* Reject replay with changed destination, authority, store selector, namespace or root directory, absent or altered binding, or malformed reference. Exact replay recovers history without reinstalling the root.

The {bpref "postgres-native-publication"}[PostgreSQL adapter] runs a separate four-process check. A status-only success at the same key leaves the evidenced pool empty. Recover the committed receipt, reject changed evidence, claimant, ledger and destination, and interrupt publication after the copy. With the source offline, commit the prepared reference and verify its closure. Removing the root invalidates current availability while the slot stays held. A closed writer gate rejects reads, resolution replay and release. Missing policy or pool rows cannot authorize rebinding.

Lean prevents reusing a current observation for another completion or destination. Deployment must protect ledger and registry and preserve origin dependencies through transfer. The one-slot fixture requires explicit settlement before reuse. Unmanaged HTTP leaves both charges held.

# Measurements behind a placement decision
%%%
tag := "check-load"
%%%

`lean-laws` tests two forecasts with quiet periods before bursts. Simultaneous bursts exceed CPU and memory limits. Staggering passes exact validation for the supplied snapshot.

:::table +header
* * {bpref "phase-forecast-feed"}[Phase feed]
  * Placement and validity
* * Committed Tribuchet archive profiles with explicit assumptions
  * Generated JSON changes durable queue placement under CPU and memory estimates. Missing quantities or mismatched worker or work kind preserve baseline.
* * Archived builds and legacy charges without a kind
  * Realization only. Explicit null is invalid. Running archive profile incompatible with elapsed grid.
* * Independent native file
  * Exact execution attribution, zero memory and grids extending beyond profiles. Missing clock or population decodes without advice.
* * `PhaseTelemetry.lean` synthetic mix
  * Evaluation on A moves eligible realization from A to B under CPU and memory estimates. In-memory and serialized local queue planning agree. Reclassifying evaluation as realization preserves original placement.
:::

Accuracy on live workloads remains open.

## Attribute a sample to a managed build

The {bpref "managed-realization-cgroup-telemetry"}[realization collector] uses file-backed admission and deterministic systemd observations. Reject wrong grants. Distinguish zero, unavailable gauges and CPU counter reset. Reinvocation at the same path ends observation without changing action result or boundary quiescence.

The {bpref "linux-phase-meter"}[Linux meter] uses simulated `systemctl` and fixture files. Invocation mismatch or ambiguous properties block attachment. Path or invocation changes across a reading invalidate it even with a larger counter at the same path.

:::table +header
* * Collector
  * Recording requirements
* * `RealizationTelemetry.lean`
  * Default `hydra-phase-collect` returns profile array. With `--recording`, missing, zero, future or duplicate service start time or changed invocation fails without output. The {bpref "pinned-realization-recording"}[pinned variant] rejects a replaced directory even on retry with the new counter already present.
* * Identity and time
  * Admitted occurrence, unit and `launch` reference to service main process. Monotonic readings around the command bracket the interval.
* * `managed-nix-worker` VM
  * Sandboxed builder waits on pipe. Independent clock and cgroup observations bracket one interval and CPU use. Verify invocation, occurrence, positive charged memory and unavailable runnable demand. Reject a wrong descriptor and start. Reuse the original scope, invocation and start after listener replacement, then reject recollection after join.
:::

With hypothetical idle baseline, exact alignment in `hydra-phase-forecast` preserves measured zero CPU. Projecting the VM recording after settlement reproduces rounded-up CPU average and sampled memory. Moving launch one microsecond later eliminates the only covered slot and offer in both cases. Work outside the service remains unmeasured.

## Project a partial recording onto the planning window

Fake owned-process providers test the {bpref "phase-measurement-source"}[common sampler]. Preserve identity, clock, memory basis, zero and unavailable readings. Stop at replacement. Equal bases yield matching forecasts. Distinguish footprint from charged memory, owned processes from one process, running from elapsed time. macOS execution remains open.

`PhaseSampler.lean` tests a seven-microsecond {bpref "elapsed-phase-recording"}[elapsed offset]. Running clocks or readings before the reference event yield no recording. Zero CPU differs from missing CPU.

:::table +header
* * Synthetic `RecordingForecast.lean` inputs
  * Queue behavior
* * Two partial recordings through executable and reader
  * Missing reading on one worker and missing baseline on the other leave one common CPU slot. At validity start the reference planner moves evaluation to fit. Expiry restores baseline.
* * Matching {bpref "queue-recording-forecast"}[recording configuration], two captured grant calls
  * Two planner calls yield B. Changing B’s descriptor preserves snapshot but suppresses advice.
* * Omitted alternative, changed ledger or claimant, expired window or missing recording
  * Keep A. Tests stop before submission. Operators must justify workload and baseline.
:::

The same fixture compares the reference planner and HiGHS through the queue’s candidate check. A single evaluation has two captured grant calls and one hard slot. Both histories come from the sampler with synthetic counters advancing by 95 CPU microseconds in each of two 100-microsecond slots. Each offer therefore adds 950 milliCPU on its worker against a limit of 1,000. The comparison holds the calls, histories and limits fixed and varies the competing load and availability of measurements.

:::table +header
* * Held milliCPU on A and B
  * Checked comparison
* * 100 and 50, first without advice and then with it
  * Only B fits both projected slots. Its 1,000 exactly fits the limit.
* * 50 and 100, first with advice and then without it
  * Only A fits both projected slots.
* * 50 and 50
  * Both fit. Check the reported effect against the actual hard and projected choices. Either tie order is permitted.
* * 100 and 100
  * Neither fits. The empty second reply loses the request. Advice is declined and the original call survives.
:::

Both planners chose A on the hard snapshot in the local run with HiGHS 1.16.0. Among the four load combinations above, only 100 on A and 50 on B moved either planner to B. The fixture independently validates each planner reply, checks the entire projected snapshot and recovers the exact original grant call. A missing pair, missing CPU counter, reset, changed incarnation, stale pair or stale history yields unavailable advice with only the hard planner call. One millisecond past the history limit, extending only the history ages by one millisecond restores the comparison. The live pairs still satisfy their inclusive budgets.

These checks use a fixed decision clock and stop before admission. They measure placement decisions with synthetic load. They give no evidence of execution time saved or actual forecast accuracy.

Two 100-microsecond slots illustrate {bpref "recorded-cpu-slots"}[CPU rates]. Spread 100 microseconds of CPU over 200 microseconds to obtain 500 milli-threads per slot. Split at the boundary with all CPU in the first half to obtain 1,000 then zero. A single 300-microsecond interval yields 334 in both after rounding up. Averages cannot bound shorter bursts.

## Compare process readings with charged load

`ProcessRecording.lean` compares two local Iets roles on Linux with readable procfs. Bash signals readiness and waits for the first sample before handing off. The second sample follows the first result byte. PID and start tick must match. Both evaluations return the same two MiB.

CPU includes launcher time within the interval and all Iets threads, excluding children. Short runs can show zero ticks despite elapsed time exceeding a tick. Hashing a shared four KiB input 32,767 more times after the first known digest exercises tick advancement. Require positive delta and a pipe small enough to keep the writer present.

A gated command on one PID and start tick records a CPU prefix and exactly fills a forecast slot. Extending that slot by one microsecond leaves the selection intact and reports missing coverage. Resuming the same command advances CPU beyond the recorded prefix. Forecast coverage and correctly charged observed CPU can coexist with outstanding physical work.

The same sampler starts its next segment from the saved boundary reading. Reopen both recordings from separate files. Give the entire measured CPU increase to one owner. The {bpref "resumed-phase-charges"}[in-memory cache] must retain exactly two offsets and the endpoint increase after redelivery. Replay the successor alone on a grid aligned to its full duration with zero held load. Only its slot survives common filtering, at the rounded interval rate.

Two controls change the successor’s initial CPU counter while retaining the citation, clock and process identity. Omitting the counter yields neither an accepted charge nor a forecast slot. Substituting the final counter yields a plausible zero on first delivery and understates the owner total. The genuine cursor rejects that changed retry. Shifting both counters equally preserves the recorded increment. These controls show why the caller must authenticate the common reading for {bpref "usage-conservation"}[conservation]. They provide no durable cursor or evidence about pause time.

Two live Bash processes alternate bounded loops. Measure both each turn. Set each advisory limit to historical CPU rate plus measured busy rate minus one milli-thread. Three SQLite trials reuse these limits, Iets histories and a {bpref "metered-recording-cut"}[metered baseline]. Check effect, operation, descriptor and single hard hold.

:::table +header
* * Load
  * Placement
* * A busy
  * Grant B.
* * B final CPU counter withheld
  * `unavailable`, retain A.
* * Reversed
  * Retain A.
:::

Two more trials inject the reference planner through the remote planner interface without opening a connection. Both replay the same Iets histories and A-busy readings. Check both snapshots, including the aligned CPU slot and the {bpref "recorded-cpu-slots"}[rounded rates]. With A one milli-thread over budget only B fits. Raising A’s limit by one makes both fit, and first fit retains A. The reported offer and SQLite grant agree on the operation. Only the original slot is charged.

Replay the over-budget CPU projection against a separate SQLite ledger with one slot per worker and one shared slot. First fit and HiGHS select B. Before submission, another grant consumes only the shared slot. The authority refuses B without recording a receipt or charging either worker. Recheck the same selection under the refreshed snapshot identifier. It now fails validation, and both planners return a checked empty plan. After the competing charge settles, the same proposal obtains B and the shared slot.

In a second replay, both workers fit the exact CPU projection. Add a controlled request pinned to A using A’s recorded profile. Give each worker one slot and the pair two shared slots. Check all six combinations of original offers and deferrals in request order against the snapshot validator.

* When a rival holds one shared slot, the empty plan and all three single selections fit. HiGHS returns one selection. Any of the three suffices.
* After the rival releases its charge, one more combination fits. HiGHS places the flexible request on B and the pinned request on A. First fit takes A for the flexible request in the given order in both trials.

Submit the pair’s worker and shared charges to SQLite. Replaying each grant preserves assignment zero. Releasing B leaves only A and one shared charge. Releasing A restores the baseline. This checks reservations for the constructed pair. The fixture does not execute that pair or measure its throughput.

The packaged `lean-laws` check passed at `0f5f3840`. `RecordingForecast.lean` ran 13 matched cases per planner. The reference and HiGHS answers agreed on hard placement without advice. Both moved the request when B alone fit and preserved A when readings were missing, reset, stale or from a different meter. They accepted an observation at the configured age boundary. This compares checked plans for supplied observations.

Rates need not persist through planning. Relative speed and safe physical capacity remain unknown.

`HeldLoad.lean` supplies two simulated meters on separate clocks. {bpref "held-load-projection"}[Existing load] of 334 milli-threads plus 667 exceeds 1,000. The reference planner switches to the free worker unless observation is missing, prediction ends a microsecond early or the hard slot is occupied.

`MeasuredAdmission.lean` uses synthetic histories and meters on two handles to one SQLite ledger. It checks planner calls, effect and exact proposal before submission.

:::table +header
* * {bpref "scoped-load-observation"}[Observation] with identical snapshots
  * Result
* * Fresh reply, replay on second handle, fresh reply
  * B, A with `unavailable`, B. Idle readings retain A.
* * Change B’s operation, claimant, expected assignment or descriptor source
  * Bound-call check withholds advice despite unchanged snapshot.
* * Domain, ledger or pool mismatch, absent meter or failed read
  * Keep A.
* * Clock rollback, expiry or ledger move during comparison
  * Discard change.
* * Replace one meter between aligned readings
  * An old reply echo stops before coverage. With a fresh echo, mixed incarnations, stale binding, missing CPU or a reset keep the exact first plan under both coverage policies. Matching replacement readings with a measured zero delta permit a second planner call and select B.
:::

## Replan while an assignment remains charged

`MeasuredQueue.lean` uses SQLite, synthetic histories, controlled clock and simulated meters. Verify exact offer and charges per queued grant.

:::table +header
* * Condition
  * Placement
* * Inline first fit
  * Evaluation A, unrelated realization B. Measured comparison swaps them.
* * Changed evaluation source or expiry after read
  * Keep first fit. Source mismatch precedes meter access.
* * One shared slot
  * Only evaluation on B.
* * Rival takes B during reading
  * Swap proposed. Initially realization on A and rival on B granted.
:::

Linux runs the managed build on A in a private Nix store. `out` starts absent, another output cannot resolve and returned path contains `realized`. Other platforms simulate realization. Repeated Start launches no second build. Completion retains the charge until the boundary discloses join.

Freeing A preserves the exact pending proposal for B. Rival release grants the original evaluation. Iets `--no-instantiate` yields one successful SQLite report. Seal retains the charge until callback join evidence. Repeated settlement leaves no charges or proposals. Controlled evidence establishes neither OS quiescence nor speedup.

# Standalone gRPC placement
%%%
tag := "check-planner"
%%%

`scheduler-grpc` separates planning replies from reservation and execution.

:::table +header
* * Probe
  * Required observation
* * Compiled {bpref "grpc-snapshot-planner"}[reference listener] and independently generated protobuf client on separate NixOS guests
  * Vary evaluation and realization work, cumulative CPU and memory charges and held load. Invalid snapshots give typed errors. Accepted replies preserve exact placement identities.
* * Two channels, same work IDs, different snapshots
  * Each receives its correlated plan. A fresh process repeats identical input deterministically.
* * Local HiGHS listener
  * Probe fails after stop. Separate native control with missing solver reported serving health but returned `UNAVAILABLE` for valid `Plan`.
:::

{bpref "direct-gateway-placement"}[Direct gateway placement] tests the process-local pool. Native loopback planning overrides built-in worker choice. Unavailable planner, empty selection or unoffered worker causes no charge or call. If competition fills the chosen worker mid-plan, a fresh snapshot directs work elsewhere. Each completed call returns its own live charge.

## Check large replies and receive limits

:::table +header
* * Probe
  * Boundary
* * Native RPC
  * 192 requests, 1,536 offers, 129,980 bytes yielded 48 expected placements. One byte above application limit produced size error. Separate native Lean client reconstructed and validated replies.
* * `lean-laws` oversized unary prefix
  * Refuse before request completion or method invocation. Account later frames in HTTP/2 flow control without retaining bodies. Same connection accepts exact-limit request and two-message streaming response.
* * `GrpcReceiveBudget.lean` loopback
  * Reads of at most 16 bytes recover uncompressed 4 KiB reply exactly after over 200 reads within 8 KiB wire budget. 1 KiB budget fails at receive limit.
* * `JobsetRegistryGrpc.lean`
  * Verify uncompressed inventory count 256, final invocation and 15 MiB bindings. Separate 80-entry page exceeds 4 MiB. Reject oversized inventory and two-message unary reply.
:::

The pinned HTTP/2 client could time out after 200 receive attempts with time and bytes left. Hydra derives bounded unary attempts from wire bytes and retains the absolute deadline.

## Compare the reference planner and HiGHS

`nix build -L --no-link .#checks.x86_64-linux.scheduler-highs` checks both planning stages.

:::table +header
* * Pinned HiGHS fixture
  * Expected selection or control
* * `scheduler-highs` with CPU, memory and existing holds
  * First fit takes one large request. HiGHS fits two smaller requests, evaluator and realizer, with exact offer validation. Saturation yields checked empty plan.
* * Solver reports
  * Exercise time limit with and without incumbent, malformed columns and declared feasibility exceeding capacity.
* * `SchedulerHighs.lean` passed with HiGHS 1.16.0
  * Scratch and machine slots select evaluation and build. Re-solve only those requests with synthetic CPU forecasts. Exchanging early and late availability on A and B reverses placement. Validate both complete plans against original offers. If only build fits, retain whole first plan.
* * Matched mixed offers for first fit and HiGHS
  * Keep per-offer CPU total, peak and duration fixed. Reversing the flexible request’s peak timing on both workers forces opposite complete proposals. Fresh advice at 11 ms lets both planners choose the only full placement in the projection. At expiry (12 ms) or with missing, reset or replaced B readings, each keeps its own hard proposal even if an earlier reply arrives. These synthetic measurements stop at planning.
* * Durable queue, loopback gRPC
  * Single evaluation fits either worker. Before reply, synthetic CPU estimates exclude the first choice regardless of tie. Check SQLite records the other worker’s original operation, claimant, descriptor and one held slot. Stop at grant.
:::

At `cbf625c3` on `x86_64-linux`, the aggregate built `hydra-direct-gateway` and passed the `lean-laws` and `managed-warm-worker-service` checks. In the latter check with PostgreSQL 17.12, the {bpref "managed-warm-scheduler-command"}[managed scheduler] ran first fit and loopback gRPC HiGHS in separate databases. An unavailable planner, a mismatched snapshot ID and a request limit one byte too small left the fresh ledger without proposals, reservations, holds or cursor advances. At the exact protobuf request size HiGHS selected one realization. In both runs the grant and single charge survived a stale worker refusing Start. A subsequent scheduling pass started that grant on the current worker. Later `visit-managed-warm` calls checked activity and completion. Each run checked one launch, release and byte-identical receipt replay after replacement using simulated Nix and systemd commands.

`hydra-scheduler reconcile` with {bpref "remote-queue-placement"}[external planning] changes realization worker relative to inline policy. Invalid batch worker, extra unary reply, refused connection or stalled HTTP/2 handshake leaves new work ungranted. Original receipt and charge recover despite unavailable plan.

With fixed protobuf plan, reject wrong media type, absent or duplicate HTTP status and duplicate content type or success trailers. Accept parameterized gRPC media type. Preserve non-success gRPC status.

`lean-tests/gateways/Locality.lean` tests {bpref "queue-locality-forecast"}[locality] at admission for inline and in-process pinned HiGHS planning on the named SQLite queue. Synthetic transfer costs penalize the first choice regardless of ties. Preserve chosen worker’s exact grant inputs and hard CPU demand. Missing, duplicate, stale or mismatched estimates, excess CPU demand or failed second solve keep original placement. Competing forecast files block grants.

## Bound queue reads and recover the next page

In `lean-laws`, `DurableQueue.lean` runs `hydra-scheduler reconcile queue.json --once` with SQLite and a scripted loopback planner. Of two requests for one slot, the first plan selects one evaluation on B.

:::table +header
* * Comparison
  * Outcome
* * Second RPC carries only selected evaluation’s offers, original slot charges and CPU estimates
  * With seven of eight CPU units held only C fits. Room for B preserves B.
* * Disabled, absent or malformed forecast, wrong evaluation kind or comparison over configured 1 KiB
  * No second RPC. Keep B.
* * Missing second response message or valid empty selection
  * `unavailable` or `declined`, respectively. Keep B.
* * Rival takes slot during comparison
  * Only rival granted. Local controls preserve valid first plan on comparison exception and reject first plan for another snapshot.
:::

:::table +header
* * Window test
  * Cursor and grant
* * Backlog over protobuf budget
  * Report and skip individually oversized request. Reject batch with eligible generation outside window without advancing cursor. Valid empty replies advance independent `--once` processes.
* * Full wrap
  * Refuse stale cursor write. Different evaluation scope set has independent anchor.
* * Running queue
  * Offer both alternatives for next generation. Retry remaining choice after exact policy veto. Wrap and admit original-window work.
* * Delayed first exchange uses most of sweep budget
  * Late fallback cannot extend deadline or grant.
* * Larger window
  * Reduce server request, server reply or client reply limit separately to block oversized grant. With 400,000-byte window and limits at both endpoints, recover exact original grant.
:::

{bpref "bounded-registration-pages"}[Registration paging] rotates independent processes through two evaluation scopes and the realization registry. Recover pending proposals outside the page and observe later registrations. SQLite wrapper rejects unbounded reads. Under continuous appends a newer operation previously won returning capacity. Fixing the upper bound per pass revisits older deferred work given append-only histories, successful cursor advances and writers respecting the bound. When only one of two offers fits the remote byte budget, send the numeric prefix first. A later process resumes at the unsent offer.

Three instrumented SQLite passes control registration modification time. A change during empty scan lets the {bpref "registration-wake"}[hint] skip one delay. Timed scan still finds work without hints. Unrelated changes authorize nothing.

### Return capacity around a page visit
%%%
tag := "scheduler-capacity-on-visit"
%%%

`RegistrationPages.lean` runs two one-slot histories. Each uses fourteen cold `hydra-scheduler reconcile --once` calls, alternating evaluation and realization pages of one row. Append a realization between successive realization turns. Check the oldest realization’s binding and offer and compare the committed cursor with the expected row and round bound after every realization turn.

The cursor crosses the oldest realization on turns one, three and seven of that source. After each of the first two crossings the fixture releases a terminal hold. A younger request wins each time. Resolve the second winner and move only its release across the seventh turn.

* Release just before the turn. The oldest realization gets assignment zero, a matching journal entry and grant receipt, and the only hold.
* Release just after the turn. The slot ends free and the oldest realization still has no preparation, reservation or dispatch.

These finite histories illustrate the {bpref "missed-page-budget"}[need for capacity on a visit]. The fixture resolves and releases grants directly under one local authority. Worker start and progress through concurrent writer loss require separate evidence.

## Upload and validate a placement snapshot

`PlacementBoundary.lean` imports placement authority and generic request/reply session only. Concrete scheduler snapshot, plan, validator and caller must stay unavailable. The length example accepts the requested string and correct length, rejecting even equal-length substitutions.

:::table +header
* * Loopback `PlacementUpload.lean`
  * Invariant
* * {bpref "native-placement-upload"}[Snapshot and result] larger than default message
  * Check exact input, complete plan, session limit, two-message unary request and release. Gaps, changed page replay and early or wrong close never call planner. Correct close replay returns result without another call.
* * Simulated lost `Finish` reply with explicit transition times
  * Idle receiving and completed sessions expire. Running solve survives, refuses release and returns `UNAVAILABLE` on repeated `Finish`. Completion renews interval. Replaying retained solver failure refreshes it. Reject second completion. No client disconnect.
* * Decoded pages at {bpref "placement-upload-reader"}[result reader]
  * Preserve returned order even if it reverses the reference plan. Reject changed IDs, incorrect or noncanonical positions or totals, empty or overflowing pages, short prefix, repeated requests and individually feasible choices exceeding aggregate capacity.
:::

A peer can declare zero where reference planning selected two. Empty remains feasible. {bpref "placement-upload-finish"}[Finish] relates count to retained result only with matching response delivery and faithful decoding. Release acknowledgement can also encode zero.

* Independent {bpref "snapshot-validation-equivalence"}[validation] accepts 2,048 reverse-order selections. Reject extra held unit, same request with different offer and changes to kind, machine or charge.
* Second loopback server takes 2,048 alternating evaluation and realization requests plus zero-charge final work. Under held load {bpref "snapshot-planner-equivalence"}[first fit] chooses first offer 2,046 times, one fallback, skips one and includes final work. Duplicate ID yields identical local and upload-client errors without another planner call.
* Independent generated protobuf client and opt-in scheduler CLI returned 96 exact placements in bounded pages for a 4,722,955-byte snapshot with default 256 KiB envelopes.

## Admit a proposal against current capacity

:::table +header
* * Fixture
  * Authoritative result
* * Two valid native gRPC proposals on independent channels for one slot
  * Durably prepare both and submit concurrently to SQLite. Winner reads exact receipt from settled journal. Refused proposal remains pending with original arguments and no authoritative receipt.
* * `lean-denotation` scoped SQLite loop
  * Reopened pending journal recovers prior commit. Failed pending inventory blocks new submissions. Wake and release permit exact retry. Policy deferral preserves arguments without grant.
* * {bpref "durable-queue-admission"}[Headless queue]
  * Abort preparation or receipt retention after grant and on recovery. Each unavailable pass reports failure and exits unsuccessfully. Committed grant remains visible in ledger and output. Next successful pass restores dispatch.
* * {bpref "headless-named-capacity-admission"}[Named capacity]
  * Separate queue processes place on different workers sharing one I/O limit. Both remote planners see free capacity. One grant remains charged through restart and settlement repair. Loser retains proposal until exact release permits acquisition.
* * {bpref "sqlite-named-capacity-ledger"}[SQLite] and {bpref "postgres-named-capacity-ledger"}[PostgreSQL] reservation stores
  * Race for one shared unit. Retain predecessor charges through takeover. Check maximum signed quantity, explicit zero versus omission and a settled winner observed through its predecessor.
* * PostgreSQL storage controls
  * Suppress the charge insert and require rollback of the comparison. Redirect a live handle to an identically configured pool and require refusal. After immediate writer restart recover the original grant, rejected comparison and exact load.
:::

The {bpref "scheduler-admission-reporting"}[structured report] uses decimal strings for unsigned IDs above signed range. Another scheduler session recovers exact operation and assignment after aborted receipt retention. Empty proposal is valid. First plan failing local validation gives `invalidPlan`. Returned planner error gives `plannerError`, thrown exception `plannerUnavailable`. Remote adapters can reject malformed input before returning plans. Reports omit protected input and raw errors. Observer returns even on simulated diagnostic write failure.

## Compare planned costs with live measurements
%%%
tag := "check-measurement"
%%%

The {ref "check-placement-commands"}[measurement command] runs the guest checks and saves decision records.

:::table +header
* * Batch effect in `PhaseAdvice.lean`
  * {bpref "phase-advice-effect"}[Comparison]
* * `unavailable`
  * No usable comparison reaches checker.
* * `declined`
  * Selected work dropped or reordered despite possible forecast validity.
* * `preserved`
  * Same plan after restoring hard charges.
* * `changed`
  * Different plan after restoration. Even an all-zero forecast can change alternatives on one machine.
:::

Effect alone cannot explain selection, admission or performance. Inline and loopback tests compare `planning` event `phaseAdvice` with final choice and original charges. Inline reporting preserves grant and assignment. Omit field for disabled comparison, empty proposal, planning failure or admission. A rival can win after remote change. Policy can block preparation. Next batch in the sweep reports `plannerError` without inheriting advice.

Opt-in `scheduler-measurement` runs without and with synthetic forecasts, then in reverse. Fresh processes and SQLite state share one guest and OS caches. Reference gRPC planning selects A without advice and B with `changed`.

* Require one grant, one Iets `--no-instantiate` launch, exact selected journal binding, other journal empty and successful settlement through replay. All four reports agree on hash-derived name, system, attribute, derivation and outputs.
* `trustDirectSuccess` assumes successful direct reply covers the entire evaluation-only workload. No independent cgroup join.
* Planning includes validation, reconciliation includes CLI startup, observed grant to seal includes dispatch and polling. Wrapper reports Iets wall time, child CPU and Linux maximum RSS including waited descendants. RSS does not sum concurrent use. No contention measured. Worker changes preclude isolating overhead or inferring speedup.

The same guest also runs `MeasuredQueue.lean --paired` before the background services start. For each of 1, 2 and 4 pairs register one Iets evaluation and one independent Nix realization per pair. Both A and B offer one slot per pair and share twice that many slots. Each request needs one worker slot and one shared slot. Both planners must fill every request, a direct cardinality upper bound. Ties may place the same request differently.

* Run first fit then HiGHS, reversing order for two pairs. Reuse the same paths with fresh registrations, ledger, journals, homes and private stores. Compare initial snapshots, complete registration rows, successful report identities and exact build bytes. Check each selected call against its charged grant, proposal receipt, assignment zero and terminal success. Require zero final charges.
* Both callbacks use the queue's planner interface locally. Time the planner including any internal checks, then time an explicit validation replay. HiGHS includes the external process. Neither timing includes SQL admission.
* Mark batch readiness just before reconciliation. After admission two Lean tasks independently consume the selected A and B subsequences in registration order. Each task waits for settlement before starting its next action. Each worker’s first wrapper must arrive before either launches its child.
* Use the guest monotonic clock to bracket Iets and builder shell launches around process creation and record return from waiting. Require each interval inside its own execution and settlement window. Report bounds on ready to launch and launch to observed completion. Launch delays include earlier work on that worker and a separately timed rendezvous. Report overlap of the first two waits after launch. Even positive overlap cannot establish simultaneous child execution. Guest OS caches are shared.
* These tied trials omit advice. Separate checks compare both planners when samples disappear or advice expires, and run both proposed plans through durable admission after a rival takes the last slot. They establish fallback and exact retry independently of the timing comparison. This bounded harness does not measure throughput or continuous queue service.

Three `MeasuredQueue.lean` trials meter background services on that guest. Each worker has one spinning or sleeping systemd service. Pin boot, unit, invocation and cgroup. Average each over a monotonic interval before advice. Both offers use synthetic history 1900 milliCPU against 2000. Within five stable samples require busy above 100 and at most 2000, idle at most 100.

:::table +header
* * Live observation
  * Evaluation grant
* * A busy
  * B.
* * B busy
  * A.
* * A restarts during observation
  * Invalid reading. A with `unavailable`.
:::

Check exact grant, worker and shared charges and no initial build grant. Reject other authority name. Selected logical endpoint runs Iets `--no-instantiate` once successfully. Build waits through post-seal pass. Accept local capture completion as join only after matching call, descriptor, assignment and terminal result.

Release permits first fit on A without further CPU advice. Managed Nix builds in private store retain charge until disclosed join receipt. Require exact `realized` bytes and zero final charges. Neither action runs inside metered services. Tests assume local Nix waits for this builder. General descendant quiescence and speedup remain open.

# Comparing worker stores
%%%
tag := "worker-locality-checks"
%%%

Run `nix build -L --no-link .#checks.x86_64-linux.lean-laws` for {ref "worker-locality-deployment"}[worker locality]. Regenerate bindings with pinned `protoc`, built `protocGenLean4Grpc` and `bash packages/compute/worker/implementations/grpc/HydraWorkerRpc/Grpc/Footprint/regenerate.sh`.

`PhaseAdvice.lean` gives two requests identical four synthetic scores under different input sharing patterns. {bpref "placement-transfer-estimate"}[Comparison] moves only request two from A to B both times. Counting missing paths once per destination raises bytes by 896 with sharing and lowers them by 128 without. No Nix or HTTP.

`WorkerFootprint.lean` checks the unary handler and provisioned observer. Reject omitted count or valid zero replayed from another invocation of the same proposal. `WorkerFootprintNix.py` checks exact scripted `path-info` commands for direct daemon and managed local target. Two cache queries discover derivation and input before one destination query.

:::table +header
* * Observation
  * Missing bytes
* * Single root
  * 128 empty, 37 missing derivation only, zero with both registered.
* * {bpref "worker-footprint-group"}[Group] of 37- and 41-byte derivations sharing 91-byte input
  * 169 empty, 78 missing derivations only, zero with all registered. Two proposals for first alone give 128 empty.
* * Absent source input, omitted target row, registered derivation without reference or size mismatch
  * No estimate. No live store or traffic inference.
:::

Changed origin or target and mixed profiles prevent queries. Second message or duplicate key prevents observer call. Reversed order invalidates reply.

Linux `WorkerStartup.py` checks configuration before listening. A single daemon destination requires direct cache on every dynamic scope. Reject mixed stores, missing claimant, invalid identity and managed daemon routes.

## Test a cold store and shared prerequisites

The managed preflight probe calls the launch check in a private rooted store without taking a grant. With the signed HTTP fixture, an empty store and a second check on the fully populated store each fetch three archive bodies, one per URL. The driver compares completed body sizes with the advertised file sizes and verifies all three local paths. Withhold one remote input archive and require a matching HTTP 404 and a failed check despite the complete local inventory. These counts describe this fixture. They do not bound concurrent checks or transport retries.

`WorkerLocality.py` bypasses browser and evaluation using registered intent, two direct named loopback workers with `trustDirectSuccess`, signed origin and private stores.

:::table +header
* * One-job trial
  * Observation
* * Before submission
  * Two derivations lack the same builder on worker one. Each single estimate includes it. Group counts once, rejects another store scope and preserves inventory.
* * Both lack derivation
  * First also lacks static builder, second lacks small data file. Equal path counts. Move inline choice to second. Reverse cached inputs to restore first. Store identity mismatch retains first with `unavailable`.
* * After planning
  * Inventories unchanged. Match event, grant and charge. Restart without advice retains grant. Verify settlement, output bytes and paths at winner only. Count newly registered input NAR bytes uncompressed, excluding output.
* * Cache changes after grant
  * Move the cached builder from the winner to the other store after registration and grant. Reconciliation retains the operation, assignment and charges. The original winner builds and settles. In the pinned fixture its new input registrations grow from 840 to 1,324,008 uncompressed NAR bytes. These counts exclude output and measure store registrations.
:::

The signed HTTP variant gives each worker its own loopback cache endpoint. Record planning metadata separately at both endpoints, including the cost of considering rejected offers. Before dispatch in the advice trials, read the winning descriptors from held grants. Check the claimant, worker scope, target selector and private inventory. Ask the worker for the missing input size again using those exact proposals, singly or together for a shared destination. A changed scope must give no estimate. This is a fresh observation after admission. The planner does not log its original byte samples. Count this probe separately. Neither phase fetches an archive.

For one pinned run the winner reported 840 missing NAR bytes. With the builder still present its endpoint served 532 compressed archive body bytes. Moving the builder after the probe raised that count to 600,412. The inline run without advice used the first worker and fetched 600,276 archive bytes. Compare completed cache responses with signed archive metadata and independently verify the resulting paths. Counts vary with the inputs and compression. They exclude local verification reads, headers and transport overhead. Client receipt and cross-host traffic require separate evidence.

In two more runs, let the real copy succeed and return an error to the worker before it can confirm staging. Require the same proposal and receipt, a held charge, no launch record and a verified input closure. Keep all inputs in one run and delete only the derivation in the other. Probe the same winning proposal again, then retry dispatch without replanning.

:::table +header
* * Winning store before retry
  * Missing NAR bytes
  * First copy body bytes
  * Retry body bytes
  * Net new input NAR bytes
* * All inputs retained
  * 0
  * 532
  * 0
  * 840
* * Derivation removed
  * 712
  * 532
  * 396
  * 840
:::

Only the deleted derivation transfers again. Both trials settle the original assignment and verify the same output. Count repeated archive responses even when final inventory deltas agree. All eight HTTP locality cases passed in the same `0f5f3840` package. After the builder moved, the original 840-byte estimate preceded 1,324,008 NAR bytes in the final destination inventory. The archive body count was 600,412 compressed bytes. The estimates and inventory count uncompressed NAR bytes. HTTP body counts exclude metadata and transport overhead.

In the stable HTTP locality trial, cross the two live ports after granting work to the second claimant. The held sweep reports an unconfirmed command for that grant. A separate `Bind` using the stored handle and pinned scope receives `scopeRejected` at the first listener. The same assignment retains its charge without a launch record. Neither inventory nor cache log changes. Restore the routes and the second worker completes that assignment. An earlier footprint observation cannot establish where a later command goes.

In another trial the authority grants the second worker assignment zero, but a SQLite trigger blocks recording the receipt in the proposal journal. The scheduler reports the grant and exits unsuccessfully. Omitting that worker’s route leaves the exact charge held without a launch. Restoring the route lets the held consumer build and release the assignment while the journal entry is still pending.

Remove the fault and restart reconciliation without locality advice. The authority supplies the same historical receipt. The journal settles, the slot stays free and no new preparation is allowed. These {bpref "scheduler-progress"}[progress checks] exercise a finite recovery schedule with a restored worker and responsive authority.

Two-job trials derive missing paths from origin closures and initial registrations. One shared missing input and separate equal-sized inputs yield identical individual scores. Example A and B scores were 2032 and 4192 bytes for job one, 2152 and 2032 for job two. Check inequalities since sizes vary.

:::table +header
* * Comparison
  * Shared input
  * Separate inputs
* * Both on A
  * 3048 bytes
  * 4184 bytes
* * Additive split, second on B
  * 4064 bytes
  * 4064 bytes
* * {bpref "worker-locality-accounting"}[`perStore`]
  * Both on A
  * Split
:::

Require four individual reads and one joint read for original pair on A. Joint failure alone keeps both grants on A even without sharing. Valid veto and failed observation both give `unavailable`. Verify operations, descriptors, charges and unchanged inventories. These local-origin trials stop before launch.

Repeat the shared-input comparison with signed HTTP caches through settlement. With `perOffer`, each winning worker measured 2,032 missing NAR bytes and fetched the shared input once. With `perStore`, A measured 3,048 bytes for both grants together, fetched that input once and built both outputs. B served no execution request. The verified new input registrations matched each estimate. In this run the 1,016-byte registration saving reduced total compressed archive bodies from 1,176 to 1,164 bytes. Planning alone fetched 4,560 metadata body bytes per endpoint in each trial. Requests served from a worker’s local cache contribute no HTTP body bytes. A second settled sweep must leave both server logs unchanged.

## Interpret source and destination verification

Two Nix 2.35.6 probes distinguish registrations from contents. Network savings require measuring import and verification through dispatch.

:::table +header
* * Metadata only
  * Missing NAR bytes
* * Two paths over HTTP, one cache information request and two path metadata requests
  * 262736 empty, 480 partial, 0 warm. File replacing store directory gives no estimate.
* * File cache, 472-byte derivation and 120-byte input
  * 592 empty even with unregistered input copy. Zero warm even after deleting input but preserving registration. Missing source input metadata gives no estimate.
:::

# Worker admission after controller replacement
%%%
tag := "check-worker-recovery"
%%%

`lean-laws` checks import closure in `WorkerImports.lean`. Worker session, cache, observation and completion proofs, supervised execution, named consumer and generic projection must exclude selected Nix, Iets, database, gRPC and protobuf adapters even privately. SQLite histories require explicit `HydraWorkerRecoverySQLite.Recovery` or `HydraWorkerRecoverySQLite.ReservationScope`. Imports cannot establish physical quiescence.

Three-guest `worker-admission` passed with one native Lean gRPC worker process and SQLite holds throughout.

:::table +header
* * Fault
  * Recovery
* * Controller dies before admission reply
  * Fresh controller recovers exact handle with same grant.
* * Start reply blocked after external child acknowledges and writes PID
  * Replacement replays Start. One child logged. After stop at exit gate, join and retirement busy, competing allocation refused. Join after exit retains charge until retirement.
* * Retire unused permission, race two controllers for successor in reused slot
  * One new start, one already-started reply, one successor PID. Reject delayed old Start while successor lives.
:::

Worker restart and external builds outliving their client need separate evidence. `worker-recovery` kills the supervisor during a Nix daemon build. New native gRPC worker on the same SQLite pool refuses Bind and Start on consumed permit. A separate durably retired unused permission recovers and releases. Opening the gate yields output but charge persists pending quiescence. Previous worker settled prematurely during the live build.

The same VM interrupts the packaged scheduler after an unused retirement commits. Successive scheduler processes each release one old hold, first with the claimant missing from the roster and then with an unreachable route. A claimed predecessor and the current assignment remain charged. Two recovered units admit a fresh grant. See {bpref "named-sqlite-unused-settlement"}[SQLite settlement].

## Recover a launch or retirement after restart

:::table +header
* * SQLite fixture
  * Recovery invariant
* * `lean-laws` {bpref "managed-worker-recovery"}[managed worker], four Lean processes
  * Consume permit, reopen with exact boundary evidence, replay retained confirmation and release. Conflicting identity cannot consume second grant. Foreign occurrence cannot release original hold. Superseded recovery preserves replacement charge.
* * {bpref "scoped-worker-recovery-sweep"}[Sweep], three fresh processes without handles
  * Find scoped retired and resolved work. Preserve current unretired claim. Skip failed superseded observation, settle it next process. Exclude released, ordinary, unused and foreign claims.
* * Bounded sweep
  * Pass failed observation, settle later entries and wrap. Two workers race retry. Exactly one releases original hold. Current unretired grant stays charged.
* * Launch journal
  * Identical grants in status-only and evidence pools in one file. Activation, consumption, resolution and release preserve other authority and hold.
:::

## Alternate service across held pages
%%%
tag := "check-paired-held-visits"
%%%

In the first nine visits, `NamedRealizationScope.lean` accepts five jobset triggers through the SQLite registry, registers one realization directly for each attempt and runs named admission. Start with holds A and B. Add C, D and E before calls two, four and seven respectively. Reopen the realization consumer for each one-row pass. Check the worker scope, full handle, Bind and Observe, then the saved tuple and upper request bound. A stale revision cannot overwrite the first saved page.

* With cursor updates, the visits are `A B | A B C | A B C D`. The three cuts end at B, C and D. The controlled transport answers Observe on even calls. Calls three and six begin {bpref "sqlite-held-pairs"}[matching prefixes] for A and C. Both miss service in the second round and receive an active observation in the third.
* Suppress updates after the first marker. Every later comparison reports a loss without a competing winner. The remaining eight visits in this first segment all concern B. Four return a successful observation.

At turn nine both traces hold five pending grants. Add F before turn ten. Then retain a controlled result for A and admit G. The advancing consumer visits B through F before returning to A on turn sixteen. It submits the exact report and the SQLite authority commits. When the marker stays at A, the consumer keeps visiting B and A stays pending. Register H and check both histories through turn eighteen. Both keep seven charges. B through G stay pending, H has no dispatch, and A’s launch stays claimed. The controlled worker reports active during retirement. The fixture checks finite polling, decision and charge retention with controlled replies.

## Match worker scope and reject stale replies

:::table +header
* * Boundary
  * Required behavior
* * `WorkerStartup.py`
  * Two independent SQLite ledgers, only one tracking launches. Redirect scope setup, activation, authority discovery or enabled read individually. Each mismatch stops startup with both dumps unchanged. Correct configurations start. Untracked launchers and writable copies remain outside coverage.
* * `NamedRealizationScope.lean`
  * Controlled transport, identical dispatches in separate histories, one resolved. Reject crossed journal, changed assignment or path swap after scope read. Match scope at Bind and Observe. Changing after Bind blocks Observe and local retirement. Original binding retires unused permission only in terminal history.
* * {bpref "shared-work-cancellation"}[Cancellation] across jobset scopes in `NamedRealizationScope.lean`
  * Replay the same trigger in each scope. Identical realization offers receive separate grants and charges. Named admission rejects a unit-mode withdrawal. Cancel one key directly at the authority. Both charges remain until the held sweep retires the unused launch and releases just its charge. Only the sibling receives Bind and Observe. Its local error leaves it pending, claimed and charged. This tests independent grants. Sharing a launch and authorizing subscriber withdrawal remain open.
* * {bpref "controller-worker-dispatch"}[Native controller]
  * Distinct loopback channels. Drop validated Start, completion and settlement replies. Reopen SQLite ledger and caller journal. Recover grant and replay completion and settlement with one launch. Controlled local result without separate trusted quiescence leaves charge and sends no settlement.
* * `WorkerDispatch.lean`
  * Revoke unused permission while identical dispatch runs elsewhere. Path swap during release blocks both scopes and cached observation. Restoring original permits one release. Second stays active and charged.
:::

Three local workers share SQLite ledger, scope and launch journal with separate caches. B and C bind before A starts. Controller discards A’s successful Start reply, recovers exact grant and retries through B over loopback.

* B reports pending and refuses consumed grant. A commits {bpref "worker-guarded-completion"}[success] in ledger. B’s {bpref "worker-cache-observation"}[Observe] remains pending. One execution, permission consumed, retirement release unconfirmed, direct settlement busy and charge retained.
* In {bpref "worker-pending-retirement"}[managed retirement], B remains pending despite `retiredClaimed`. Record exact join before releasing on settlement. Pending C cannot start retired work. With no callback evidence, C recovers retained evidence and settles without duplicate release. Synthetic action and join cannot measure OS quiescence.

`WorkerCompletionEcho.lean` injects each protobuf completion status with and without reservation scope. Require exact derivation, output name and path. Changed claimant or scope, absent evidence or status overflow prevents confirmation. Accept 32768 bytes, reject one more. Codec disagreement can obscure committed decisions. Match versions and reconcile original command.

## Observe a worker through the web gateway

{bpref "web-native-worker-realization"}[Native web dispatch] passed with pinned Lean, SQLite and Nix. HTTP trigger journals fixed evaluator report. An unanswered worker handshake leaves one charge without launch claim. Reject direct-mode replica on same registry. Matching alias with different prepared derivation rejects descriptor before claim or build.

:::table +header
* * {bpref "movable-native-worker-endpoint"}[Route migration]
  * Result
* * Port change alone or changed worker name
  * Address-bound registry refuses port change. Renaming preserves old policy.
* * Empty registry
  * Migration creates no scope. Explicit fresh startup can initialize.
* * Exact migration and replay
  * Activate original grant. Preserve grant and scope. Separate ledger with identical grant but distinct scope refuses Bind without claim.
* * Proxy discards Start reply
  * Fresh gateway at actual worker address recovers original attempt. One Nix build, selected bytes and historical result through later gateway. No whole-attempt evidence, slot charged.
:::

{bpref "web-dynamic-worker-realization"}[Dynamic worker] uses HTTP, native gRPC, SQLite and private Nix store. Two unrelated derivations under one scope have unknown output paths. Cut completion reply after guarded commit, kill gateway, stop worker and delete first output. Fresh gateway reports historical path. After second build verify both grants, learned paths, NAR hashes, sizes and one invocation per grant.

{bpref "native-web-retirement-authority"}[Native retirement] replaces SQLite assignment as original successful output arrives. Earlier gateway submitted stale proposal. New gateway rechecks grant and sends only retirement on reopening. Separate injected worker quiescence permits old release while successor stays pending and charged. Successor terminal decision yields no original output path.

## Recover a managed delivery after a lost reply

At `5c1b85286` on `x86_64-linux`, the `hydra-managed-warm-issuer-postgres` package built and `managed-warm-worker-service` passed with PostgreSQL 17.12 and Nix 2.35.6. The `managed-http` fixture used the same {bpref "managed-warm-assigned-issuer"}[issuer executable] with a wrapper selecting an isolated source store. The build and systemd commands were simulated.

HTTP Force produced one managed launch. GET showed the named result before the evaluator sealed its report. With the trigger writer unavailable, a replacement gateway recovered the original invocation and output and refused a fresh trigger. The issuer rejected a different worker instance, a changed NAR hash and a missing provisional root before handover.

After source garbage collection, the sender copied both paths once to a second local store. The receiver retained them but lost its installation reply. After receiver garbage collection, retry recovered the same reference. A fresh historical GET confirmed publication. A missing acknowledgement, one for another invocation or a stopped receiver left the result visible without publication. The loopback test assumes protected histories and authenticated endpoints. It establishes no cross-host availability guarantee.

## Wait for a managed build to settle
%%%
tag := "check-managed-settlement"
%%%

Linux kills a controller after an independent executor starts a gated action and delegated process, both directly owned. The replacement {bpref "supervised-executor-settlement"}[executor adapter] retains the hold during manager outage and after primary join alone. Reject foreign fence, different work under same occurrence name and join citing another fence. After both join recover checked result, commit completion and confirm quiescence separately before exact settlement.

A copied terminal record with or without result gives neither result nor quiescence for another admission. Bind new records to grant and boundary. Exact legacy admissions recover original evidence. Failed executor provides no quiescence.

`ExecutionBoundary.lean` tests {bpref "managed-nix-retirement"}[retirement] without Nix or systemd. Two pending caches share one SQLite journal. One claim succeeds, second worker records prevention and both confirm quiescence with the hold charged. Resume a callback delayed after permission check.

:::table +header
* * Boundary
  * Effect
* * Two names for one directory
  * Prevention blocks callback.
* * Separate copies of `boundary.json` and `ledger.json`
  * Callback enters, sets flag and joins in original directory despite journal prevention.
* * Decision moved aside in the same directory
  * Original and replacement workers confirm quiescence. The delayed callback enters despite the matching ledger and execution identity.
:::

With the decision in place, a changed work descriptor under the same occurrence cannot enter or borrow retirement evidence. A different generation can enter its own slot. The {bpref "managed-nix-decision-fence"}[fence] requires protection of the actual decision name.

The fixture also claims then cancels a current assignment. A controlled delayed callback enters before the decision fence records retirement. Recovery reports it busy and keeps the charge. Late completion conflicts. Joining the callback enables settlement of the exact hold. The fixture exercises a controlled callback and SQLite admission state.

`managed-nix-worker` passed on one Linux guest with a warm native worker built using pinned Lean. {bpref "managed-local-nix-execution"}[Local realization] rejects daemon-selected profile.

* Gate sandbox builder by FIFO. Record retirement and kill supervisor after detached executor starts build service. Replacement blocks duplicate Start and keeps charge. Descendant closes inherited pipes but remains in cgroup after Nix exits with output.
* Block inventory reads through final exit. Hold persists until restored route lets same worker record exact quiescence and release without controller settlement. Request stays pending. Exact settlement retry is inert.
* Packaged gateway and single evaluator report use a fresh one-slot pool. Dispatch prepared output over native gRPC. Require charge through descendant lifetime, then whole-attempt evidence and release in exact ledger row and successful HTTP output.

The {ref "kubernetes-failure-checks"}[Kubernetes checks] cover two workers, separate stores and Service routing.

:::table +header
* * Recovery case
  * Expected outcome
* * `managed-nix-evidence`
  * Output visible before cgroup closes. Completion awaits descendant. Exact evidenced decision survives committing supervisor loss.
* * {bpref "managed-nix-result-recovery"}[Supervisor killed before gateway sees result]
  * Original detached cgroup, one build. Readable artifact remains charged until final exit. Replacement recovers checked result. Gateway records success and recovers slot. Earlier worker recorded join without recoverable result.
* * {bpref "managed-nix-joined-failure"}[Sandbox builder error]
  * Descendant retains slot beyond Nix exit and replacement. Join permits retirement and release. Original generation stays pending, launch replay refused, slot reusable. Injected manager launch error lacks terminal evidence and retains charge through replacement.
:::

The [managed cloud workload](https://github.com/ConnorBaker/hydra/blob/a92d109e34e7b32a5d3b9da1e33f51069a8dff09/examples/managed-cloud/workload.py) passed at `a92d109e3` on x86-64 Linux in 32.34 s (32.79 s including cleanup). The fixture allocated 2 GiB each to three local NixOS guests running the frontend, evaluator and builder respectively. The frontend kept the web gateway and PostgreSQL 17 live while the driver sent SIGKILL only to `hydra-cloud-controller.service` during a cold build. The gateway replayed the original trigger and rejected changed intent.

The driver restarted the controller with the output lock still held. The same request, generation and assignment retained the slot and launch occurrence. From issuing the kill to observing release took 5.493 s, including the controlled wait for the lock. The driver verified one release, whole-action join evidence and the greeting on the builder. The evaluator still lacked the output. A fresh trigger completed a distinct evaluation and launch with its own release. It could reuse the output. Hosted deployment, automatic replacement and frontend or database failover remain open.

```
nix build -L --no-link .#checks.x86_64-linux.managed-cloud-workload
```

## Pause and resume competing builds
%%%
tag := "check-cpu-arbitration"
%%%

The {ref "cpu-arbitration-deployment"}[CPU arbitration] checks run separately from the guest.
Use `nix build -L --no-link .#checks.x86_64-linux.cpu-policy .#checks.x86_64-linux.cpu-arbitration` to test the sampler and its caller.

:::table +header
* * Simulation
  * Required behavior
* * `subprojects/hydra-cpu-policy/src/tests.rs`, synthetic threads and cgroups
  * Younger build qualifies at five seconds despite reversed IDs. Lower leader demand or host memory clears recommendation. Gap, changed invocation, moved thread, existing freeze or missing frozen-time counter discards comparison.
* * `subprojects/hydra-cpu-arbitration/test.py`, files, pipes and simulated manager
  * Exercise expiry, lost acknowledgements and ambiguous writes. After path replacement, retry a failed thaw write and a failed readback on the original file alone. A missing owner lock or existing freeze prevents writes.
* * Watchdog sample age
  * Expiry at 500 ms before the first or during the second manager query leaves the registration unspent. Expiry while reading the freezer or polling the control pipe consumes the opportunity without a write. A 250 ms read counts toward reported age and leaves 1.75 s on the original timer. Age measures the last userspace check before requesting a pause. Kernel latency remains outside this check.
* * Helper ready four ticks late
  * Discard earlier choices. Clear tick sends nothing. Forward only subsequent fresh choice. Changed or missing pair, expiry, malformed frames or closed pipe blocks new holds. Timely activation under contention remains open.
:::

`nix build -L --no-link .#hydraJobs.nixosTests.managed-nix-cpu.x86_64-linux` runs an isolated two-CPU guest. Three local managed builds share numeric request and assignment IDs across distinct scopes and SQLite ledgers. Two opt in. Ordinary and older load must leave idle younger build alone. Sustained demand from both participants must pause the younger one. Its memory and slot remain charged. CPU stays flat over at least 50 ms while peers advance. The VM passed at `bd385719` with the revised clock reading, before the service replacement and per-child CPU checks. The clock excludes a scheduler delay after the last counter sample. Both interventions assume the separate watchdog can run.

One busy child opens the reply file before the pause. The guest identifies it through the original builder’s child list and pins a process descriptor. After observing the freeze, the guest sends a fresh challenge into that build’s sandbox. The reply stays empty through the peer progress window. After observing thaw, require the exact reply and recheck the same live child, open reply file, cgroup and grant. This relies on guest access to `/proc` and on that child being the only writer in the test builder.

:::table +header
* * Intervention
  * Required observations
* * `HYDRA_CPU_PAUSE`
  * Kill paused build’s arbiter through pinned process descriptor. Observe thaw within five seconds of cut, CPU progress, unchanged invocations, original holds and no early join. Check the child’s answer with the arbiter dead. The test cannot distinguish release by pipe closure from timeout or order the write against controller death.
* * `HYDRA_CPU_REPLACEMENT`, after the loss trial thaws
  * Restart the younger worker on its ledger and start a new arbiter. Require new service invocations while the build invocation, pinned child, cgroup and reply file stay the same. The original registration must still show its spent nonce and block a shared lock. Quiescence and settlement probes must keep reporting an active, charged build.
* * `HYDRA_CPU_EXPIRY`, fresh boundaries and outputs
  * Stall decision process only, pipe open and watchdog running. Younger unit frozen after stall then thaws, uses CPU and answers before controller resume. Two-second lease requires at least 1.5 and under 5 seconds cumulative freeze. One pause with `reason=deadline` and `release=cleared`. `proposalAgeMs` measures sample age at the last userspace check before the freeze write.
* * Replacement or resumed arbiter
  * Two four-second windows each show increasing CPU ticks on the pinned child and CPU use on all three builds without further freeze. Controller writes may include empty samples. The younger registration stays spent and all slots remain charged until builder release. Check the child’s process descriptor for exit when the settlement command returns.
:::

At `b053eea2` both scenarios settled the three original grants with verified outputs. The guest observed thaw about 26 milliseconds after killing the arbiter. After worker and arbiter replacement, cumulative frozen time stayed at 63,278 microseconds and the pinned child gained 40 and 43 CPU ticks in the two windows. In the separate stall trial the guest observed thaw after 1.95 seconds while the arbiter was still stopped.

At `79ffd1bc1`, the Linux guest pinned the younger build’s systemd invocation and cgroup v2 path, boot ID, device and inode. The same pin survived replacement of the worker listener and arbiter. The collector measured 110,365 CPU microseconds over 219,991 elapsed microseconds after replacement. In the fresh expiry trial it refused both the prior scope identity and the current path with only the old inode substituted. Neither refusal emitted a sample. Restoring the correct pin measured zero CPU while waiting and 79,874 CPU microseconds over 137,049 elapsed microseconds after thaw.

Direct reads of `cpu.stat` during the freeze showed zero CPU for the younger build in both trials. The older and ordinary builds gained 31,295 and 56,611 CPU microseconds during the loss trial’s observation window and 47,693 and 51,108 during the expiry trial’s window. The guest checked all three grants per trial while charged and confirmed release with `whole-action-joined`, exit of the pinned child and six verified outputs. The script took 86.15 seconds and cleanup finished at 86.34 seconds. Comparable measurements on real Darwin hardware remain open.

At `ed3f1618b`, a replacement worker refused fresh Start in both probes while the exact original execution remained active and charged. After thaw, the collector emitted no sample for a peer invocation or an unavailable `stat` executable. With the original pin it measured 89,011 CPU microseconds over 160,938 elapsed microseconds after replacement. Both trials settled after the whole action joined. The script took 89.71 seconds and cleanup finished at 89.91 seconds.

The earlier two-vCPU loss trial recorded 61,994 microseconds suspended. CPU use in microseconds was 44,030 for the older build, 45,958 for the unrestricted build and zero for the paused build. Thaw observed about 9 milliseconds after interruption. All outputs verified. Two earlier samples failed joint identity and freshness checks. Guest deadlines imply no general kernel, scheduler or physical response bound.

## Reconnect through PostgreSQL after a route change

Both writer VMs passed with incrementally built native binaries under pinned Lean. Two gateways share an Iets evaluator and managed Nix worker. See {ref "routed-realization-deployment"}[route configuration].

*Gateway replacement on one guest.* In `postgres-native-worker-gateway`, use a fixed writer. Kill the gateway during a FIFO-gated sandbox build with the trigger reply unread. Its peer must recover the receipt and commit a slot refusal for a second jobset while the first builder runs.

Replay both triggers at the reopened gateway. At the second grant, check that `whole-action-joined` evidence released the first charge. Require one evaluation, grant, claim and Nix invocation per jobset. The output paths must differ and both gateways must agree on the results.

*Controller handoff on two guests.* In `postgres-headless-reconciliation`, use a fixed writer.

* Register and replay with both controllers stopped. Check that neither quota has a grant and nothing launches.
* Start the first controller and kill it during a gated build. After the output appears, the decision must still be pending and the grant held.
* Start the remote controller. Before another web read, verify that the same winning grant and execution occurrence reach settlement.
* Restart the first controller. Block the allocator until both hosts try to register a second invocation. Require one Iets launch and one Nix command per invocation. The second command may reuse the output.

*Planner recovery on two guests.* In `postgres-planned-reconciliation`, repeat the fixed-writer handoff with a gRPC planner. Return empty plans for an eligible request and check that no proposals or charges appear. Forward the request to the native scheduler.

Interrupt the controller after a failed charge write and again after a failed receipt write. Recovery must preserve the proposal and exact assignment. After retirement, both hosts must offer the same fresh generation before the next grant uses the released slot.

*Planned publication on one guest.* `postgres-planned-evidenced-worker-gateway` uses managed Iets and Nix against fixed PostgreSQL. Empty plans leave the selected request uncharged. The planner then selects the exact generation once. After write interruptions and replacement of the controller and worker, the reconciler recovers the original proposal and publishes its evidenced output with the planner offline. Both gateways replay the trigger and hide the output after its receiving root disappears.

The SQLite `NativeWorkerGateway.py --planned-published` fixture exercises planned realization before the evaluator seals. It recovers publication after a lost worker reply and planner shutdown. Unmanaged worker capacity stays charged until authoritative retirement. The two fixtures use different jobsets and failure cuts.

*Writer promotion on three guests.* In `postgres-routed-worker-gateway`, run the primary, direct standby and Hydra on separate guests. Withhold the route between receipt and replay of the protected WAL on the standby. Reject stale admission at the former writer, replay the WAL and promote the standby.

Both gateways must recover the trigger receipt. The worker must finish the original build using its retained state. The successor records the result and releases the charge while the former writer retains the claim.

*Route controls.* Reject mixed configurations and attempts to reopen a routed launch pool with a fixed connection.

*{bpref "postgres-gateway-evaluation"}[Shared evaluator quota].* On the successor, check that the same evaluation request still has a released slot grant. Reject a gateway without a quota. Both gateways must return the original trigger receipt. Check the log for a single Iets launch.

`postgres-routed-worker-first-read` tests {bpref "routed-worker-pre-entry-retry"}[pre-admission recovery] with the same incremental toolchain. Release executor during promotion and withhold route through one-minute observation budget. Systemd restarts same unit with new main PID without second submission. Claim remains held without local admission. After publication, restarted executor reads original claim and enters one sandboxed build. Successor settles that occurrence after whole-attempt evidence.

## Compare planned publication across registries
%%%
tag := "check-native-publication-providers"
%%%

`paired-native-publication` runs the same Perl jobset form, managed Iets evaluator, planner and worker on separate guests with SQLite and fixed PostgreSQL. An eligible output reaches the worker while evaluation remains open. Each guest loses the worker's committed reply, then reopens the controller with the worker and planner stopped. The replacement reads the original completion and publishes to the receiving store.

The fixture compares the derivation, named output, grant, execution receipt and receiving closure across the two runs. Both guests replay the original trigger, retire the original hold after worker recovery and hide the path when the receiving root is removed. Each retains its own writable registry and completion history throughout.

After settlement and controller shutdown, deliberately corrupt the generation and then the assignment inside the success reference, one field per trial. Change both persisted copies together. Leave the actual grant, receiving reference, live root and output unchanged. The historical gateway JSON and Perl page must still report recorded success but withhold the worker and output path. Restore the original bytes after each trial and require the verified publication to reappear before testing root loss. This tests {bpref "native-historical-reuse-policy"}[reference attribution] under controlled corruption. It assumes the grant authority itself stays intact.

## Recover managed publication after writer replacement
%%%
tag := "check-native-publication-handoff"
%%%

Run `nix build -L --no-link .#checks.x86_64-linux.paired-native-publication-handoff`. This variant of the {ref "check-native-publication-providers"}[paired planned publication check] keeps the same Perl process and browser through controller and writer replacement. Each guest has one ledger writer. The evaluator’s SQLite journal, managed execution directory, source store and receiving store remain available.

*Cut after the decision.* Hold the evaluator open. After the worker commits, lose its reply and stop the controller, gateway, planner and worker. Require no publication yet. Read the original registration and intent, both charged grants, grant proposal, committed success reference and execution evidence before closing the old writer.

* SQLite. With all clients stopped, use SQLite backup to include the committed WAL. Retire the original files and sidecars. Reopen the replacement at the configured path and check the retired bytes throughout recovery.
* PostgreSQL. Use a private primary and streaming standby. Wait for replay through the flushed WAL position. Stop the primary in immediate mode and check that the old endpoint fails. Check replay again before promotion. Redirect the original service name and keep the primary down.

*Recover the outstanding work.* Check the original rows and physical evidence on the successor before restarting the gateway and controller. With the planner and worker still stopped, require publication of the committed receipt. Query the receiver’s registered closure and indirect root and verify its contents independently. Replay the original form and follow its historical link. Check the exact gateway response read by Perl and the rendered path. Restart the worker for retirement and let the evaluator seal. Run the crossed reference and root removal controls, then restore the original link and recheck the publication.

*Accept fresh work.* Change the source and profile for the same jobset. Submit a new browser token through the original Perl address. The successor may skip invocation numbers. Check its actual invocation, distinct evaluator operation, planner selection, grant, physical launch, native receipt and independent receiving root. The fresh derivation and output must differ from the first. Replay both forms. Require the new invocation to remain latest and verify both historical links against the separate receiving closures. Compare the selected outputs, worker grants, native receipts and receiving closures across providers.

Both checks passed at `e3732c09` on x86-64 Linux. The managed VM test finished in 71.77 seconds. Both guests recovered the original execution receipt and served both verified publications through Perl after the fresh request. The {ref "check-notification-handoff"}[ordinary gateway comparison] recovered the pending sender receipt and accepted revision two in all three source and inbox configurations. Only the separate test consumer recorded the delayed sibling’s effect.

This test exercises a controlled transfer on each isolated guest. It assumes exclusive access and retention of the selected history. The {bpref "terminal-read-handoff"}[protected read] requires a writer exclusion mechanism in a deployment with concurrent clients. Automatic fencing and route promotion remain separate obligations.

## Check eligibility before submission

:::table +header
* * Fixture in `lean-laws`
  * Check
* * `LaunchScope.lean`, private Nix store
  * Input-addressed work stays standard even with missing expected path. {bpref "managed-nix-floating-selection"}[Floating declaration] preserves `^dev` in floating mode without inventing path. Undeclared output fails.
* * Two workers with different {bpref "named-realization-eligibility"}[systems]
  * Compatible second worker gets exact grant. Metadata loss before submission prevents proposal and charge. Incompatible policy preserves pending preparation. Once committed recover charge without resolver.
* * `lean-tests/control/EligibilityReads.py`
  * Sixteen SQLite registrations, two eligible placements each, one free slot. Scripted Nix counts one {bpref "batch-derivation-reads"}[derivation read] per batch and one fresh read for sole submission. Vary metadata source, store directory, derivation, output, declared path and system. Retry malformed or absent replies.
* * Change system before submission
  * Defer first proposal and grant other worker after replanning. Losing observation leaves neither journal entry nor grant. Later sweep in same scheduler sees changed system.
:::

Scripted counts on small documents establish neither speedup nor execution.

## Recover a floating result and its retention root

`ManagedNixResult.lean` replays synthetic terminal records without building. Recover only realized floating `dev` path. Accept matching prior path, reject contradiction or omitted `dev` in evaluator report.

:::table +header
* * Replay input
  * Interpretation
* * Backfilled expected path, changed selection, absent declaration, sibling only, null result path or invented output
  * Reject.
* * `protectedOutput`
  * Protected requires true. Legacy requires absence. Explicit false matches neither but preserves observable quiescence.
* * `lean-laws` production adapter with changed origin store, different derivation or output, or malformed result
  * Block logical success. Preserve exact whole-action observation. Mixed success and failure fields give neither classification.
* * Malformed terminal record or copied from another authority
  * Neither result nor whole-action observation.
:::

`ManagedNixHandover.lean` exercises the helper in a private store. Test launcher substitutes guest store and isolation options, preserving link arguments. Collection removes unprotected floating `dev`. Rebuild with provisional root to survive collection before first check. Reject changed boundary, name or target. Install registry root and retire provisional link twice. Collection retains both paths until registry release makes result collectible.

Local comparison fixed executor `38786519` and alternated full worker and companion under scripted manager with substitute Nix command. After two warmup pairs, companion reached command marker sooner in 34 of 40 pairs, median paired difference about 38 ms including executor startup. This neither explains prior guest delay nor predicts build time. Missing helper supplies no join evidence and retry cannot relaunch.

## Start a remote worker with a fresh permission

:::table +header
* * Native gRPC fixture
  * Execution boundary
* * Two-guest `realization-worker-grpc`
  * Packaged worker with held SQLite dispatch downloads signed derivation closure from separate Nix gRPC origin. Local daemon builds named output. Verify artifact and dependency bytes. Replay returns recorded decision. Output absent at origin. Slot charged without whole-attempt quiescence.
* * Standalone dynamic worker
  * Two fresh grants under one provisioned scope, pinned private Nix store and durable SQLite claims. Instantiate second derivation after first build without reconfiguration. With no expected path verify returned path and bytes. Ineligible system and replacement committed during preflight each leave old permission unused.
:::

Generated output lookup and post-launch recovery after restart require separate checks from the two-guest case.
