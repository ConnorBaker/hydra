import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Durable completion" =>

`completion-history` kills the controller between commit and reply. Both pinned {bpref "sql-completion-adapters"}[SQL adapters] passed these recovery checks. PostgreSQL stays live on a separate guest.

:::table +header
* * Property
  * Required observation
* * Decision recovery
  * A fresh process reads the decision, distinguishes identical and conflicting retries and isolates generations.
* * {bpref "postgres-guarded-completion"}[PostgreSQL serialization]
  * Two controllers visibly queue on a locked request row. Both exit successfully. Exact receipts show one grant for equal expectations, a stale report after replacement or a refused replacement after resolution. Restart recovers the winner.
* * Lost {bpref "recoverable-completion-store"}[grant reply]
  * Before retry, a fresh process reads the exact pending dispatch and work descriptor. After competing replacements, the dispatch and both classes of receipt match the Lean grant model.
* * Replay
  * Earlier refusals replay. Historical grants leave replacements current. Stale claimants or assignments cannot resolve. Winning decisions replay within their generation.
:::

Replacement races use {bpref "postgres-recoverable-grants"}[queued PostgreSQL controllers] or {bpref "sqlite-recoverable-grants"}[SQLite tasks sharing one file]. General {bpref "assignment-grant-recovery"}[grant recovery] still requires correspondence for all covered histories and storage failures.

# Discovering work after controller loss

{bpref "current-grant-discovery-interface"}[Discovery] uses the same crash point on isolated ledgers. A fresh observer receives only connection settings on another PostgreSQL controller guest or the same SQLite guest.

* Ledger scope returns two live generations of one request and one of another, once each in any order. Request scope excludes the other request. Both exclude terminal and ungranted generations.
* Dispatches match current assignments and descriptors including non-ASCII text and NUL. Replaying a superseded receipt preserves scoped keys and dispatches.

Dispatch progress and promotion remain open.

# PostgreSQL promotion after synchronous flush
%%%
tag := "check-promotion"
%%%

`completion-failover` passed on three guests with PostgreSQL 17 and the freshly compiled Lean verifier.

1. Pause standby replay and stop its receiver. The controller’s evaluation journal seal waits in `SyncRep` without reply. Resuming reception permits acknowledgement before replay.
2. Hold back the successful `psql` reply to a completion resolve. A second client observes the terminal decision, the pending sibling generation and the unknown unrelated request. Kill the resolver before it receives the reply. Confirm that the standby has received the writer’s flushed WAL while replay remains paused.
3. Power off the primary. Require an unavailable endpoint and received WAL beyond the replay position. Resume replay and promote manually. A fresh process reads the same decisions before retrying. The matching retry returns `alreadyCommitted` and the changed outcome conflicts. The terminal and pending reads remain unchanged after retry and repeat reservation. Two clients then race to resolve a fresh key, with one commit and one conflict.
4. Fresh processes recover exact dispatches at both scopes, replay grant and terminal replies, replace a grant and commit a guarded resolution.
5. Compare sealed source, report, count and terminal bytes. Identical seal replays, changed outcome conflicts and append fails. An open attempt preserves binding and report and accepts a second report and seal.

The check covers one writer failure, an observed decision whose resolver lost the reply, and one tagged seal. The law assumes a protected prefix. The old writer stays off. Clients switch explicitly with trusted claimant identities. The {bpref "cooperative-completion-handoff"}[history proof] assumes writer selection, authentication, restart fencing and applied coverage. General {bpref "database-failover-refinement"}[provider correspondence] remains open.

## Change the active SQL route

The private {bpref "postgres-routed-launch-authority"}[routed launch] pair assumes an effective cooperative fence and a supplied execution identity.

* A second scope prevents {bpref "postgres-dedicated-gate"}[direct provisioning]. After the binding check, remove the unused fixture alias and dedicate the one active scope twice. In another database on the same cluster, reject an unlogged gate table. After restoring logging, retain a legacy close with a same-name index on the scope column. Even with its cutoff applied, direct recovery refuses that marker.
* After closure both manager provisioning and the older insert statement fail to add a scope. The restarted successor still refuses the extra scope after release. The separate route authority fixture starts the switch with an older open singleton and checks that close installs the index.
* After the base backup, reserve two sibling generations. Keep a pending answer for delayed consumption. Discard the first resolution result in the application and expose success through a separate read. After release, check success before retry, confirm the same proposal, reject a changed one and commit the still-pending sibling. The cached old client can consume its saved response but fails new reads, resolutions and reservations.
* Before promotion the pool rejects a fixed writer and foreign scope. A fixed detached reader cannot confirm the claim. Checks include serialized routing and large SQL input under conflicting libpq settings.
* Disconnecting the coordinator before close or after cutoff receipt with replay paused leaves routing pending. Targeted recovery showing the close without the cutoff transaction still blocks physical promotion.
* After replay, foreign operation, scope, writer, epoch or source timeline fails. Interrupt the coordinator after promotion before staging, then after staging before publication. Restart the promoted database each time and retry the retained cutoff without the old management path. Changed cutoff fails. The candidate stays closed until receipt release.
* After the base backup, grant the adjacent generation with the same operation, claimant and work. Discard the accepted reply. Submit the same proposal under another operation while a slot remains, observe its rejection and replace the first assignment before close.
* Grant a third generation after the backup, observe dispatch and discard its committed success reply before closing the writer. On the promoted writer check {bpref "routed-dispatch-retry"}[dispatch and resolution retry] through two handles. Dispatch is absent, the retry reports prior commitment and the grant replays. Both calls fail through the cached old route.
* The applied successor recovers trigger, realization binding, grant receipt and consumed claim. Success commits for the original generation while all four slots remain charged. Fresh work cannot enter and its quota refusal leaves no receipt. At full capacity, read the {bpref "postgres-replay-after-close"}[losing comparison] before retry. The same proposal replays rejection and a changed descriptor conflicts. The adjacent generation replays the unanswered receipt without replacing its winner. Only the winner appears for dispatch. Retiring and releasing that unused winner removes dispatch availability while the predecessor stays charged.
* Independent old-route SQL still reads pending. The cached gate rejects completion, claim, receipt, dispatch and hold reads as well as a grant retry. The old gate still refuses guarded transactions after old-writer restart.

The {bpref "completion-writer-restart"}[serial audit] compares the 13 basic completion calls and 12 deliveries with the transaction returns. It records starts before issuing SQL, brackets each operation with table reads and uses the return observation as its logical point. It checks the directory, system identifier, writer role and unchanged sibling rows. A separate negative control exchanges calls or reply times while preserving the replayed tables.

The cooperative fixture reads the whole table after close and after release before new work. The promotion receipt supplies the fence and applied positions. The harness retains the successor’s flushed position and rows after the last write, restarts that server and checks coverage and the full table again. This interpretation assumes sole control of the directories and sockets, continuous WAL lineage, no competing basic operations and an intact event record. It covers the admitted basic calls. The guarded refusals and pool operations have separate checks.

# Independent fencing after SQL endpoint loss
%%%
tag := "partition-fence-fixture"
%%%

The private harness uses pinned PostgreSQL, SQLite and Lean.

1. Grant assignment zero for the same key in two databases with distinct descriptors. Drop a write reply. After direct standby flush, a separate SQLite register protects the revealing read, both grant observations and the declared database inventory at one cut.
2. Move the old SQL socket with a live transaction. Acknowledgements close and routing waits for exclusion.
3. The supervisor commits a restart hold and stops the designated process. Fresh supervision denies restart. Cached commit fails.
4. Receipt of WAL alone fails promotion. After replay, reject a mismatched pinned timeline, an omitted sibling database, a changed candidate and a lowered cutoff. Check that the candidate remains on standby.
5. Exit the supervisor callback after saving the preparation. A confirmation probe leaves the standby and route pending. Pause the first claimant. Exit its replacement after committing the second generation. Resume the first process and check that its stale generation cannot send.
6. Take the {bpref "shared-writer-command-claim"}[third generation] and commit consumption. While the candidate is still on standby, reject takeover and repeated consumption. Send the command and exit after PostgreSQL promotes the candidate, before recording success. Promote an isolated sibling with the same parent timeline and protected rows. Reject its process identity and a changed replay position. A fresh Lean coordinator also refuses a crossed incarnation pin.
7. Recover {bpref "shared-writer-confirmation"}[writer confirmation] on the designated process. Check its role, direct fork, flush coverage and exact protected snapshot. Lose the publication reply. A separate Lean process recovers the receipt.
8. Check both databases against the retained snapshot before activation and after publication. On the promoted writer, hold the pool until two replacement sessions wait on its lock. One wins and one records a refusal. Reject a stale resolution and launch claims with a stale assignment, losing operation or changed descriptor. Check the exact launch identity and both outstanding charges. Fill the remaining slot and require a capacity refusal without a receipt.
9. Cancel the original assignment in the sibling database. The first remains pending. Restart PostgreSQL and use fresh Lean clients to check historical receipts, the launch identity, slot charges and the sibling decision.

The supervisor persists the exact switch, closed cutoff, snapshot, standby observation and target before promotion. It controls each socket and server directory, pins the cluster identifier, directory and process start time, and holds the old writer stopped. These bindings assume exclusive control. Recovery can replace any unconsumed claim. After consumption, recovery can only confirm a writer. A crash between consumption and sending can leave the route pending.

Both databases use fixed clients and one aggregate completion request under a supervised switch. The supervisor compares the retained database names, source identity, timeline, candidate and request before promotion. The separate Lean {bpref "shared-writer-activation"}[activation check] exercises independent routes. Omitting a route from both the plan and evidence leaves the callback untouched. A reordered complete plan invokes it once. The administrator keeps database membership fixed. The fixture checks that the application role cannot create a third database. In a separate gate test, the application cannot provision a new scope. The manager can add it after closing another scope on the same writer. The application then commits through the guarded API for the new scope while the first cutoff stays unchanged. {bpref "shared-writer-deployment-refinement"}[Freezing membership] needs separate coordination.

Independent witness availability and resource fencing remain {bpref "partition-promotion-provider-refinement"}[deployment obligations].

# Integrated Kubernetes failure checks
%%%
tag := "kubernetes-failure-checks"
%%%

{ref "check-loss-commands"}[Failure scenarios] and {ref "check-failure-evidence"}[acceptance evidence] distinguish committed state, routing and execution.

## Check the chart, builders and database separately

`nix build -L --no-link .#checks.x86_64-linux.helm-chart` lints and packages the {ref "kubernetes-helm-deployment"}[Hydra chart] without a cluster. Render backend with and without evaluator, primary with stopped replacement and two active frontends. Check that a complete `evaluatorRoute` overrides only its lane. Reject incomplete routes, empty release, duplicate builders and shared frontend hostname.

For managed coordinators, compare the default pair and three replicas spread across zones. Omitting `advertisePlainRoute` and setting it to false must render identical resources. Enabling it adds exactly one {bpref "managed-warm-automatic-advertisement"}[plain route observer] per Pod using the scheduler executable and the same read-only settings. Reject string and numeric flags. The offline check covers the Pod specification. The controlled host fixture below leaves the observer disabled.

Offline K3s installs local `hydra-backend`. Browser tests supply its Service addresses to `hydra-web`. Require `deployed` and Helm ownership of live resources in each release’s namespace.

* `kubernetes-managed-builders` installs only builder endpoints. A Pod probes both {bpref "kubernetes-managed-builder-endpoints"}[Services]. A native client presents preassigned grants to wrong then correct workers on separate guests with independent SQLite authorities. Wrong routes refuse. With pinned matching binaries and production wrapper, each worker staged signed derivations from a third guest, ran `nix build` once and produced output only locally. Charges survived Nix exit until gated descendants drained and exact join and slot release were recorded.
* `kubernetes-host-directory` passed at `55cd03e3` on two K3s guests. The static EndpointSlice stayed ready while the worker was stopped and the route probe failed. The replacement answered through the same Service. Host checks confirmed a new systemd `InvocationID` and the original execution directory. The PostgreSQL directory still showed the drained predecessor. It rejected a stale revision and the host IP, then retained the replacement at revision 3 across a database restart. Without a named SQLite grant, both `BIND` and `START` returned `UNAVAILABLE` before and after registration. The fixture exercises directory replacement with one fixed host worker.
* `kubernetes-postgres-component` observed two streaming replicas, one synchronous acknowledgement required, and matching Lease, writer Service and SQL primary on three KVM guests. After power loss another member recovered the receipt and committed a second. The former host replayed both as standby and refused a write with SQLSTATE `25006`. Partition exclusion needs separate evidence.

## Lose the writer while a descendant holds capacity

Each of the following three scenarios uses four guests.

* Perl form through Envoy Gateway, CloudNativePG and NodePort `externalTrafficPolicy` set to `Cluster`. With `Local` a node lacking a proxy can time out despite two ready replicas.
* Fixed worker per jobset, disjoint journal ranges. Replace the frontend and restart a worker daemon with a live build descendant. Verify listener closure while the independent execution unit, physical process and hold persist with one launch.
* Submit new forms once. Retry lost replays only for accepted tokens. Compare receipts, grants and registrations before and after replay.

`kubernetes-hydra` checks worker and web libpq settings. Login timeout 5 seconds, TCP keepalives after 3 seconds idle at 2-second intervals with count 3, user timeout 10 seconds. These settings guarantee neither a query deadline nor availability.

1. Verify the serving writer before power loss. One build settled during open evaluation. The other Nix process exited with a live descendant holding capacity.
2. Require a new transaction and both jobsets’ receipts, citations and grants on promotion. Check the occurrence before replay. After settlement, read the promoted pod directly for original run, trigger, released grant and `retired-claimed` launch with `whole-action-joined`.
3. Before the former writer rejoins, stop the settled worker. A fresh ingress trigger gives a second run and distinct request with identical selection and evidence. Match registration to the new SQLite evaluator operation and report while open and after successful seal.
4. Replay both tokens before and after read-only rejoin. Each token returns its original ID. The latest run stays pending without an `outputPath`. The worker remains stopped with one invocation. The standby retains both registrations and the original settlement.
5. Delete the shared output, retain the valid derivation and restart without substitution or remote builds. The new charge survives output creation until descendant join. Replay returns both IDs and latest success. Both databases show two settlements and released holds. This worker ran twice.

All five steps passed at `4eaaa5a6` on the four-guest fixture. The NixOS driver recorded 644.65 seconds through cleanup. Both requests reached the same output path through independently recorded occurrences.

At `450c8dca`, the extended run passed in 646.16 seconds through cleanup. With the worker still stopped, both checks bracketing the historical reads found the shared output absent and invalid in the worker store. The original run returned its successful result, worker and historical output path. The newer run was pending. It showed the selection and derivation with no reported worker or output path. Neither reply reported a publication. After restoring worker capacity, the fresh run rebuilt the same path under its own occurrence. The historical route accepted each exact issuance and refused crossed epochs after standby rejoin.

## Lose the evaluator or active builder
%%%
tag := "check-split-evaluators"
%%%

* `kubernetes-hydra-evaluator-loss` submits via `curl` from a surviving server through another without a local Envoy replica at selection. Crash the evaluator with one closed and one open journal. After reboot, compare every report and binding on retained disk and replace gateways. Require a reachable evaluator. The completed journal stays closed and the interrupted journal stays open. Submit fresh work on the recovered evaluator, verify its own report and a cold remote rebuild, then compare both earlier journals byte for byte. The fixture verifies the rebuilt local worker output and exact released grant. It passed at `e25e3cd1`.
* `kubernetes-hydra-builder-loss` assigns one jobset to each evaluator on `kube2` and `kube4` through separate Helm namespaces. With both builders holding slots on `kube1` and `kube3`, require both producers running, distinct operations and exactly one matching attempt per local SQLite journal. Compare each PostgreSQL registration with its evaluator’s report before and after frontend replacement.
* Finish one jobset. Sync disk and power off the other builder after output verification but before descendant join. The builder hosts a standby, so readiness may lapse. The first agreement of current and target primary, Lease and sole ready endpoint must identify the original primary pod and node.
* During worker loss the other jobset’s success must reappear by the test deadline. A fresh gateway may initially return pending during report checks. The affected evaluation seals while its run stays pending without a reported path. This status check reads the latest run, even when replay recovers an older ID.
* Verify the new boot ID. Restore PostgreSQL settings and restart on retained disk. Replace the frontend and replay. Worker `OBSERVE` returns `ACTIVE` for the dispatch without result. Receipt, citation, claim, slot and single launch survive without join. Execution remains uncertain. Process survival, resumption, reclamation and disk loss are outside coverage.
* Submit a fresh trigger for the same jobset through the original browser route. Check the new registration against the evaluator’s report before and after the journal seals. The new request waits without a grant or output path while the original claim holds the only slot. Replay each token and check that the browser names its original run, the new run stays latest and the ledger still records one launch.

## Lose the original signed input cache

`kubernetes-hydra-source-loss` passed at `36859f4d0` on four K3s guests in 433.64 seconds (435.77 through cleanup). The driver copied the signed cache from `kube4` to `kube2` without its signing key. It checked both mirrored derivation closures against the originals and verified that each worker lacked its derivation, text input and output. Only the original HTTP cache stopped. The evaluator container and PostgreSQL writer stayed in place.

Measured from the stop command, copies from the offline origin and the mirror missing one text input failed in isolated stores. Restoring the missing cache entry took the elapsed time to 0.705 seconds. The driver explicitly staged both cold workers from the mirror before submission. The closures and web routes were ready at 19.520 seconds. This checks a configured mirror. Automatic source selection remains open.

The first browser submission settled at 27.898 seconds and the second at 36.289 seconds. Each replayed its receipt while charged and released its hold after whole-action join. At 39.497 seconds both final replays and output checks had passed, with distinct evaluator operations and one build per worker.

## Retry through concurrent gateways
%%%
tag := "check-concurrent-gateways"
%%%

Both tests start four guests sequentially, checking readiness and required images before starting the next guest. Frontends serve concurrently. Allow separate 150-second waits for two pod names and Running, then 120 seconds per rollout. Route and post-cut deadlines remain unchanged.

At `38786519` the `kubernetes-concurrent-gateways` rollout timed out before submission. Replacement reached Running around 118 seconds. Both pods showed one of two containers ready, cause unknown. Simulation with Running at 118 seconds and readiness at 128 and 130 passed only the revised sequence. Stalling startup or either rollout still failed.

Opt-in `kubernetes-concurrent-gateways` uses one jobset, one PostgreSQL writer and frontends on distinct nodes.

1. Verify ready endpoints and requests through one Envoy route in both proxy logs.
2. Leave reply unread. Confirm trigger in SQL and identify redirecting pod from logs. Scale its deployment to zero during descendant execution. Survivor replay returns the run ID through unchanged route and writer.
3. After seal a fresh trigger creates a distinct registration despite the occupied sole slot. Replay of the first token preserves the latest run and the original receipt, grant, execution, slot and single invocation. Coverage ends before second build and excludes writer and host loss.

## Lose both the replying frontend and the writer

`kubernetes-concurrent-gateways-writer-loss` requires renewing kubelet Leases and Ready frontend nodes before rollout. Same-disk restart assumes archived images remain available. A previous single-controller configuration on `kube2` returned HTTP 503 after warm frontend removal despite surviving proxies and ready replacement endpoints. The combined writer, frontend and managed-worker daemon failure sequence passed in the four-guest K3s VM at `e25e3cd1`.

* *Promotion.* Elect the controller on the writer host and add a peer on `kube4`. Remove answering frontend. Require fresh controller Lease renewal before writer power loss. Keep the original reply unread through promotion. Before replay read committed rows directly from the new primary and verify the original hold and single invocation.
* *Leadership.* Original peer takes over the same Lease UID with increased transition count. Require later renewal after cold replay and again after final settlement and replay. Only these two nodes host controllers. Automatic replacement and proxy endpoint propagation mechanisms remain unchecked.
* *Ingress.* Warm survivor recovers original ID and accepts a second trigger. Mark its state and stop it until neither route has a ready frontend. Same-node replacement needs new UID, IP distinct from both predecessors, new container IDs and no markers. Unchanged routes recover both receipts after interruption. Original writer and answering frontend stay down.
* *Independent capacity.* With the first slot held and second evaluation open, kill the first managed worker daemon. The original claim and descendant remain charged. The successor stays pending or running in the browser without an output path. Serve the other jobset while the first worker’s listener stays down. Dedicated workers, separate databases in one cluster and journal ranges 1–1000 and 1001–2000 isolate work. Require absent initial output, correct bytes, one launch and settlement before seal. Replay after seal preserves the original hold and descendant. Restart the original worker on its retained disk.
* *Historical success.* Verify first output after Nix exit. Delete it unrooted during descendant hold and confirm absence with valid derivation. Join still records success. Same worker rebuilds under a distinct occurrence. Bytes exist during hold while browser shows no path.
* *Identity.* After joins require both settlements on promoted writer and second build successful in browser during open evaluation. Check both citations against journal before and after second seal. Replays preserve respective IDs, latest success and exactly two invocations.

The four-guest `kubernetes-concurrent-gateways-cold-replay` variant passed at `0b8d2744`. After promotion, replace the surviving frontend before the first retry. While neither route has a ready frontend, compare the six PostgreSQL tables with their original rows and verify the same builder descendant. Require a new Pod and containers on the same host, with both local state markers absent. Retry the original token through the unchanged ingress. The new gateway must return the original run ID and retain the claimed execution. Continue through a second frontend replacement and the worker recovery checks above. This exercises direct PostgreSQL reservations. The {ref "warm-jobset-checks"}[warm worker test] uses a separate SQLite queue.

## What does each observation establish?
%%%
tag := "check-failure-evidence"
%%%

Readiness permits a probe. Correlate independent reads and ingress responses by trigger, report and grant.

:::table +header
* * Failure
  * Separate evidence
  * Integrated requirement
* * Listener loss
  * `kubernetes-ingress-recovery` replays one native receipt after pod deletion with sole control plane and database live.
  * Power off a control-plane guest. Verify surviving API writes and ingress recovery.
* * Lost reply
  * Native PostgreSQL gateways recover across a dropped postcommit HTTP reply.
  * Verify commit before removal. Replay via same ingress. Match invocation and binding. Changed submission preserves binding.
* * Open evaluation
  * `evaluator-registration` and `sharded-jobset-gateway` start builds during gated production.
  * Match attempt and ordinal to separate worker start on cited derivation while gated and unsealed.
* * Primary loss
  * `completion-failover` promotes manually. Routed worker tests cooperative close and stale route rejection.
  * Protect history before power loss. Recover through writer Service under different primary. Verify rejoined writer refuses writes.
* * Settlement
  * Routed worker preserves consumed launch and settles after join.
  * Match request, generation, assignment and occurrence. Check hold, bytes and settlement separately. Replay duplicates neither launch nor hold.
* * Origin loss
  * {bpref "nix-verified-derivation-replica"}[Replica] rejects corrupt closures. Packaged managed worker uses prepared local inputs.
  * Stage replica with retained pre-loss witness. Preserve report citation and check receiving closure before launch. Producer recovery requires separate evidence.
:::

A focused K3s run preloaded pinned Iets and Hydra’s native evaluator with stock host Nix. A protobuf client read both selected reports and exact attributed binding before release. Late report and completed seal followed. Finite checks leave {bpref "partition-promotion-provider-refinement"}[partition fencing] and {bpref "replicated-web-jobset-publication"}[replicated publication correspondence] to the deployment.

# Scaling and reusing realization workers
%%%
tag := "warm-worker-checks"
%%%

`WarmPool.lean` uses real {bpref "warm-worker-launch-gate"}[SQLite gates], protected history, controlled time, simulated replicas and in-process gRPC.

* Granting and releasing between idle reads invalidates the idle interval. A lone superseded grant sustains demand. Reactivation at one after a lost zero reply invalidates the delayed write.
* Replace scaler on idle open gate with unchanged count. Old close fails. The replacement closes the gate and loses the replica reply. A third enrollment with a queued grant blocks the previous scaler’s reads and reopen attempts. The closed gate blocks launch. Fresh activation fences the late write and preserves the charged assignment.
* The other claimant retains its prior scaler. Enrolling a new claimant with an existing charge fails without displacing the active scaler.
* Delay serialized claim across closure and restart. Same-count replacement requires conditional write and fresh observation. Old instance cannot consume. Lose successful reply before decoding. After further replacement, prior instance gets refusal and current sees existing claim. Superseded charge survives successor settlement.
* Reject bare, local and managed bypasses, missing or malformed gates and legacy `enabled` startup.

## Exercise independent scaler lanes with a simulated provider

`WarmPool.py` uses SQLite and simulated `kubectl` without Pods. Replacement UID, mismatched pins, changed claimant, missing revision or stale rollout keep an initially closed gate closed. Fresh readiness permits activation.

* After A’s conditional write and Ready observation, withhold the SQLite gate update. The scaler exits unsuccessfully with A still charged and the gate closed. Redirecting the command to a copy of that ledger admits the observed Pod UID. On the original ledger a new scaler advances the enrollment and admits a different UID. Replaying the withheld command changes zero rows. Check the unchanged SQLite `PRAGMA data_version`, enrollment, gate, grant and charge, with zero launches.
* On an isolated copy after the lost contraction reply and scaler shutdown, leave A charged and configure B without baseline or pressure demand. Run the packaged scaler with `--once` for B alone. B stays cold. Grant B the last CPU unit and check that another grant is refused. Each restart advances only B’s enrollment. Incomplete drain, deletion and a stale Pod leave B’s gate closed. A matching Ready observation admits the new UID and the next pass reports `running`.
* Send serialized claims to the named authority’s gRPC handler in process on that same copy. Before admission both UIDs are refused. After admission the delayed old request still fails, the admitted UID acquires once and a retry reports the existing claim. Check both holds and the single launch permission. This exercises neither network delivery nor worker execution.
* {bpref "warm-pool-lanes"}[Polling]. Reject zero or JSON null `parallelism` before enrollment. Even at 99, `--once` visits B then C serially. With continuous B, C, A and limit two, block B’s first Deployment read. C stays silent. Charged A activates from zero and reports `running` twice, excluding a pass barrier.
* `--inspect` during blockage. Reject unenrolled claimant before provider reads. Distinguish Ready standbys from A’s matching admission. Later reject C’s mismatched Deployment UID, retain ledger fields, flag A’s replacement mismatch and exit unsuccessfully. Distinguish missing from qualifying B pressure. Check calls and SQLite `PRAGMA data_version` for writes.
* Resume B. Require B then C `waiting` and same order `scaledDown`, no within-lane overlap, original scaler epoch, A’s admitted instance, original grant and charge and zero launches.

## Watch the worker wake and bind to a Pod

The separate {ref "warm-worker-deployment"}[K3s scenario] requires KVM and 8 GiB of guest memory across three guests. Run it from the checkout on x86-64 Linux.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-pool.x86_64-linux
```

Install `hydra-workers` with fixture {ref "kubernetes-helm-deployment"}[values], baseline A and zero-replica B. Scheduler, scaler and direct authorities share named SQLite. Two independent daemons start with matching derivations and no outputs. Seed intents preferring A. Disable substitution and trust synchronous foreground success.

The K3s scenarios verify ConfigMaps and `HYDRA_WORKER_INSTANCE` from `metadata.uid`. The fixture checks that the launch gate names the Ready Pod UID for the exact claimant and scope. Cold requires zero replicas, no selected Pod and explicit SQL null in an existing gate.

1. Requesting one replica for the baseline changes its scale revision. Preserve template, UID and container. Occupy A. Wake B on grant, reuse Pod and container for two outputs and contract. Measure from just before second release to cold with 20-second grace.
2. At each wake match Deployment, template and Pod activation label to generation at zero. Contraction retains Deployment and template label. After two B settlements and contraction, {ref "warm-worker-inspection"}[inspection] finds A charged and matched, B cold. Compare enrollment, bindings, Deployment UIDs, generations, revisions and desired counts before and after.
3. Fourth grant reactivates B under original scaler and enrollment with new label, Pod UID and container ID. Stop scaler. From controller `grpcurl` with checkout schemas binds via Service. Require `PENDING`, exact hold and authority `CURRENT_YES` and `UNRECORDED`.

## Replace a Pod with and without an active build

* *Before claim.* Delete B’s Pod. The replacement must be the sole ready endpoint while the gate names its predecessor. Inspection shows a charge and mismatched UIDs. Require `UNKNOWN`, then bind. `START` must return application `UNAVAILABLE` over a successful RPC and leave the handle pending. Neither a disconnect nor gRPC status `UNAVAILABLE` qualifies. The reply alone leaves the cause unknown.
* *Readmission.* Restart the scaler. Once the gate admits the replacement, a fresh `CLAIM_AT` with the deleted UID must fail. Preserve the assignment and charge without launch until scheduler dispatch. Require `ACTIVE` while the builder waits. Release and verify settlement.
* *Reuse.* The fifth grant reuses the replacement while A remains occupied. Complete A independently. Verify each completed output in the intended store and its absence in the other.
* *After claim.* Stop the scaler and delete B’s Pod during the fifth build. Wait for a Ready successor under the stale gate. A new scaler must preserve the second activation label but change the scale revision and gate UID. The replacement worker refuses direct binding recovery. Beyond grace, require the same unresolved claim and charge without duplicate launch.

The trusted driver presents the old UID. A UID neither authenticates workers nor distinguishes container restarts. Container identity is checked separately. Preinstalled derivations exclude cache failure. No delayed physical deletion is injected. Earlier daemon work may survive rebinding.

## Build from an open PostgreSQL evaluation
%%%
tag := "check-postgres-cold-jobset"
%%%

Run the one-guest K3s check on x86-64 Linux. It passed at `97c94a75d` with PostgreSQL 17.12, packaged Iets and HiGHS, and stock Nix in a privileged Pod with its own store.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-postgres-jobset.x86_64-linux
```

1. Submit a trigger at the gateway. Retain an {bpref "open-report-citation"}[Iets report] under the original invocation while the evaluator journal is open and charged.
2. With the {bpref "unary-placement-client"}[planner] unreachable, require an unchanged admission cursor, no grant and zero worker replicas. Start HiGHS and require one {bpref "managed-warm-registration-admission"}[cold grant]. Stop HiGHS before visiting the held grant.
3. Require no directory entry while cold. Admit the Pod, then {bpref "managed-warm-automatic-advertisement"}[advertise its Service route] without passing a UID. Compare the published instance with the admitted Pod and require an unchanged second observation. Run the stock Nix build and compare the {bpref "named-native-evidenced-result"}[receipt] with the verified artifact path, NAR hash and size. The evaluator journal remains open and charged after {bpref "worker-control-verified-settlement"}[worker settlement].
4. Wait for zero replicas. Restart the gateway at the original address, replay the trigger and read the {bpref "postgres-scheduled-history-observation"}[historical build result]. Require identical retained receipt bytes, preserve the original run and reject changed trigger input. Unblock Iets and reconcile its terminal result before releasing evaluator capacity.

The guest uses prepositioned build inputs, one-shot route observations and one database writer. The prior passing revision used an operator refresh. The integrated observer run remains pending. Replay establishes the historical result. Remote input staging, retained publication and failover need separate evidence.

The opt-in Linux workflow runs the grouped and private-cache cases individually. On the design branch, start the pushed tip’s subject with `[run-warm-grouped]` or `[run-warm-private-cache]` followed by a space. The job checks KVM access and requires the selected guest subtest and full script to finish in the same run. [Workflow definition](https://github.com/ConnorBaker/hydra/blob/a13d181221ac90e15774e82ad3bddb48a5089857/.github/workflows/managed-warm-linux.yml)

### Choose between two live worker roles
%%%
tag := "check-postgres-grouped-jobset"
%%%

The one-guest Linux run is pending. It uses one PostgreSQL writer for the Iets journal, trigger registry and both queue histories. The first worker runs in a Pod with a private store. The second runs under systemd on the guest.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-postgres-jobset-grouped.x86_64-linux
```

1. Enroll both placements for one open {bpref "open-report-citation"}[report]. Check that two reachable listeners with closed gates yield no grant. Start one {bpref "managed-group-route-observers"}[grouped observer], admit the second actor and wait for its first directory revision. Start a peer on the same configuration. Require one HiGHS selection, one charge and a real stock Nix build under that actor. Refuse idle closure during the build.
2. Pause scheduling and set the Pod gate to a different UID. Require both observers to log a failed instance check and leave the Pod unpublished. Close that gate, stop the first observer and check the same charged launch and build FIFO.
3. Check the joined occurrence, {bpref "named-native-evidenced-result"}[NAR receipt] and charge release. Issue a local order and preserve its retention root. Replace the supervisor on the same execution directory and admit the new instance. Require the surviving observer to publish revision two without restarting. Delete only the exported order. Reject the replacement identity and reissue identical bytes using the retired identity. Restart the gateway and replay the saved trigger while the evaluator remains charged.
4. Seal the evaluation and release its grant. Close the second gate while its listener stays up. Admit the Pod, wait for the same observer to publish its first revision and require a fresh report, distinct derivation and second receipt. Check that each output exists only in its intended store and that the original trigger still replays.

The observers run the packaged scheduler under systemd on one guest with loopback access to the host worker. Helm placement and node failure require separate tests. The test operator serializes gate changes and checks the Pod UID and supervisor invocation. Build inputs are prepositioned. Supervisor replacement preserves the original store and journal. Disk loss, remote delivery, automatic scaling and provider fencing require separate evidence.

### Replace an elected scaler while a stock Pod is building
%%%
tag := "check-postgres-cold-jobset-election"
%%%

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-postgres-jobset-election.x86_64-linux
```

This two-guest variant keeps the PostgreSQL writer, gateway and stock worker live. While the worker waits on its FIFO, a test client parks the active Helm scaler’s next PostgreSQL progress update before submission. Check the captured epoch and progress counter, then delete that scaler Pod. The original standby must take the next epoch and advance the progress counter again while the replacement is pending. Replay the exact command through the surviving Pod with the same service profile. Require PostgreSQL to reject the old epoch. The same worker instance, container, Bash process, grant and launch must survive. A synthetic scale-to-zero request uses server-side dry runs to check the old Deployment version before and after takeover. A live hold prevents the scaler itself from requesting zero.

The driver checks the first receipt against the Pod’s NAR metadata, waits for contraction, then submits a new trigger selecting a distinct derivation. It requires a second cold grant and a fresh Pod through the retained Service, verifies the second receipt and replays both runs without another scaler election. The run against this branch remains pending.

The earlier variant passed at `41b3f3ae4`. The surviving scaler acquired epoch 2 while the replacement Pod was pending. The worker Pod and its original build process stayed live. Kubernetes rejected a server-side dry run with the old Deployment resource version. The guest verified both build receipts, replayed both triggers and returned the fleet to zero. Cleanup finished in 259.86 seconds. The local result is `/nix/store/wfi3n64zwfs4bx72m9z63j6b7ihcl80g-vm-test-run-hydra-kubernetes-warm-postgres-jobset-election`. Database failure and lost build process recovery are separate checks.

The companion K3s fixture at `c9e4cddba` replayed the parked PostgreSQL request through the original surviving scaler after it took epoch 2. The server refused the stale write. Both build receipts and a fresh cold run passed. Cleanup finished in 260.66 seconds. The Kubernetes check remained a server-side dry run. [Companion election result](https://github.com/ConnorBaker/hydra/blob/66fff5abd2ed1e6e300770f355e2bcc2ddb9e931/docs/manual/HydraDocs/Verification/Completion.lean#L290-L292)

### Promote the managed writer during a stock Pod build
%%%
tag := "check-postgres-cold-jobset-promotion"
%%%

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-postgres-jobset-promotion.x86_64-linux
```

At `41b3f3ae4`, the three-guest run stopped at the initial connection profile check before issuing a build. The check expected only the primary’s IPv4 address. Its assertion omitted the returned row. A local PostgreSQL check reproduced the mismatch with IPv6 and verified that the corrected check accepts either declared address of the expected primary while matching the exact role and read-only mode. The corrected run on this branch is pending.

A separate two-guest fixture passed at `53814227c`. After fencing the old writer, the same Pod and libpq profile reached the promoted writer and the exact occurrence settled once. Fresh work completed through the same ingress after a gateway restart. [Writer promotion evidence](https://github.com/ConnorBaker/hydra/blob/c877bf76afa41b94d30fb43bb9991a6b49da5fb0/docs/manual/HydraDocs/Verification/Completion.lean#L297-L299)

The corrected three-guest companion test passed at `2f3ef1e3c`. The operator fenced the old writer and then promoted the synchronous standby. Both client profiles verified the new address, role and read-only mode. The original gateway, Pod and build process stayed live. The original occurrence settled once and a fresh cold build completed through the same ingress. Cleanup finished in 337.48 seconds. [Companion writer promotion result](https://github.com/ConnorBaker/hydra/blob/66fff5abd2ed1e6e300770f355e2bcc2ddb9e931/docs/manual/HydraDocs/Verification/Completion.lean#L303-L310)

Keep the {ref "check-postgres-cold-jobset"}[cold jobset] gateway, evaluator, scaler and stock worker on the K3s guest. Put only the managed database on a dedicated PostgreSQL writer with a synchronous standby. Route the gateway reader to the primary while keeping its transactions read-only.

1. Pause the sandbox on its FIFO after the admitted Pod claims the grant. Wait for replay through the writer’s flush position. Compare the registration, grant, charge, launch, actor, directory, fleet and cursors on both nodes.
2. Stop the writer and require its supervisor to refuse restart. Check both client profiles fail while the standby remains in recovery. Require the scaler to observe a failure. Promote the standby and verify both profiles at its address, including the reader’s role and transaction mode.
3. Replay the trigger through the same gateway. Require the original service processes, Pod UID, container, sandbox process, FIFO and decision record before allowing the build to finish. Verify the original NAR receipt, joined settlement, return to zero and result replay.
4. Trigger a distinct prepositioned derivation through that gateway. Require a fresh invocation, grant and worker UID. Check both retained results and two joined occurrences with no outstanding charges on the promoted writer.

The driver controls the promotion at a known replay point. An interrupted grant mutation, network partition, worker loss, a second writer failure and automatic promotion remain separate tests.

## Compare enrollment and launch permission

Run the {ref "warm-worker-refresh"}[directory] variant on the three-guest warm-pool topology. PostgreSQL runs on the K3s server and accepts local socket connections. The grant ledger stays in SQLite.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-directory.x86_64-linux
```

1. Keep A busy. Require the queue to defer the next request until B’s Service is enrolled. Enroll B at zero replicas. Check that refresh returns `unavailable` and the next grant wakes B.
2. Stop the scaler. Start the NixOS observer timer on the ledger host. Check B’s Pod UID, replace the Pod and wait for the observer to record the new UID. Require `START` through the same Service to return application `UNAVAILABLE` while the launch gate still names the old Pod.
3. Stop the observer, drain B and restart the observer. Check that it reports `disabled` and {bpref "executor-drain-readback"}[preserves the drain]. Restart the scaler and require the replacement to launch the already granted build.
4. Stop the scaler before releasing B to prevent scale-down. Keep A busy. B now has free capacity, but the next request must stay pending until the same Pod and Service are registered again. Require that request to run once on B.
5. Drain B while its second launch holds capacity. Restart the scaler and verify the same Pod stays up while charged. Settle the launch and require one contraction, with no remaining Pod, endpoint or charge for B.
6. Submit another request while B is cold and drained. Require zero grants for that request even after a stale registration retry. Register from the current directory revision, then require a fresh Pod and the request’s first grant.
7. Delete B after claim and wait for the observer to refresh the route. The scaler admits the replacement UID. The replacement refuses the old binding. Fresh work completes on A while B’s original grant, launch and charge stay unchanged.

The full sequence passed at `a9c316ce`. Helm installs the workers. The test serializes admission and operator edits and assumes correct Service routing. In-flight admission during drain and automatic cross-host recovery remain open.

The `kubernetes-warm-directory-stale-downscale` variant passed at `683e7da13`. The script finished in 277.04 seconds and cleanup ended at 277.68 seconds. It produced `/nix/store/23ldgz7r8fld2gvvd6c4mpjksc4r0qsy-vm-test-run-hydra-kubernetes-warm-directory-stale-downscale`.

After the scaler closed B’s gate, the driver captured its patch requesting zero replicas and stopped the scaler before delivery. Even after a fresh grant, Kubernetes accepted the patch in a server-side dry run. The replacement scaler advanced the Deployment’s scale revision and `resourceVersion` and readmitted the same Pod. Once B claimed the build, Kubernetes rejected the exact captured patch with `Conflict`. The same Pod UID, container, claim and charge persisted beyond the idle grace period. B contracted once after settlement and later woke for fresh work. This checks a delayed request that reached Kubernetes after readmission. A deletion Kubernetes has already accepted requires a separate check.

At `11dd6295d`, `kubernetes-warm-directory-terminating-pod` passed after Kubernetes accepted deletion of B’s Pod during a claimed build. A preStop delay kept the old container running while its successor became the Service’s sole Ready endpoint. Two scaler passes separated by the idle grace period left the old UID admitted. The old worker reported `ACTIVE` and the successor returned `UNAVAILABLE` for both `BIND` and `START` on that assignment. During the overlap the driver matched the host boot, Nix daemon invocation, builder PID and start time, output and FIFO. After the old Pod disappeared the gate admitted the successor. A completed fresh work and the driver verified its output while B’s original claim and charge remained unchanged. The test leaves the old builder’s fate after Pod removal unknown. The script took 376.57 seconds and cleanup finished at 378.32 seconds. The result was `/nix/store/bx110l6si54kpxr86xqzmqpj07lfkvv1-vm-test-run-hydra-kubernetes-warm-directory-terminating-pod`.

## Withdraw a worker after draining its active build
%%%
tag := "check-helm-worker-withdrawal"
%%%

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-directory-withdrawal.x86_64-linux
```

The three-guest test passed at `a8ba10310` on x86-64 Linux. The PostgreSQL {bpref "executor-directory"}[directory] controlled eligibility. The SQLite ledger held the grants and launch permissions. Both timings below start just before the driver requested the drain.

1. With A occupied, the driver used revision 8 to drain B. Two scaler passes separated by the 20-second idle grace period preserved the drain at revision 9. The driver matched the charged claim, admitted Pod UID, container and host Nix builder across both passes. B reported `ACTIVE` through its Service at both checks.
2. The driver released the builder’s FIFO, verified B’s output and checked that the observed PID and start time no longer identified a running builder on the same boot and Nix daemon invocation. The original launch was `retired-claimed` and its slot was free. The driver then withdrew B’s still reachable route. At 22.47 seconds the directory showed revision 10 and no entry.
3. Registration retries from revisions 8 and 9 failed. Explicit Kubernetes refresh returned `disabled` while B’s Pod remained Ready. The next request received no grant. A replacement scaler contracted B to zero replicas with a closed launch gate, no Pod and no serving endpoint.
4. After A’s first build settled, A ran the deferred build once. By 78.43 seconds the driver had verified the fresh output on A and its absence on B. All five grants had released their slots. B remained withdrawn.

The direct worker used `trustDirectSuccess`. The driver ordered withdrawal after settlement. The directory command itself neither establishes quiescence nor releases capacity. This run leaves automatic removal of unreachable workers and managed process-tree recovery open.

The script took 269.33 seconds and cleanup finished at 270.01 seconds. The result was `/nix/store/q473j579ghaaasyfww3k2j2sfp3mwsqq-vm-test-run-hydra-kubernetes-warm-directory-withdrawal`.

## Replay completion with the standalone warm executor
%%%
tag := "check-standalone-warm-executor"
%%%

```
nix build -L --no-link .#checks.x86_64-linux.managed-warm-worker-stock
```

The {bpref "managed-warm-worker-service"}[managed worker] used `hydra-realization-worker` for detached execution at `1265ae34`. At `076c505bf`, the check passed in one x86-64 NixOS guest with PostgreSQL 17.12 and stock Nix 2.35.6. The worker package supplied `/nix/store/f2r4w5pgxkk4kw61w65xkqxiy4iqzimw-hydra-managed-warm-executor`. Its wrapper ran the dedicated native executor under systemd.

The driver observed the original charge during the build and again after the local join, before Complete. After release the ledger retained the same join evidence. The driver checked the receipt against Nix’s NAR metadata and checked the output bytes. A new supervisor on the same host retried Complete without Bind or Start. It received `alreadyCommitted` and a conflict for a changed output name. The receipt bytes and both transient units’ journal cursor lists stayed unchanged.

The script took 15.76 seconds. Cleanup finished at 15.95 seconds. The result was `/nix/store/pd98f3pcaasfmhhngkrvvydis6z7m7cl-vm-test-run-hydra-managed-warm-worker-stock`.

At `b73d6386`, the {bpref "managed-warm-writer-handoff-check"}[managed warm handoff] passed on three x86-64 NixOS guests with PostgreSQL 17.12 and stock Nix. The client decoded and discarded the first successful Start reply. The driver crashed the writer after the paused standby received the claim’s WAL. The fixture’s guard refused promotion until replay applied the exact consumption for the held grant. The original supervisor, executor and build stayed live. The promoted writer returned `alreadyClaimed` and refused premature admission of another actor. Retrying Start returned `existing`. The driver matched the original local join to the retained quiescence evidence, verified the output bytes and the receipt’s NAR metadata, and observed release of the hold. A cold supervisor on the same host got `unavailable` on Start and replayed the exact completion receipt. Both managed units’ journal cursors stayed unchanged on that visit. The script took 34.51 seconds and cleanup finished at 34.82 seconds. The result was `/nix/store/a66wyg8zqa59xbsaid0050qzb027cc42-vm-test-run-hydra-managed-warm-worker-promotion`.

## Build and replay with the scoped local executor
%%%
tag := "check-scoped-warm-executor"
%%%

```
nix build -L --no-link .#checks.x86_64-linux.managed-warm-worker-local-stock
```

At `7b3ae237f`, one x86-64 NixOS guest used PostgreSQL 17.12 and Nix 2.35.6 with the Nix daemon stopped. The driver observed the scoped executor, its subreaper, the packaged build helper and the local Nix process. The sandboxed builder ran under an unprivileged `nixbld` user in a separate mount namespace.

A closed gate refused Start. After opening it, repeated Start returned the existing occurrence while the original charge remained held. The manager joined the build. The driver verified the output bytes and NAR metadata and checked the committed receipt. A new supervisor replayed it without binding or launching again. Changed evidence conflicted.

The script took 31.58 seconds and cleanup finished at 31.77 seconds. The result was `/nix/store/fyiz4ys24x0ali7ji52353a04rzqxlhw-vm-test-run-hydra-managed-warm-worker-local-stock`. Manager interruption, container execution and host loss require separate runs.

## Route a managed host worker through a Helm Service
%%%
tag := "check-helm-managed-host"
%%%

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-managed-warm-host.x86_64-linux
```

At `5b17fd65` the two-guest test finished its script in 76.61 seconds. It produced `/nix/store/y0h6avdnrx52wgdrj2i55b1v2cg14al6-vm-test-run-hydra-kubernetes-managed-warm-host`.

1. Helm installs a selectorless Service and one EndpointSlice for a NixOS systemd listener. The second guest probes the configured claimant through the ClusterIP and checks refusal for a different claimant. The driver matches the listener PID and invocation identity to the configured host unit.
2. A named PostgreSQL grant already exists. Registration makes the route eligible. The closed launch gate refuses Start and leaves launch unrecorded. The fixture opens the gate, starts stock Nix and observes the charged execution and build units. A retry returns the existing start.
3. The driver releases the build and observes the matching local join while the charge is still held. Completion commits the exact output and NAR receipt. Settlement clears the hold. The driver checks the output bytes and drains the directory entry.
4. A stale registration is refused before a new invocation of the host supervisor registers at the same Service address. The replacement returns the original completion without another Start. The retained receipt bytes and both units’ journal cursor lists remain unchanged. The final listener stop makes its route probe fail even with the EndpointSlice still present.

The same host and PostgreSQL writer serve both invocations. The fixture provisions the directory, grant and gate separately and calls the worker directly. It covers same-host supervisor replacement. Scheduler selection, replicated authority and cross-host execution recovery require separate checks.

At `c8e5cc022`, the four-guest `kubernetes-managed-warm-host-writer-loss` test passed. The client discarded the successful Start reply. With the stock Nix build blocked and its charge held, the driver powered off `kube2`, host of the CloudNativePG writer. By 104.82 seconds after power loss the driver had matched the grant, consumed launch, worker identity and directory entry on the promoted `hydra-db-2`. The worker on `kube1` reached that writer through the original database Service.

The Helm worker Service and EndpointSlice kept their identities. Retrying Start returned `existing` with the original supervisor, executor and build still live. After the build resumed, the client confirmed settlement, output bytes and NAR metadata before draining the supervisor. Its replacement on the same host refused Start and replayed the exact completion without new activity in either execution unit’s journal. This direct worker check leaves gateway failover, scheduler recovery and worker host loss open. The script took 528.84 seconds and cleanup finished at 530.52 seconds. The result was `/nix/store/86f6p6s2px6vy6cf5c4mfgwdv77ksqi6-vm-test-run-hydra-kubernetes-managed-warm-host-writer-loss`.

At `79a01ddea`, the two-guest `kubernetes-managed-warm-scheduled` test passed. The driver saved one trigger ID before submission to the Helm gateway. It checked replay, rejected a conflicting force choice and confirmed that an unknown token admitted no work. A separate reconciler transferred the first live report for that trigger. The scheduler sent the selected `ci.job` output to claimant 19 through the worker Service. The gateway showed the stock Nix result while the evaluator still waited at the seal. A replacement gateway Pod returned the same result for the original run before the driver released the evaluator. Direct success retained its charge until the reconciler explicitly trusted that producer. Replay preserved the receipt, one grant per ledger and one managed launch. The evaluator and worker shared a host and Nix store. One PostgreSQL writer served all three databases. The script took 104.72 seconds and cleanup finished at 105.38 seconds. The result was `/nix/store/3fafszdpphb839grrf5p7j68k4hd3pc1-vm-test-run-hydra-kubernetes-managed-warm-scheduled`.

At `a127dc571`, `kubernetes-managed-warm-publication` passed with the direct evaluator and builder sharing one store and the receiver on the other guest, including a sender lock check using pinned Coreutils that hid only the publication until unlock (119.33 seconds for the script, 120.06 including cleanup, `/nix/store/zg5kqyisx74gn55c6zsb24mbci68aw5q-vm-test-run-hydra-kubernetes-managed-warm-publication`).

At `fde1dca76`, the two-guest `kubernetes-managed-warm-archive` test passed. The first publication gateway mounted the sender’s records read-only on `kube1`. After delivery and garbage collection on both stores, the driver stopped the delivery channels. Helm moved the gateway to `kube2` behind the same Service, without the sender volume. The replacement read the original issuance and acknowledgement through a separately authenticated {bpref "named-publication-archive"}[archive RPC] on `kube1` and checked retention with the local receiver on `kube2`.

A busy sender lock and a stopped archive each hid publication without a receiver call. With only the receiver stopped, the proxy recorded new archive response bytes and a receiver connection attempt. The build stayed successful throughout. Each recovery restored publication for the same receiving reference and closure. Replay preserved the original receipt and the single managed launch. One PostgreSQL writer served all three databases. The script took 146.40 seconds and cleanup finished at 147.00 seconds. The result was `/nix/store/4i9zw48dnjy5s9kbc8kcy6av718q6fnp-vm-test-run-hydra-kubernetes-managed-warm-archive`.

At `14a076f9c`, `kubernetes-managed-warm-transfer` passed with managed Iets, the stock Nix builder and the receiver on three guests with distinct stores. The builder and receiver initially lacked the selected derivation, its generated input and the output. Before the scheduler started, hiding the cache caused the operator’s staging step to fail with HTTP 404. There was no realization grant or launch. On retry the builder fetched only the derivation and input archives from the signed cache. The driver checked the staged closure against the evaluator’s metadata and the declared output against the original selection. It stopped the cache before scheduling. The build settled and a replacement gateway Pod on `kube2` showed the same result while evaluation was still open.

A separate issuer on the builder checked the original worker’s identity and wrote the delivery order before source garbage collection. A Helm upgrade placed the publication gateway on `kube1` with a read-only claim pinned to that sender node. After delivery and garbage collection on both builder and receiver, the driver checked both retained closures and recovered the same receiving reference. A busy sender lock and a stopped receiver each hid the publication while the build stayed successful. The publication returned after unlock, survived gateway Pod replacement on `kube1` and returned again after receiver restart. One PostgreSQL writer hosted all three databases on the receiver guest. This run leaves cross-host gateway recovery and managed replica failover open. The script took 165.64 seconds and cleanup finished at 166.89 seconds. The result was `/nix/store/idh60c5z4n53cr9bkfh7bvbg1nbfiqah-vm-test-run-hydra-kubernetes-managed-warm-transfer`.

At `3857dc1c2`, `kubernetes-managed-warm-advertised` passed with managed Iets, the stock Nix worker and the receiver on separate guests and stores. The worker staged inputs during Start. Three scheduler passes failed in turn with the derivation advertisement hidden, the derivation archive missing and the already copied input’s advertisement removed. After each failure the evaluator and the same pending realization assignment retained their charges. There was no launch claim, local handoff or executor or build unit start. After restoration the worker completed the original assignment once. The signed cache served one successful archive body each for the derivation and generated input across all attempts. A replacement gateway showed the same result before evaluation sealed. Garbage collection ran on the builder after issuance and on both builder and receiver after delivery. Both output closures and the receiving reference survived. This run used one PostgreSQL writer and did not exercise collection during staging. The script took 157.85 seconds and cleanup finished at 158.80 seconds. The result was `/nix/store/pp67clg0clzf4fqcjjayajginlg882cd-vm-test-run-hydra-kubernetes-managed-warm-advertised`.

## Lose the writer while a worker stages inputs
%%%
tag := "check-helm-managed-staging-promotion"
%%%

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-managed-warm-advertised-writer-loss.x86_64-linux
```

The six-guest test passed at `20b73be44` on x86-64 Linux. The {ref "check-helm-managed-host"}[live build test] at `c8e5cc022` lost its writer after the worker claimed the launch. This run lost the writer before the worker claimed the realization. Managed Iets had reported the selected output and was still waiting to seal.

1. The worker copied the generated input from the signed cache while the derivation archive was missing. The driver restored that archive and hid the input’s advertisement. Even with the input valid locally, the worker could not claim the launch. Both the evaluation and realization grants stayed charged.
2. Between scheduler and reconciler visits the driver crashed `kube3`, which hosted `hydra-db-1`. CloudNativePG promoted `hydra-db-2`. The driver checked a new write through the original database Service and matched both ledger histories, requests, grants and charges on the successor. The worker identity, directory entry and report binding also matched, as did the registration and held cursors. Within 83 seconds of the crash the same gateway Pod had replayed the trigger and the driver had verified the original registration.
3. The missing advertisement still blocked a claim after promotion. The driver found no launch row or local decision. Neither the executor nor the build unit had started. After restoration, claimant 19 completed operation 81 on the original assignment. The driver checked one launch, one start of each managed unit, the retired claim and the released slot. The cache served one successful archive body each for the input and derivation across all attempts.
4. A replacement gateway recovered the result before the evaluator sealed. After delivery and garbage collection on both stores, the receiver returned the same reference and closure. A busy sender lock or an unavailable receiver hid publication while the build remained successful.

The evaluator journal and worker storage survived. The gateway replacement followed settlement. This run leaves simultaneous gateway loss and recovery from journal loss open. The script took 455.53 seconds and cleanup finished at 458.91 seconds. The result was `/nix/store/x61lfkdx0ca5vaagllb063mpbjx6yik8-vm-test-run-hydra-kubernetes-managed-warm-advertised-writer-loss`.

## Remove the managed gateway that acknowledged a trigger
%%%
tag := "check-helm-managed-gateways"
%%%

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-managed-warm-gateways.x86_64-linux
```

The six-guest test passed at `807924190` on x86-64 Linux. Helm placed two Ready gateway Pods on `kube2` and `kube5` behind one Service. Both used the same Secret, source registry, evaluator ledger and managed destination. CloudNativePG kept the same writer. Managed Iets ran on the separate origin guest, the stock Nix worker on `kube1` and the receiving store on `kube2`.

1. The first POST through the Service returned HTTP 202 for run 1. A test trigger recorded the registry insert’s token, invocation and database client address in the same transaction. That address matched the Pod on `kube5`. Only its proxy trace contained the token and HTTP 202.
2. After settlement, delivery and garbage collection on both stores, the driver stopped the delivery channels. Each Pod separately replayed the same trigger and confirmed the original publication through the sender archive and receiver. Neither Pod mounted the sender’s files.
3. The driver scaled `hydra-managed-warm-gateway-1` to zero and waited for its Pod to disappear. Only the original `kube2` Pod remained Ready. The Service kept its UID and ClusterIP. By 6.42 seconds the driver had recovered the original receipt and publication with the same registration, execution and released grants. A changed force choice returned HTTP 409. Stopping the archive hid publication while the build stayed successful. Restarting it restored publication.
4. A new trigger selected a different derivation, input and output for run 2. All three were absent on the builder and receiver before dispatch. The worker fetched both new archives, built the new output and retired a distinct execution. By 41.55 seconds the driver had verified both replays, two grants per ledger, two launches and the original receiving closure. Run 2 had no publication.

Both times start before the removal sequence’s initial checks. The driver removed a gateway after acknowledgement and settlement. It kept the hosts running and retried requests sequentially. Lost replies, simultaneous duplicate submissions and combined writer loss require separate evidence.

The script took 593.88 seconds and cleanup finished at 596.26 seconds. The result was `/nix/store/nny80293q3a4r9jn798i3k1r491q2mxs-vm-test-run-hydra-kubernetes-managed-warm-gateways`.

## Replay a publication after losing the sender host
%%%
tag := "check-helm-managed-gateways-journal"
%%%

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-managed-warm-gateways-journal.x86_64-linux
```

This six-guest variant is pending a guest run. It uses the {bpref "managed-publication-journal"}[publication journal] in the managed database and the PostgreSQL evaluator journal. The issuer reserves the original order before delivery. Even after delivery neither gateway may report a publication until the receiver confirms the pending entry. Both gateways get read access to the journal and a route to the receiver. Neither gets an archive route or a sender volume.

Power off the builder and sender on `kube1` after confirmation. Require the same database writer, quorum and evaluator route through the surviving ingress. Collect the receiving store again and replay through the Service and both original Pods. Check the original registration, released grants, single launch, exact confirmation and verified receiving closure. Stop the receiver and require fresh calls from both Pods to hide publication while retaining the successful result. Restart it against the same store and require the original publication to return.

The sole receiver and its disk on `kube2` must survive. This cut follows settlement and delivery. It does not exercise loss of a live execution, recovery of a missing receiving store or admission of new work without the builder.

## Lose the writer and replace a gateway in one managed run
%%%
tag := "check-helm-managed-gateways-writer-loss"
%%%

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-managed-warm-gateways-writer-loss.x86_64-linux
```

The six-guest run is pending. Five K3s guests use 4 GiB each and the evaluator uses 2 GiB, for 22 GiB of guest RAM before host overhead.

1. Keep both Helm gateways off the initial CloudNativePG writer host. After partial input transfer, cut power to that host before any execution claim. Require promotion on another host, replay through the same Service and reject a conflicting retry while the old VM is down. Compare the original registration, charges, cursors and worker identity. Restart the old host and require its former writer to replay both database receipts and reject a direct insert as read-only.
2. Delete the Pod that did not acknowledge the trigger. Require a new UID in the same Deployment and replay directly through it. With input metadata still missing, another scheduler visit must leave the existing grant held without a launch.
3. Restore the signed metadata. Kill the host coordinator during the charged stock Nix build. Run a new coordinator turn, reject the stale turn and preserve the live worker through settlement. After publication, remove the answering Pod. Only the new Pod may serve the original Service. Require publication replay, idle withdrawal, a fresh worker identity and a distinct cold build.

The driver tests sequential faults with an operator-controlled host worker. It interrupts the actuator process while its host stays up. Pod autoscaling, partition fencing and loss of the evaluator journal remain separate checks.

## Replace the coordinator that granted a running build
%%%
tag := "check-helm-managed-coordinators"
%%%

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-managed-warm-coordinators.x86_64-linux
```

The six-guest VM run is pending. This variant extends the writer-loss and gateway replacement sequence on the same protected histories. Its final phase runs both scheduler and evaluator reconciliation in each of two Helm Pods on distinct hosts.

1. Stop the host-side scheduler and install the jobset’s trigger cursor once. Give both Pods the same immutable Secret with the source reader, ledger and managed writers, placement and service routes. Require committed trigger and registration cursor advances from each Pod IP before submitting new work. This observation requires the database to see untranslated, distinct client addresses.
2. Block a fresh stock build. Attribute the winning grant by a transaction-local audit of its receipt. The launch and cursor comparisons can have different winners. Cordon the grant writer’s host and delete that Pod. Keep its replacement pending. Require the survivor’s original Pod and container identities, newer cursor writes including the held grant scan, the same charged occurrence and the same running worker, executor and build.
3. Release the build and verify joined settlement by the worker, evaluator release by the survivor and one start per execution unit. Require the same surviving pair of processes to admit another revision and recover both receipts. Allow scheduling on a third host and require the pending Pod to join without another install. Check committed cursor progress from both current Pods.
4. Keep the original host cordoned. Cordon the survivor’s host and delete that Pod too. Require the replacement’s UID, IP and container IDs to stay fixed while the next Pod remains pending. Wait for both old database clients to disappear. With only the spare node schedulable, require the replacement to advance both admission cursors and write exactly one evaluator grant and one realization grant for a fifth revision. Check its evaluator release, the worker’s joined result and all five trigger replays before restoring scheduling.

Both this Pod deletion variant and the {ref "check-helm-managed-coordinators-node-loss"}[coordinator node loss variant] use the PostgreSQL evaluator journal throughout, including the earlier database promotion. The scheduler and reconciler run with read-only root filesystems and just the immutable configuration Secret mounted. Neither receives a shared coordinator disk or a SQLite queue. Both variants check the protected authority marker and absence of the local evaluator database. Pod deletion requires five sealed reports and node loss requires four. Apart from the {ref "check-helm-managed-gateways-journal"}[sender loss variant], the scheduled and gateway variants without coordinator Pods use a local SQLite evaluator journal, including the separate {ref "check-helm-managed-gateways-writer-loss"}[gateway writer-loss check].

This injection exercises Pod deletion under a scheduling constraint. The host actuator, evaluator, publication archive and receiver keep their original custody. Physical node loss, partition fencing and automatic detection of stalled processes remain open.

## Power off the granting coordinator’s K3s node
%%%
tag := "check-helm-managed-coordinators-node-loss"
%%%

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-managed-warm-coordinators-node-loss.x86_64-linux
```

This eight-guest variant needs 30 GiB of guest memory before host overhead. The VM run is pending. It extends the {ref "check-helm-managed-coordinators"}[coordinator check] with two dedicated K3s agents. Keep the original five cluster nodes running through this cut. Database writer loss and rejoin happen earlier.

1. Require commits from both coordinator Pod addresses. Identify the granting Pod from the charged assignment and confirm it is the only Pod on its node. With the stock build blocked, power off that VM. Require its process to have exited and the same Kubernetes node to lose readiness. Kubernetes can retain the stale Pod record after power loss.
2. Keep all spare nodes cordoned. After outstanding database transactions from the failed Pod clear, require the surviving scheduler and reconciler to advance all three cursors with unchanged Pod and container identities. Compare the charge, launch, worker processes, route, gateway, evaluator and database writer before releasing the build.
3. Finish that occurrence once. Require a fresh revision with both grants attributed to the survivor while the failed VM remains off. Preserve all four histories. This case leaves worker, evaluator and receiver host loss and network partition fencing open.

# Warming a standby before the next grant
%%%
tag := "warm-pressure-checks"
%%%

* *Calibration.* `lean-tests/RealizationTelemetry.lean` exports zero CPU delta with unavailable memory, then positive CPU. Check pair identity, boot and clock. Reject reset, disappearance or changed invocation. Subtract manager delay before rounding. Private files and synthetic manager leave clock synchronization and host attribution open.
* *Demand.* `WarmPool.lean` seeds protected named SQLite with and without charge. `WarmPool.py` runs the continuous scheduler against simulated `kubectl`. Each baseline Deployment read publishes a synthetic pair. Over one second 500001 μs rounds up to 501 milli-threads. Only the charged source activates its standby. Replay starts the idle grace period. The gate closes before requesting zero replicas. Verify waiting, contraction and return to cold with unchanged grants and no standby grant.
* *No signal.* Exclude missing or malformed samples, pre-start, stale or future readings, wrong scopes or clocks, short intervals and reused elapsed endpoints. Unknown, reset, zero and below-threshold CPU give no signal. Legacy one-shot output omits pressure. No job-level CPU attribution or latency claim.

`WarmPool.py` also varies Pod UID under fixed worker name, claimant, Deployment, ReplicaSet, Pod name and template.

1. Missing confirmation or rollout lag preserves the prior binding. When the UID changes between inventory and confirmation, store only the confirmed UID. Restart with that UID requires no replica write. Reject wrong controller, malformed UID, incomplete listing or extra Pod.
2. After B contracts, stop the scaler, remove the pressure rule and make B a baseline worker. Wait for drain. Reject the prior activation’s Ready Pod. Bind the new UID despite the older ReplicaSet.
3. Return B to standby. A two-lane restart retains its UID. The gate must close before the provider writes zero replicas and stay closed after it returns an error. Require `waiting`, error, `cold` without `scaledDown`. A reports `running` again with original assignment and CPU charge. No launches.
4. Make B baseline again. Reject stale status, remaining Pod and earlier activation marker. Require a new binding. Only the simulation exposes the write. Neither a {bpref "warm-pool-turns"}[lost reply] nor a later observation alone identifies it or proves physical drain.

## Check the baseline relay with scripted samples

`lean-tests/BaselineRelay.lean` combines synthetic producer readings, in-process unary calls, actual file replacement and named SQLite grants.

* Fresh challenges preserve the pair. A foreign challenge fails decoding. The file remains absent for a wrong population or boot, missing or reset counter, future time, stale endpoint or overlong interval. Reject mixed-case reserved names but accept shorter or nonhex lookalikes.
* Preserve the original pair. For a fixed charged source, start and watermark, read 500 milli-threads then consume a replacement zero without a signal. Neither replay with a newer UTC stamp nor elapsed progress with older UTC replaces zero.
* A high reading consumed before a source grant cannot warm the standby afterward. Fresh pressure requests a replica with the gate closed. A lost baseline reply and sampling failure preserve the file.
* Carry the {bpref "warm-pool-fleet-turn"}[worker state] through a simulated write that reasserts the existing replica request, changes the provider version and loses its reply. The turn clears idle evidence and retains the 501 milli-thread sample’s elapsed endpoint. Even with a ready standby, replay leaves its launch gate closed. Replace the file outside the relay with two decodable readings at a newer endpoint. One changes the clock identity and the other exceeds the persistence horizon. Neither moves the watermark or requests another write.
* Restore the prior file and publish the valid reading at that same newer endpoint. The simulated provider acknowledges the request without changing its version. The gate stays closed. A later sample and a changed version admit the ready standby before its grant. After the grant, a sampling failure leaves both charges in place. The source gate stays closed.

Population samples establish neither execution nor quiescence. Explicit writer turns exclude network, independent scheduling and host measurement.

## Interrupt and resume a live pressure source

`kubernetes-warm-pressure` checks the {ref "warm-pressure-deployment"}[pressure rule] with the `kubernetes-warm-pool` grant path. Both require three guests, 8 GiB guest RAM plus host overhead and three 20 GiB virtual disks.

Run `nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-pressure.x86_64-linux`.

The first build waits then runs a bounded CPU loop. Verify labelled builder in dedicated `nix-daemon.service` cgroup with separate build cgroups disabled. Pin boot, invocation and population independently. Check `--baseline` then use `hydra-phase-collect --serve-baseline` on A and a single queue-host gRPC file writer `--relay-baseline`. Assume trusted route, compatible clocks and isolated daemon. Readings include descendants and cannot isolate one job.

1. Start relay first. Missing and low readings keep B cold. Freeze the scaler during a busy reading, stop the source and thaw after expiry. The unchanged file must leave B cold.
2. With two lanes, delay A’s next Deployment read before invoking K3s. Require at least two cold B turns. Restart the source. B must activate and admit the Ready Pod’s UID before A resumes. Only A has an intent, grant and launch. The same A call remains blocked without overlap or a successful turn. Require `running` after release.
3. Before the second registration, match `Dedicated daemon milli-threads` fields `activated` and `clockUsec` to fresh relay rate (at least 100 milli-threads) and elapsed endpoint. Rollout may precede this turn. The same Pod and container accept the second grant.
4. Stop the source during this build. Failed polls preserve the file. Allow an in-flight turn and one use of the final high reading. Require two further running turns without a signal. Hold beyond grace. Contract after release while A stays charged.
5. With the source down, a third grant activates a new B Pod without pressure and produces the selected output. Require exactly two B activations. Only B reports pressure, always from A with strictly advancing endpoints. No latency comparison.

# From jobset forms to a second worker
%%%
tag := "warm-jobset-checks"
%%%

Run this opt-in check on x86-64 Linux with KVM. Allow 10 GiB of guest memory, three 20 GiB virtual disks and space for the host and images.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-jobset.x86_64-linux
```

The K3s server runs the Perl UI, Lean gateway, scheduler, registry, ledger, authorities and scaler. Each of two agents hosts Iets, its journal and a Nix daemon. Helm deploys only {ref "warm-worker-deployment"}[realization workers], one slot each. A starts with one Pod, B at zero.

The first two jobsets share a source and offer both evaluators. Verify local HTTP form redirects and recorded tokens. Both agents start without the derivation or outputs. Disable substitution. Use `--once` for evaluations, admission and first launch.

1. The first evaluator reports `["ci","job"]` while a sibling waits. Grant the first selection to A, then stop the named authority before dispatch. A remains ready while the exact worker command returns unconfirmed, the ledger keeps the original charge and there is no claim or launch. Restart the authority on the same SQLite history. Require the same Pod to launch that grant once before seal with the derivation absent on B.
2. Submit the second form with the first evaluator and A slots held. The second evaluator instantiates the same derivation locally. Offer A then B. Grant B with a closed gate, zero desired replicas and no Pod.
3. After one-shot enrollment, delay starting the continuous scaler. While B’s Service lacks an endpoint, continuous `execute-realizations` must report at least two unconfirmed commands for the same request, generation and winning operation. Verify unchanged assignment, descriptor and charge without launch or builder start. Diagnostics alone cannot identify the cause.
4. Pause the continuous {bpref "headless-named-realization-consumer"}[consumer] before starting the {bpref "warm-pool-turns"}[scaler]. Match the Ready Pod’s UID in the gate and EndpointSlice. Stop the scaler and delete that Pod. Require the Ready replacement to bind the original grant and refuse Start while the gate retains the old UID. Resume the same consumer and observe a retry before restarting the scaler. Require the new gate to match the replacement and both builders to start once while the first journal stays open.
5. Release the sibling and seal both journals. Release A and verify output absent on B but valid on A. Kill the scaler while B’s grant remains claimed. Require one new durable scaler epoch and fresh running turns beyond the 35-second idle grace. Verify the same B Pod, consumer, launches, grants, and journals. Release B and require a waiting turn followed by a single contraction, with four settled grants.
6. Once B reaches zero, verify the history is unchanged. A still supplies a worker observation. B retains success and `reportedPath` with `worker` and `outputPath` both `null`. HTML attributes the path to the evaluator.
7. Submit the third form with a distinct source. Offer both evaluators with A first and allow only A to realize. Require execution of the third build and six settled grants. Replay all three tokens and require unchanged runs, intents, requests, grants, charges, launches and journals.

The full seven-step sequence passed in the three-guest VM at `568058ec`. The test trusts synchronous returns and uses configured alternatives and committed grants. It excludes pressure activation and cross-host derivation transfer. Equal paths cannot establish publication.

The named queue recovered after a forced stop of its only writer host at `75dc23a5`. The three-guest test produced `/nix/store/49sx96by7ad3xkd866bbqb54518fqgfj-vm-test-run-hydra-kubernetes-warm-jobset-queue-reboot`. From that revision, allow 10 GiB of guest memory and three 20 GiB disks.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-jobset-queue-reboot.x86_64-linux
```

After step 1 the driver crashed `kube2` with A’s build claimed and the evaluation still open. It waited for the VM to exit and restarted it on the same disk. The boot ID changed and transient configuration was absent. Before Hydra restarted, both SQLite integrity checks passed and the complete registration and queue dumps matched their pre-crash contents. Both agents retained their evaluator processes and journals. A’s blocked builder kept the same output, host boot ID, PID and start tick.

The driver restored only the configuration, checked the scope pins, restarted the named authorities and matched A’s original Pod and Service endpoint. Replaying the first browser token through the new gateway and retrying realization preserved the same grant, charge, claim and builder. Steps 2 through 7 passed. The replacement scaler kept B running beyond idle grace and contracted it after settlement. A built fresh work and replay of all three tokens preserved the six settled grants.

At `6394042a` the queue also recovered on a different host. The result was `/nix/store/g04c208imcdpl3q5v53pad30dgh8gzhn-vm-test-run-hydra-kubernetes-warm-jobset-queue-relocation`. Allow four 20 GiB root disks and one 512 MiB data disk. Three of the four guests run at once, using 12 GiB of guest memory.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-jobset-queue-relocation.x86_64-linux
```

K3s kept its state on `kube1`. The driver confirmed that `kube2` had exited before moving the data disk to `kube4`, which booted with a fresh root. The disk image inode, filesystem UUID and both SQLite dumps matched. The worker authority address moved with the queue. Browser requests used the local site on each host.

The driver forced the crash at 108.32 seconds and completed the host exit and surviving worker checks at 108.59 seconds. By 163.63 seconds the new gateway and reconciler had replayed the first token and retried realization with the same held claim, builder and evaluator journals. The replacement scaler kept B running past idle grace and contracted it after settlement. A completed fresh work. All three tokens replayed with six settled grants. Cleanup finished at 330.54 seconds. These are elapsed times from one run.

Both tests require exclusive access to the retained disk and include an outage. Disk loss, automatic relocation and coordination between concurrent writers remain open.

The separate directory writer test passed at `b1c46942`. Allow 16 GiB of guest memory and four 20 GiB virtual disks.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-jobset-writer-loss.x86_64-linux
```

CloudNativePG replicates the {bpref "postgres-executor-directory"}[executor directory]. Place both evaluator and worker pairs on the two standby hosts. Crash the writer host while A holds its first build. Compare the three enrolled routes directly on the old writer before loss and on the promoted writer after recovery. Require unchanged grants, launches and journals. Withhold B’s grant until explicit enrollment through the original writer Service, then finish the remaining steps through replay of all three tokens. The browser, SQLite registrations, named queue and grant ledger stay on `kube2`.

# Comparing worker placement and cache traffic
%%%
tag := "warm-transfer-checks"
%%%

Run three browser jobs on each of two fresh clusters with {ref "warm-jobset-checks"}[identical requirements]. `kubernetes-warm-transfer` requests {ref "worker-locality-deployment"}[worker locality] only for job three. `-reference` always uses inline planning. Run both in Bash from the checkout.

```
mkdir -p .lake/tmp _out
export TMPDIR="$PWD/.lake/tmp"
warm_pair() {
  sample=$(mktemp -d "$PWD/_out/warm.XXXXXXXX") || return 1
  echo "$sample"
  for arm in reference locality; do
    name=kubernetes-warm-transfer
    if [ "$arm" = reference ]; then name=$name-reference; fi
    nix build -L --max-jobs 1 --builders '' "$@" --out-link "$sample/$arm" \
      ".#hydraJobs.nixosTests.$name.x86_64-linux" >"$sample/$arm.log" 2>&1 || return 1
  done
  python3 nixos-tests/compare-warm-transfer.py \
    "$sample/reference/transfer.json" "$sample/locality/transfer.json"
}
warm_pair
```

Each `transfer.json` supports comparison even from cached builds. Match work, ordered offers, free capacity, registration gaps and output digest. `missingNarSize` sums advertised uncompressed NAR sizes missing at the selected worker. Without logs HTTP measurements remain absent.

For fresh samples once both outputs exist use `warm_pair --rebuild` in the same shell. Compare HTTP samples only when both logs contain exactly one complete `HYDRA_WARM_COMPARISON` record each.

```
python3 nixos-tests/compare-warm-transfer.py \
  "$sample/reference/transfer.json" "$sample/locality/transfer.json" \
  --logs "$sample/reference.log" "$sample/locality.log"
```

Retain original logs. SHA-256 matches each record to `transfer.json` without authenticating logs or distinguishing identical reruns. Archive URLs and statuses appear in `HYDRA_WARM_TRANSFER` for jobs one and two and `HYDRA_WARM_LOCALITY` only for locality job three.

## Reading the comparison

`thirdLocalityMinusReference` gives signed job-three differences. No sign is required. Probes and retries can outweigh archive savings. In one opt-in pair (runtime `2f038c46`, drivers matching `d2c0d2ea`), locality moved job three from A to B without grouped probes.

:::table +header
* * Body bytes
  * Reference
  * Locality
* * `archiveBytes`
  * 632 (two responses)
  * 496 (one)
* * `metadataBytes`
  * 1,140
  * 1,765
* * `failedBytes`
  * 0
  * 0
* * `totalBytes`
  * 1,772
  * 2,261 (+489)
:::

Both arms at `01765811` reproduced these counts and the same output. The selected offer’s missing uncompressed NAR estimate fell from 1,112 bytes to 984 bytes.

`http` gives response counts and bytes in A, B order. `initial` includes first two jobs, deliberate 404 and retry. `planning` spans the third grant and a second reconciliation without advice. `execution` covers dispatch through result. `third` combines planning and execution across workers.

A 200 status can precede a write failure. Require complete server logs, dedicated Pod or agent addresses and no competing clients. Match requests to flushed expected-length responses. Incomplete writes invalidate measurements. Count retries separately, archive and metadata 200 bodies separately, 404 bodies as failures and HEAD as zero. Exclude headers, transport, other services and verification costs. Client receipt, speed and general savings remain unknown.

## Matching the work

Managed Iets on the server publishes to a signed file cache. The scheduler checks eligibility in that directory. Both agents start with Bash. Before import check the worker’s `NIX_SSL_CERT_FILE` against the pinned bundle. Workers use HTTP without a TLS handshake.

All three forms offer A then B. Switch publication profiles between jobs on one journal.

1. Seal job one while it occupies A. Gate the second seal on a sibling. Wake B and hide its new text archive. Require successful derivation metadata, text 404, held charge and no launch. Allow partial imports. Restore the archive, retry the same grant and settle both jobs before sibling release.
2. Keep the scaler running. Require original Pods and containers, matching launch gates and free capacity. Job three has a fresh derivation and output with job two’s exact text input. Sum advertised `NarSize` for each worker’s missing registrations. In both arms A lacks the derivation and text, B only the derivation.

:::table +header
* * Job three
  * Reference
  * Locality
* * Worker requests during planning
  * None
  * Both read derivation metadata
* * Placement
  * A
  * B with `phaseAdvice` set to `changed`
* * Archives during execution
  * A fetches both
  * B fetches only the derivation
:::

* Before dispatch forbid archive requests and registration changes. Check grant and charge. Reconciliation without advice must preserve the grant.
* During execution only the winner contacts the cache. Neither worker fetches Bash. Verify received paths and identical output bytes. The other worker must lack the third derivation and output.
* Observe live results. Time contraction from just before B’s last release against the 95-second grace. Replay all forms after contraction. Require unchanged receipts and no cache requests. A retains live paths. B retains success and evaluator paths only.

Guests sign preinstalled Bash locally and discard private keys. Strip content-address assertions from private metadata copies for each derivation and text input. Require rejection without trust and acceptance with publisher key alone. Served content addresses may suffice independently.

{bpref "named-staged-start"}[Staging] assumes stable stores, truthful metadata and trusted routes. Trust synchronous completion. Compare only while both workers answer. The {ref "worker-locality-checks"}[two-store check] also distinguishes equal path counts of unequal size.

# Timing a fresh Pod per request
%%%
tag := "check-pod-timing"
%%%

This opt-in experiment runs separately from the Helm scenarios. Run the following on x86-64 Linux with KVM. A cache hit reuses earlier measurements. Add `--rebuild` for fresh samples and inspect `HYDRA_POD_SAMPLE` and `HYDRA_POD_SUMMARY` in the live log.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-pod-overhead.x86_64-linux
```

One offline K3s guest (two virtual CPUs, 4 GiB) uses a preloaded image and one host daemon. Compare a resident Python worker receiving FIFO requests with a fresh bare Pod via `k3s kubectl create`. Both call `nix-store` on distinct pre-instantiated Bash derivations. Check initial absence, build marker, correct bytes and store validity.

After one warm-up each, eight serial pairs alternate order. On `c6d1754d` median submission-to-receipt times were 206.3 ms resident and 1541.0 ms fresh. Median paired excess from submission to `nix-store` invocation was 1297.8 ms.

Submission may overlap execution. Timing includes the different clients, return and polling. It excludes resident startup, later status and cleanup. The experiment omits Job controllers, Hydra scheduling, image pulls, cross-host transfer and isolated builder startup. Samples give no general threshold.
