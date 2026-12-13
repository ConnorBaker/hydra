import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Durable completion" =>

The `completion-history` check runs a common controller recovery scenario against the {bpref "sql-completion-adapters"}[PostgreSQL and SQLite adapters]. The test kills the controller process after commit and before reply. A fresh process reads the decision, checks identical and conflicting retries, and checks isolation between request generations. The PostgreSQL database runs on a separate guest and stays active during recovery.

The {bpref "postgres-guarded-completion"}[guarded PostgreSQL] cases use two controllers and one database guest. The test holds a request row and observes the second controller queued behind the first before releasing it. It checks exact receipts after both processes exit successfully. When both submit the same expected assignment, one grant succeeds. Replacement queued first makes the old report stale. Resolution queued first commits the decision and causes the replacement to be refused. A fresh process recovers the winning decision.

The lost-grant scenarios exercise the same {bpref "recoverable-completion-store"}[recoverable interface] through the {bpref "postgres-recoverable-grants"}[PostgreSQL] and {bpref "sqlite-recoverable-grants"}[SQLite] adapters. A controller is killed after the grant commits and before replying.

A fresh process observes the exact pending dispatch, including its work descriptor, before it retries the original grant. Both variants then contest replacement and compare the resulting dispatch, grant receipts, and resolution receipts with the Lean grant model. PostgreSQL queues two controllers against a locked row. SQLite starts competing tasks against the same local database file.

The shared scenario checks that an earlier refusal stays replayable, historical grants do not restore superseded dispatches, and stale claimant or assignment values cannot resolve the current generation. It also checks replay of the winning decision and isolation between generations.

Focused runs passed with pinned PostgreSQL and SQLite. These finite histories exercise the {bpref "assignment-grant-recovery"}[grant recovery obligation]. Relating all allowed concurrent histories and covered storage failures to the model remains part of adapter correspondence.

# Discovering work after controller loss

The {bpref "current-grant-discovery-interface"}[current-grant discovery] fixture prepares an isolated ledger on each adapter. It commits live grants for two generations of one request and a live grant under a second request. It also commits a replacement, a terminal resolution, and a reservation without a grant.

The test kills the preparing controller after commit and before reply. The fresh observer runs on a different controller guest for PostgreSQL and in a new process on the same guest for SQLite. It receives connection settings without a list of generation keys and observes the grants across the whole ledger and within the scope of one request.

The fixture checks that discovery returns each expected generation once, irrespective of order. It reads the dispatch for each returned key and compares the current assignment and work descriptor, including non-ASCII text and a NUL byte.

The terminal and unassigned generations are absent from the key sets, and the request-scoped observation excludes the other request. A historical receipt remains replayable after replacement. Repeating the scoped observation after that replay returns the same key set and current dispatches. General guarantees for dispatch progress and writer promotion remain open.

# PostgreSQL promotion after synchronous flush
%%%
tag := "check-promotion"
%%%

The `completion-failover` fixture uses a PostgreSQL 17 primary, a physical standby, and a controller on separate guests. With standby replay paused and the standby receiver stopped, the fixture issues a real evaluation journal seal and observes its commit waiting in `SyncRep` without a reply.

It resumes the receiver and observes the successful reply while replay is still paused. It powers off the writer, checks the old endpoint is unavailable and the standby has received further WAL beyond the replay position, then resumes replay and promotes the standby manually.

Fresh processes read exact live dispatches at both scopes, replay grant and terminal replies, replace a grant, and commit a guarded resolution. The seal is observable with its original source, report, count, and terminal bytes. An identical seal replays, a changed outcome conflicts, and the sealed attempt refuses new reports. A separate open attempt retains its original binding and report and accepts a second report and a seal on the promoted writer.

The three-guest scenario passed using the pinned fixture and freshly compiled Lean verifier. The prefix preservation laws assume protection of the acknowledged log prefix, and this fixture observes preservation for one configured writer failure and one tagged seal.

The old writer stays offline throughout recovery, the clients switch endpoints explicitly, and the fixture supplies trusted claimant identities. Endpoint selection, authentication, writer fencing on restart, and the general {bpref "database-failover-refinement"}[failover correspondence] remain open.

## Change the active SQL route

In the cooperative private pair, the {bpref "postgres-routed-launch-authority"}[routed launch adapter] recovers an exact trigger, realization binding, grant receipt, and consumed claim on the applied successor. The successor commits success for the same generation while the claim still holds the only slot. A previously opened route still reaches the old database, where the fixture's independent SQL query reads pending.

The old epoch's guarded completion observation and detached claim read both fail at the gate. Before promotion, the bound pool rejects a fixed-writer opener and a different routing scope. A fixed detached reader cannot confirm the routed claim. The focused run also checks the serialized launch route and large SQL input under conflicting ambient libpq settings. The fixture supplies the execution identity and leaves the hold charged.

The same pair disconnects the coordinator's old SQL path before the close and again with the cutoff received while replay is paused. Both attempts leave the route pending. Recovery targeted at the cutoff then makes the close visible while withholding the transaction that records the cutoff.

That standby still refuses physical promotion. After replay the candidate refuses markers from a different operation, scope, writer, or epoch, and rejects a mismatched source timeline. The test interrupts the coordinator twice, first after physical promotion before staging and then after staging before route publication.

Each time it restarts the promoted database and retries from the retained cutoff while the original management path stays unavailable. The candidate remains closed until the published receipt is released and refuses a changed cutoff. The separate path to the live old database checks that a guarded transaction still fails there after the successor commits and across old-writer restart. This fixture covers a cooperative fence that has already taken effect for a dedicated pair.

# Independent fencing after SQL endpoint loss
%%%
tag := "partition-fence-fixture"
%%%

The Linux `lean-laws` case uses a private PostgreSQL primary and direct standby. It discards the reply to one write and protects the later read that reveals it. A separate SQLite register authorizes the read after the standby flushes the required WAL. Moving the old SQL socket makes the coordinator's endpoint unavailable while an existing transaction remains live. The coordinator closes acknowledgement admission and withholds the route while exclusion is unknown.

The fixture supervisor commits an exact restart hold, stops the designated old process, and denies restart from a fresh supervisor invocation. The cached commit fails. The coordinator still refuses the receive-only standby. When replay reaches the protected cutoff, it rejects a mismatched pinned source timeline, then accepts the verified direct successor. The candidate preserves the authorized read, and an independent Lean process recovers the original receipt after a lost publication reply.

The focused run passed with pinned PostgreSQL, SQLite and Lean. The old process and both registries belong to the same private test harness. The {bpref "partition-promotion-provider-refinement"}[deployment obligation] covers independent availability of the witnesses and resource fencing in the configured failure model.

# Integrated Kubernetes failure checks
%%%
tag := "kubernetes-failure-checks"
%%%

Choose {ref "check-loss-commands"}[a failure scenario]. Follow the same receipt from submission to recovery. The {ref "check-failure-evidence"}[evidence table] separates observations available at each boundary from the checks needed to relate them.

## Check the chart, builders and database separately

Run `nix build -L --no-link .#checks.x86_64-linux.helm-chart` to lint and package the {ref "kubernetes-helm-deployment"}[Hydra chart] and render its examples without a cluster. The check covers the backend with and without an evaluator, a primary web frontend with a stopped replacement, and two active frontends. It rejects an empty release, duplicate builder names and a shared hostname for both frontends.

The offline K3s driver installs `hydra-backend` from the local chart. The integrated browser scenarios then supply the assigned Service addresses to `hydra-web`. For each release the driver requires Helm status `deployed` in namespace `hydra` and checks Helm ownership on the expected live resources. Routing, worker responses and committed receipts need separate probes. The managed builder test installs only the backend with builder endpoints.

The `kubernetes-managed-builders` fixture exercises two {bpref "kubernetes-managed-builder-endpoints"}[managed worker endpoints] on different K3s guests. Each has its own SQLite authority and a preassigned grant. A Pod probes both Services. A native client tries each grant through the wrong Service and checks refusal before sending it through the intended Service.

In the focused run, both host workers staged signed derivation closures from a third guest. Each invoked `nix build` once and produced its output only in the intended store. The charge stayed intact after Nix exited while a gated descendant remained in the build cgroup. The test checked the join record and release of the exact slot after the cgroup drained. This run used matching binaries built in the pinned development environment with the production worker wrapper.

The three-guest `kubernetes-postgres-component` check follows an acknowledged SQL receipt through a writer crash. The focused KVM run observed synchronous replication with one required acknowledgement and two streaming replicas. The Lease, writer Service and SQL peer agreed on the primary.

After its guest stopped, a different member returned the original receipt and committed a second one. The former host rejoined as a standby, replayed both rows and rejected a direct write with SQLSTATE `25006`. This checks two receipts across one power loss. A partition requires separate exclusion evidence.

## Lose the writer while a descendant holds capacity

The next three failure scenarios each use four guests. They put the Perl form behind Envoy Gateway and use CloudNativePG. The driver checks that the generated NodePort Service uses `externalTrafficPolicy` set to `Cluster`. With `Local`, an external connection to a node without a proxy can time out even when both replicas are ready.

Each jobset has a fixed worker and a separate allocation range in a shared evaluator journal. All three scenarios first replace the frontend and kill one worker daemon while a descendant of its Nix build remains live. This process restart must show a closed listener, an unchanged physical process, the same held slot and one launch. The independent execution unit stays up during this initial restart.

The driver submits each new form once. A ready frontend can still lose the response to a replay during recovery. Only a replay of a previously accepted form can retry, using the original trigger token. The driver compares the receipt, slot grant and registration with their original values both before and after that replay.

In `kubernetes-hydra` the driver checks the worker and web service files for libpq settings that limit how long an established connection can remain unresponsive. TCP keepalives start after 3 seconds idle with a 2-second interval and a count of 3. The TCP user timeout is 10 seconds. The 5-second connection timeout applies to login. These settings impose no SQL query deadline or guarantee of service availability. The driver verifies the serving writer immediately before cutting power to its guest. One build has settled during open evaluation.

The other worker's main Nix process has exited, but a live descendant still holds its charge. The promoted writer must accept a new transaction and preserve both jobsets' receipts, citations and grants. The driver checks the retained occurrence before replay.

Once the original worker settles the held attempt, the driver queries the promoted pod directly before restarting the former writer. It requires a primary with the original run ID and trigger, the original grant with its hold released and the original launch marked `retired-claimed` with `whole-action-joined` evidence.

Before the former writer rejoins, the driver stops the settled worker and submits a fresh trigger through the same ingress. A direct read on the promoted writer must show a second run and a distinct realization request with the same selection and evidence. The driver checks that registration against the new evaluator operation and report in SQLite, first while evaluation remains open and again after a successful seal.

The driver retries both tokens before and after the former writer rejoins as a read-only standby. Each replay must identify its original run. During these retries the newer run must remain latest and pending with no reported output path. The worker must stay stopped and the build log must show just the original invocation. The standby must contain both registrations and the original settlement. Both submissions select the same output.

To require a fresh build after rejoin, the driver deletes that output and checks that the derivation remains valid. It restarts the worker with substitutes and remote builds disabled. The new occurrence must hold its own charge while the descendant waits, even with the expected output bytes present.

After the descendant joins, the driver checks the second settlement and replays both forms. The browser must recover each run ID and show the newer success. The promoted writer and rejoined standby must retain both settlements with both holds released. The build log must contain exactly two invocations for this worker.

## Lose the evaluator or active builder

In `kubernetes-hydra-evaluator-loss` a `curl` client submits the Perl form from one surviving server through another server that has no local Envoy replica when the route is selected. The driver then crashes the evaluator guest with one completed and one open journal. After a new boot the test compares every report and binding on the retained disk and replaces the gateways.

The completed evaluation must remain closed. The outstanding build can still settle, but the interrupted producer's journal must stay open. The driver distinguishes this observation from an unreachable evaluator. This case preserves the journal disk and does not start a replacement producer.

`kubernetes-hydra-builder-loss` powers off the active builder on a guest separate from the database writer. Nix has verified the output but a descendant is still live and there is no whole-execution join. The driver syncs the disk before the crash.

The builder also hosts a standby, so the driver allows a temporary gap in writer readiness. Once the current and target primary, Lease holder and sole ready writer endpoint agree, the first such observation must match the original primary pod name and node. This check cannot establish continuous availability.

While the worker is unreachable, the driver polls the other jobset and must recover its earlier success by the test deadline. A fresh gateway can report the run as pending while it checks retained reports, even when evaluation and build have both succeeded. The affected evaluation must seal and its run must stay pending without a reported output path. More generally, the endpoint shows only the latest run. After a new admission, replaying an old trigger can recover its run ID without showing that run's overall status.

The driver checks a new boot ID, restores the PostgreSQL connection settings and restarts the worker on the retained disk. It replaces the frontend and retries the original trigger. The worker's `OBSERVE` call must report the same dispatch as `ACTIVE` without a result.

That answer means execution could be outstanding. It cannot prove a process survived the reboot. The test requires the original receipt, citation, claimed occurrence and held slot, one recorded launch and no join. It does not demonstrate resumption, reclamation of the charge or recovery after disk loss.

## Retry through concurrent gateways
%%%
tag := "check-concurrent-gateways"
%%%

Both concurrent gateway tests start their four guests in sequence. Each node must be ready and list its required images before the next starts. This avoids overlapping cold imports within the test. The two frontends still serve concurrently. The driver allows separate 150-second waits for the initial pair of pod names and for those pods to reach Running.

Each deployment must still pass its 120-second rollout check. The route checks and deadlines after the cut are unchanged. In a driver simulation, pods reached Running at 118 seconds and became ready at 128 and 130 seconds. Only the revised sequence accepted that schedule. It still rejected a stalled cold start or either stalled rollout.

The opt-in `kubernetes-concurrent-gateways` case uses one jobset and one PostgreSQL writer. It places two frontend pods on different K3s nodes behind the same Envoy route. Before submitting work, the test checks the ready endpoints and requires each pod's proxy log to show a request through the shared route.

The form client leaves the first reply unread. An independent SQL query confirms the committed trigger and the proxy log identifies the pod that returned the redirect. With a build descendant still running, the driver scales that deployment to zero. The route and writer must stay unchanged. A replay through the surviving pod must display the original run ID.

After the original evaluation seals, a new trigger must produce a distinct registration while the original build still holds the only slot. Replaying the first token again must name the original run without displacing the latest one. The driver checks the original receipt, grant, execution and slot and a single build invocation. This case ends before the second build. It does not test writer or host loss.

At `38786519` the initial rollout in `kubernetes-concurrent-gateways` timed out before any trigger. The replacement pod took about 118 seconds to reach Running. Both pods then showed only one of two containers ready. The log does not establish why readiness lagged.

## Lose both the replying frontend and the writer

The `kubernetes-concurrent-gateways-writer-loss` fixture checks both frontend hosts before the first rollout. Each kubelet must renew its Lease and its node must report Ready. K3s can reuse images imported from the immutable archives after a restart on the same guest disk. This assumes the images remain available. The startup check is separate from the later observations of ingress leadership and database promotion.

The driver removes the answering frontend and then powers off the writer's guest before the first replay. The original reply stays unread through promotion. A direct query on the new primary must recover the committed rows before the browser retries. At this point the driver must still see the original held occurrence and just one build invocation.

Pod readiness alone can miss a routing failure. When the writer host `kube2` ran the only Envoy Gateway controller, both proxies survived, yet the route returned HTTP 503 after the warm frontend stopped. The replacement Pod and its endpoints were ready.

The revised fixture first elects the Envoy Gateway controller on the writer’s host, then adds a peer on `kube4`. The driver requires a fresh Lease renewal by the first controller just before the crash. The original peer must take over the same Lease UID with a higher transition count. After the cold frontend replays, the observed renewal time must exceed the reading taken after takeover. The peer must renew again after final settlement and replay.

Only those two nodes can host controllers in this test. The checks leave automatic replacement of the failed controller and the mechanism by which proxies learn new endpoints unverified.

Through the same ingress the warm survivor must recover the original run ID and accept a second trigger for the same jobset. The driver marks the survivor’s local state, stops it and waits until neither route has a ready frontend. The replacement on the same node must have a new pod UID, an IP distinct from both original pod addresses, new container IDs and no local markers. Through the unchanged routes it must recover both receipts. This requires recovery after an interruption.

While the first build holds its slot and the second evaluation stays open, the replacement must serve an unrelated jobset. Its worker starts without the output. The driver checks the resulting bytes, a single launch and settlement before that jobset’s evaluator seals. After the seal it replays the unrelated trigger and checks that the original hold persists.

The jobsets have dedicated workers and separate databases in one PostgreSQL cluster. The shared evaluator journal uses disjoint invocation ranges, 1–1000 and 1001–2000. Progress here relies on independent build capacity. The original writer and answering frontend stay down.

For the original jobset the driver checks the output bytes after Nix exits, then deletes the unrooted output while a descendant still holds the slot. The derivation must remain valid and the output must be absent. When the descendant joins, the first settlement records historical success without guaranteeing continued access to the output.

The original worker must rebuild the output under a distinct occurrence. While the second build holds the slot, the driver checks the bytes on the worker and requires the browser to show no output path. After both joins the promoted writer must show both settlements and the browser must show a successful second build with evaluation still open.

For the original jobset the driver checks both citations against the evaluator journal before and after the second seal. Replaying each trigger must identify its own run, leave the newer success latest and keep that worker's log at exactly two invocations.

## What does each observation establish?
%%%
tag := "check-failure-evidence"
%%%

Use an independent caller and observe each service through its normal interface. Gate progress on committed observations. Endpoint readiness permits the client probe to begin. A direct read from the replacement proves it can see the receipt, and a separate read through the original ingress checks routing to that receipt. The existing checks exercise individual boundaries. The integrated scenario must relate them to the same trigger, evaluator report, and realization grant.

:::table +header
* * Failure cut
  * Existing evidence
  * Integrated acceptance check
* * Kubernetes node or listener loss
  * `kubernetes-ingress-recovery` replays one native registry receipt after pod deletion. Its sole control-plane node and database stay up.
  * Power off one control-plane guest. Observe API writes on a surviving member and issue a client request through surviving ingress. Check recovery of the original request independently of endpoint readiness.
* * Lost trigger reply
  * The PostgreSQL native gateway fixture drops an HTTP reply after commit and recovers the run through another gateway.
  * Observe the committed run through an independent database client before removing the replying pod. Replay through the same logical ingress and compare the original invocation and binding. A changed submission must leave that binding intact.
* * Evaluation stays open
  * `evaluator-registration` and `sharded-jobset-gateway` start selected builds from accepted reports while a producer remains gated. A focused K3s run used a preloaded image with pinned Iets, Hydra's native evaluator, and the node's stock Nix daemon. A protobuf client read both selected reports and the exact attributed binding before releasing the producer. The journal then recorded the late report and a completed seal.
  * Read the exact attempt and report ordinal, confirm the producer remains gated and unsealed, and observe that the selected build starts at a separate worker using the cited derivation.
* * PostgreSQL primary loss
  * `completion-failover` powers off the writer and promotes a caught-up standby manually. The routed worker fixture separately exercises a cooperative close and stale-route refusal.
  * Establish the provider's protected history before powering off the actual primary. Recover the same receipt through the writer Service after a different instance becomes primary. If the former instance rejoins, query it directly and check that it refuses writes. Partition fencing remains a {bpref "partition-promotion-provider-refinement"}[provider obligation].
* * Build settlement after failover
  * The routed worker fixture preserves a consumed launch and settles it after the original builder joins.
  * Follow the same request, generation, assignment, and physical occurrence across failover. Observe the hold while the original process lives. Check the output bytes and settlement separately. Verify that replay creates no duplicate launch or hold for that request.
* * Origin store loss
  * The {bpref "nix-verified-derivation-replica"}[replica fixture] stages through a checked pre-loss witness and rejects corrupt closures. The currently packaged managed worker consumes prepared local inputs.
  * Stage a replica and retain the exact origin witness before losing the primary source. Keep the original report citation and check the receiving closure before launch. This tests artifact recovery. Recovering a producer whose own journal or host was lost requires separate evidence.
:::

These are finite execution checks. Each covered deployment still needs the assumptions and correspondence stated in {bpref "replicated-web-jobset-publication"}[replicated jobset publication].

# Scaling and reusing realization workers
%%%
tag := "warm-worker-checks"
%%%

`WarmPool.lean` exercises the {bpref "warm-worker-launch-gate"}[SQLite gate] with a controlled clock and replica provider. Grant and release between idle reads. The count must invalidate the old interval. Hold a superseded grant by itself and require continued demand. Lose the reply to a request for zero, then reactivate at one. The delayed old write must fail its version check.

`WarmPool.lean` replaces a scaler on an open idle gate without changing the grant count. The old scaler's close must fail and leave the gate open. The new scaler closes it and loses the reply to a simulated replica change. A third enrollment with a queued grant rejects the previous scaler's read and reopen. A fresh launch still fails while the gate is closed.

The replacement activates against a new provider version and the late write fails. The original grant must still match its charged assignment. Another claimant remains under its own prior scaler. A failed enrollment spanning a new, already charged claimant must leave the active scaler in control. The test uses real SQLite and scheduled calls to a simulated replica provider. It assumes a protected history and does not exercise a live cluster.

The test delays a serialized claim across a closed gate and a scaler restart. In the in-process gRPC handler the old worker cannot consume the held grant after a different instance is admitted. A replacement with the same desired count requires a conditional write and a fresh observation. Drop a successful reply before decoding it.

After another replacement, the prior instance gets a refusal and the current instance sees the existing claim. The superseded charge survives takeover and settlement of the successor. The test rejects bare, local and managed bypasses, malformed or missing gates and startup with the legacy `enabled` column.

## Exercise independent scaler lanes with a simulated provider

`WarmPool.py` drives the scheduler against simulated `kubectl` replies. A replacement UID, mismatched pins, a changed claimant, a missing revision or stale rollout status must leave the initially closed gate closed. A fresh ready observation permits activation. These checks use real SQLite and start no worker Pods.

While B’s first provider read blocks its lane, run `--inspect` on the same ledger. An unenrolled claimant must fail before any provider reads. A complete pass must distinguish Ready standbys from A’s matching admission. In a later pass, reject C’s mismatched Deployment UID but preserve its ledger fields, report A’s replacement with a mismatch and exit unsuccessfully.

Distinguish B’s missing pressure sample from a qualifying reading. Check the recorded provider calls and SQLite’s `PRAGMA data_version` for intervening writes. Once B resumes, require the same scaler to contract both standbys under the original epoch.

The same fixture checks {bpref "warm-pool-lanes"}[polling lanes]. Zero and JSON null for `parallelism` must fail before enrollment. With a limit of 99, `--once` still visits B then C in sequence. Start continuous polling with workers B, C, A and a limit of two. Block B’s first Deployment read. C must make no call, but charged A must activate from zero and report `running` twice before B resumes.

A barrier after the first pass would prevent both later reports. Release B and require B then C to report `waiting`, then both to report `scaledDown` in that order. Reject overlapping calls within a lane and require one enrollment epoch, A’s admitted instance, the original grant and charge and no launches.

## Watch the worker wake and bind to a Pod

The separate {ref "warm-worker-deployment"}[K3s scenario] requires KVM and 8 GiB of guest memory across three guests. Run it from the checkout on x86-64 Linux.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-pool.x86_64-linux
```

The driver supplies its own values for the {ref "kubernetes-helm-deployment"}[Reusable workers example] and installs `hydra-workers` with one baseline worker and a second at zero replicas. The server hosts the scheduler, scaler and direct authority listeners sharing one named SQLite ledger.

The other two guests supply independent Nix daemons with the same derivations and no initial outputs. The driver seeds realization intents that prefer the first worker and lets the scheduler grant them. Substitution is disabled. The test trusts successful foreground returns for the synchronous fixture builds.

The five warm-worker scenarios on K3s check the installed ConfigMaps and the Pod’s `HYDRA_WORKER_INSTANCE` reference to `metadata.uid`. Before treating a Ready worker as admitted they require the selected Pod’s UID bytes at the same claimant and scope in SQLite. A cold standby requires zero replicas, no selected Pod and an explicit SQL null on the gate row. An absent row cannot satisfy this check.

Before admitting work, require the scaler’s request to keep one baseline replica to change its scale revision while preserving its Pod template, Pod UID and container ID. Hold the baseline build open. Require the second worker to wake for a grant, reuse one Pod and container for two outputs and return to zero. The configured grace is 20 seconds. The driver times from just before releasing the second of these builds until observing zero replicas, no worker Pod and a closed gate.

At each wake, compare the activation label on the Deployment, its template and the Pod with the Deployment generation recorded at zero. After contraction the old label must still be present on the Deployment and template. After two standby grants settle and B contracts, use {ref "warm-worker-inspection"}[inspection] to check A charged and matched and B cold. Compare enrollment, gate bindings and each Deployment’s UID, generation, scale revision and desired count before and after.

The same scaler must reactivate B under its original enrollment. A fourth grant must reopen the gate with a new label, Pod UID and container ID. Stop the scaler. From the controller guest use `grpcurl` with the worker and authority schemas from this checkout. Bind the fourth dispatch through the standby’s Service and observe `PENDING`. Check the exact held charge and ask the authority for `CURRENT_YES` and `UNRECORDED`.

## Replace a Pod with and without an active build

Delete the standby Pod. Require the Ready replacement as the Service’s sole ready endpoint while the gate still names its predecessor. Inspect again with the scaler stopped. Require B charged with the new serving UID, the old admitted UID and a false match. The replacement must report `UNKNOWN` for that handle. Bind it and require `START` to return `UNAVAILABLE` in a successful RPC, followed by a pending observation. Neither a disconnect nor a gRPC status of `UNAVAILABLE` can satisfy this check. The reply alone does not identify the cause.

Restart the scaler and wait for the replacement UID at the gate. Have the harness present the deleted Pod’s UID in a fresh `CLAIM_AT` call. Require refusal. At each checkpoint require the same current assignment with its charge held and no launch record. Let the ordinary scheduler dispatch it. Observe `ACTIVE` while the builder waits, release it and verify settlement and output.

Require a fifth grant to reuse that replacement while the baseline is still occupied. Let the baseline finish independently. For each completed build, verify the bytes in the intended store and absence at the other.

Stop the scaler with the fifth build claimed and delete its Pod. Require a new Ready Pod while the launch gate still names its predecessor. Start a replacement scaler. The Deployment must keep the second activation label while its scale revision changes and the gate moves to the replacement UID. The original charge must remain pending. Try dispatch again and require the replacement to refuse recovery of the direct binding. Beyond the grace interval check the same claim and charge, with no duplicate launch. The final build remains unresolved.

These are separate observations of a trusted cluster and ledger. A UID does not authenticate a worker or distinguish container restarts within a Pod. The test checks the container ID separately and presents the old UID from the trusted driver. It preinstalls the derivations and injects neither a cache failure nor a delayed physical deletion. Rebinding does not prove that the earlier daemon build stopped.

# Warming a standby before the next grant
%%%
tag := "warm-pressure-checks"
%%%

The synthetic manager in `lean-tests/RealizationTelemetry.lean` supplies a measured zero CPU delta with unavailable memory, then a positive interval. The test decodes the exported pair and checks identity, boot and clock fields. Counter reset, disappearance and changed invocation fail. A delayed calibration subtracts the manager delay before rounding. This test uses private files and does not establish real host attribution or clock synchronization.

`WarmPool.lean` seeds a protected named SQLite ledger with a charge or with none. `WarmPool.py` runs the ordinary warm-pool command continuously against each database with the same ready baseline and a single idle standby. The source Deployment read publishes one synthetic CPU sample per turn. A delta of 500001 μs over one second rounds up to the 501 milli-thread threshold. Only the charged source prewarms its standby. Replaying that same pair starts the standby's idle grace. On a later turn the gate closes before a request for zero replicas.

The trace checks activation, waiting, contraction, and return to cold, with the original grant inventory unchanged and no standby grant. Missing, malformed, pre-start, too old, future, wrong-scope, wrong-clock, short, unknown, reset, zero, below-threshold and reused elapsed timestamps provide no signal. The old one-shot outputs omit pressure entirely. These checks exercise the real scheduler and SQLite with simulated `kubectl` and synthetic readings. They measure neither latency gains nor attribution of the CPU sample to the assigned work.

The offline `WarmPool.py` test drives the Lean warm-pool command with SQLite and synthetic Kubernetes replies. A warm worker keeps its name, claimant, Deployment, ReplicaSet, Pod name and template while the returned Pod UID changes. Missing confirmation or rollout lag leaves the prior UID in the gate.

When the pre-write inventory and confirmation return different replacement UIDs, only the confirmed UID is stored. A restart seeing that same UID performs no replica write. A wrong controlling reference, malformed UID, incomplete listing or extra Pod fails confirmation.

After the pressure test contracts B, stop the scaler, remove the rule and make B a baseline worker. Activation must wait for observed drain, reject a Ready Pod of the previous activation and bind the new UID despite a retained older ReplicaSet.

Return B to standby and restart with two lanes. Enrollment must preserve B’s admitted UID. The scripted client writes zero desired replicas for B, then exits with an error. Check that B’s gate is closed before the write and afterward. Require `waiting`, the error and then `cold` for B without a `scaledDown` report. A must report `running` again with the original assignment and CPU charge.

Require no launches. Request B again as a baseline worker. Stale status, a remaining Pod and an earlier activation marker must each prevent admission. Require a new binding after rotation. Here the simulated provider exposes the write. Neither the {bpref "warm-pool-turns"}[lost reply] nor the later observation alone identifies which write took effect or establishes physical drain.

## Check the baseline relay with scripted samples

`lean-tests/BaselineRelay.lean` supplies synthetic CPU counter pairs to the producer and calls its unary handler in process. Repeated reads with fresh challenges preserve the same pair. A reply for another challenge fails decoding. A wrong population or boot, missing or reset counter, future time, stale endpoint, or overlong interval leaves the file absent. The relay preserves the original pair in a real file.

The fixture rejects reserved names even in mixed case and accepts shorter or nonhexadecimal lookalikes. With the same charged source, start time and input watermark, it reads 500 milli-threads before replacement and consumes the later zero without a signal. After a zero replaces a high reading, neither replay with a newer UTC stamp nor regression of the stamp with a newer elapsed endpoint can replace the zero.

The scaler reads that file against real named SQLite grants. A high sample consumed while the source is uncharged cannot warm a standby after the source gains a charge. Fresh pressure requests a replica while its launch gate remains closed. A lost reply and a subsequent sampling failure leave the file unchanged. Another accepted reading and simulated readiness open the standby before its own grant.

After both grants, another meter failure leaves both charges held. The source gate stays closed throughout. The sample concerns a population and provides no evidence of execution or quiescence. The test exercises production file and reconciliation operations with explicit writer turns and simulated replica responses. Network service, independent scheduling of the writer and host measurement require separate evidence.

## Interrupt and resume a live pressure source

The opt-in `kubernetes-warm-pressure` check of the {ref "warm-pressure-deployment"}[pressure rule] shares the three guests and grant path of `kubernetes-warm-pool`. The first Nix build waits and then runs a bounded CPU loop in the primary host’s dedicated `nix-daemon.service`. The fixture disables separate build cgroups there and checks that the labelled builder belongs to the service cgroup.

It checks the one-shot `--baseline` reading before starting `hydra-phase-collect --serve-baseline` on the primary host. A separate `--relay-baseline` process on the queue host polls it over gRPC and is the only writer of the sample file. The test provisions the expected boot, unit invocation and population independently. The readings include the daemon and its descendants. Attribution to one job would require additional evidence.

The relay starts before the source. Missing and low readings must leave the standby cold. The driver freezes the scaler while a busy reading arrives, stops the source and waits for expiry. On thaw the scaler must leave the standby cold with that same file.

The continuous scaler has two lanes. After the expiry check, a test client on the ledger guest delays the next Deployment read for primary A before invoking the real K3s client. Standby B must complete at least two cold turns while A waits. Restart the source. Before releasing A’s read, require B to activate and its gate to admit the Ready Pod’s UID. Only A may have an intent, grant and launch. The same process must still be waiting with no competing A read or successful A turn. After release A must report `running`.

The controller’s activation reason must match both the elapsed end time and the rounded rate of a fresh relay publication before a second registration exists. The rate must reach 100 milli-threads. The `Dedicated daemon milli-threads` marker records the rate in `activated` and the endpoint in `clockUsec`. An earlier turn may have started the rollout. The same ready pod and container must then accept the second grant.

The driver stops the source again during this build. Failed polls leave the last reading unchanged. Allow for one turn already in progress. The next turn can still use the exact final high reading once. Require at least two more running turns with no pressure while the grant remains held. The charge must survive the idle grace and the standby must contract after release while the primary remains charged.

With the source still down, a third grant must reactivate the standby in a new pod with no pressure signal and produce its selected output. Check that only B reports pressure, always from A, with strictly advancing endpoints. Require exactly two B activations. The test assumes a trusted route, compatible clocks and an isolated daemon. It does not measure a latency improvement.

Run `nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-pressure.x86_64-linux`. As with the grant-only check, allow 8 GiB guest RAM plus host overhead and three 20 GiB virtual disks.

# From jobset forms to a second worker
%%%
tag := "warm-jobset-checks"
%%%

Run this opt-in check on x86-64 Linux with KVM. Allow 10 GiB of guest memory, three 20 GiB virtual disks and space for the host and images.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-jobset.x86_64-linux
```

The K3s server hosts the Perl UI, Lean gateway, scheduler, registry, ledger, authority listeners and scaler. Each of the two agents hosts an Iets evaluator, its journal and a Nix daemon. Helm deploys only the {ref "warm-worker-deployment"}[realization workers]. Worker A starts with one Pod on the first agent. Worker B starts at zero on the second. Each has one build slot.

The driver submits two HTML forms over local HTTP on the server and checks each redirect and recorded trigger token. It uses `--once` for evaluations, admission and A’s initial launch. The two jobsets share a source and offer the same two evaluators. Neither agent starts with the job’s derivation or output. Substitution is disabled.

1. The first evaluator must report `["ci","job"]` while a sibling waits. Its selection offers only A. Require the `out` build to start before the journal seals. B’s daemon must still lack the derivation.
2. Submit the second form while the first evaluator and A still hold their slots. The second evaluator must instantiate the same derivation in its own store. Its selection offers A then B. Check that B receives the grant while its launch gate is closed and it has zero desired replicas and no Pod.
3. After one-shot enrollment, keep the scaler stopped. Start `execute-realizations` in continuous mode. With B’s Service still lacking an endpoint, require at least two unconfirmed worker command diagnostics for the same request, generation and winning operation. Independently check B’s unchanged assignment, descriptor and charge, with no launch or builder start. The messages alone cannot identify the cause of failure.
4. Start the continuous {bpref "warm-pool-turns"}[scaler]. Require the Ready Pod’s UID in both the gate and the Service’s EndpointSlice. The same {bpref "headless-named-realization-consumer"}[consumer] must drive B’s original grant through launch. Both sandboxed builders must check the evaluator-created input and signal their starts before either is released. The first journal must still be open.

Release the sibling and wait for both journals to seal. Release A first. Its output must verify while B still lacks that output. Release B, verify its output and require all four grants to settle. Check the consumer’s PID and systemd invocation across retries and settlement with no restarts. Stop it before replay. Check the jobset pages for each worker’s result. The driver times the wait for contraction from just before releasing B’s builder. The configured grace is 35 seconds.

Once B returns to zero, replay both form tokens and repeat the one-shot scheduler sweeps. The runs, realization intents, requests, grants, charges, launches and journals must remain unchanged. Both agents must still have the output and exactly one build start each. B’s run must retain success and the evaluator’s `reportedPath`. In the detail JSON, `worker` and `outputPath` must be `null`. The HTML must label the evaluator’s path. A must still supply its own worker observation.

The test trusts successful direct returns for these synchronous builds. It uses configured alternatives and committed demand. It exercises neither cross-host derivation transfer nor pressure-based activation. The matching paths do not establish publication.

# Comparing worker placement and cache traffic
%%%
tag := "warm-transfer-checks"
%%%

Does a smaller missing closure cost less to serve? Run the same three browser jobs twice. Each arm uses a fresh cluster with the {ref "warm-jobset-checks"}[same three-guest requirements]. Only the third realization in `kubernetes-warm-transfer` requests {ref "worker-locality-deployment"}[worker locality]. The `-reference` variant uses the ordinary inline planner throughout.

Run the following in Bash from the checkout. Keep separate logs for the two builds.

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

Each `transfer.json` records the controls and decision. The comparison checks matching work, ordered offers, free capacity, store registration gaps and realized output digest. `missingNarSize` sums advertised uncompressed NAR sizes for paths missing on the chosen worker. A cached output supports these checks. Without logs the script omits HTTP results. Missing measurements cannot count as zero.

For fresh samples after both outputs exist, run `warm_pair --rebuild` in the same shell. After either successful pair, compare body sizes only if each log contains exactly one complete `HYDRA_WARM_COMPARISON` record.

```
python3 nixos-tests/compare-warm-transfer.py \
  "$sample/reference/transfer.json" "$sample/locality/transfer.json" \
  --logs "$sample/reference.log" "$sample/locality.log"
```

The script checks the SHA-256 of each arm’s `transfer.json` against its log record. Retain the original logs from successful runs. The digest links the controls to the record but cannot authenticate a log or distinguish reruns with identical controls.

For archive URLs and statuses, `HYDRA_WARM_TRANSFER` covers jobs one and two in each arm. Only the locality run emits `HYDRA_WARM_LOCALITY` for job three.

## Reading the comparison

`thirdLocalityMinusReference` reports signed differences for job three. A negative `archiveBytes` means the cache wrote fewer successful archive body bytes in the locality run. Check `metadataBytes`, `failedBytes` and `totalBytes` too. Extra probes or retries can outweigh an avoided archive. The test requires no particular sign for these differences.

In one opt-in pair using the runtime from `2f038c46` and test drivers matching `d2c0d2ea`, locality moved job three from A to B. Archive bodies fell from 632 bytes across two responses to 496 bytes in one. Metadata rose from 1,140 to 1,765 bytes. Total response bodies grew by 489 bytes, from 1,772 to 2,261. These are body bytes only. This single-job comparison did not use grouped probes. One pair cannot establish a consistent saving.

Each arm’s `http` section gives response counts and bytes by worker in A, B order.

* `initial` covers the first two jobs, including the deliberate 404 and retry.
* `planning` covers the third grant and a second reconciliation without advice, before dispatch.
* `execution` covers dispatch through the third result. `third` sums planning and execution across both workers.

A server can log 200 before a write fails. The fixture pairs each request with a flushed response of the expected length. It counts 200 responses for archives and metadata separately, 404 error bodies as failures and every retry separately. HEAD responses count with zero body bytes.

An unfinished write invalidates the measurement. These checks require a complete server log, dedicated Pod or agent addresses and no competing clients. They omit headers, transport overhead, other services and verification costs. They cannot establish client receipt, speed or general network savings.

## Matching the work

One managed Iets evaluator on the K3s server publishes to a signed file cache. The scheduler checks eligibility from that directory and workers use its HTTP view. Both agent daemons start with Bash. Check the worker image’s `NIX_SSL_CERT_FILE` against the pinned certificate bundle before import. The test uses HTTP without a TLS handshake.

1. Each form offers realization to A then B. The first job seals and occupies A. Switch the evaluator’s publication profile on the same journal. A sibling blocks the second seal. B must wake for the second grant. Hide its new text archive. Require successful derivation metadata, a 404 on the text and a charge without a launch. Restore the archive and retry the same grant. Partial imports are possible. Both builds must settle before releasing the sibling.
2. Leave the scaler running. Switch profiles again. The third job produces a fresh derivation and output using the second job’s exact text input. Check the original Pod and container identities, launch gates and free capacity. Against the published closure A lacks the derivation and text. B lacks only the derivation. Sum advertised `NarSize` over each gap.
3. The reference must choose A with no worker cache requests during planning. With locality, both workers must read derivation metadata and the proposal must select B with `phaseAdvice` set to `changed`. Neither arm permits archive requests or changed registrations before dispatch. Check the actual grant and charge, then require another sweep without advice to preserve the grant.
4. Only the winner may contact the cache during execution. A must fetch both missing archives in the reference run. B must fetch just the derivation in the locality run. Neither needs a Bash archive. Verify the received paths and the same output bytes. The other worker must still lack the third derivation and output.
5. Observe live results. Compare the interval from just before B’s last release to observing contraction with the 95-second grace. Replay all three forms after B contracts. Require unchanged receipts and no new cache requests. A’s jobs still expose live output paths. B’s jobs retain success and only the evaluator-reported paths.

Each guest signs the preinstalled Bash closure locally and discards its private key. Check the publisher’s separate signature on each derivation and text input by removing content-address assertions from private metadata copies. Nix must reject these copies without a trusted key and accept them with the publisher’s key alone.

The served entries retain their content addresses, which can suffice without a signature. The {bpref "named-staged-start"}[staging check] assumes stable stores, truthful metadata and trusted routes. The fixture trusts synchronous build completion. It compares only while both workers can answer. The {ref "worker-locality-checks"}[two-store check] also distinguishes equal path counts with different sizes.

# Timing a fresh Pod per request
%%%
tag := "check-pod-timing"
%%%

This opt-in experiment runs separately from the Helm scenarios. Run the following on x86-64 Linux with KVM. A cache hit reuses earlier measurements. Add `--rebuild` for fresh samples and inspect `HYDRA_POD_SAMPLE` and `HYDRA_POD_SUMMARY` in the live log.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-pod-overhead.x86_64-linux
```

One offline K3s guest with two virtual CPUs and 4 GiB of memory uses a preloaded image and one Nix daemon. A resident Python worker receives a request through a local FIFO. The other path uses `k3s kubectl create` to start a fresh bare Pod. Both invoke `nix-store` on distinct pre-instantiated Bash derivations. The daemon runs the builder on the host. The probe checks initial output absence, the build marker and the resulting bytes and store validity.

After one warm-up per path, eight serial pairs alternate which path goes first. In a run of the probe on base revision `c6d1754d`, median time from submission to receipt was 206.3 ms for the resident worker and 1541.0 ms for the fresh Pod. Within pairs, the median extra time from submission to invoking `nix-store` was 1297.8 ms. Receipt includes the client return and polling delay. Submission can overlap execution. Later Pod status checks and cleanup are outside the timing.

The comparison includes the different submission clients and excludes resident startup. It measures neither a Kubernetes Job controller nor Hydra scheduling, image pulls, cross-host transfers or starting an isolated builder. These samples give no general threshold for choosing between the two paths.
