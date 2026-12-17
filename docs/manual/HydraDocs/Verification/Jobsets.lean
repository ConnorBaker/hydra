import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Jobset triggers and remote execution" =>

# Allocating invocations across registries

{bpref "registry-invocation-ranges"}[Disjoint ranges] require a shared allocation plan and exclusive histories. A registry cannot detect conflicting plans elsewhere.

:::table +header
* * Case
  * Required observation
* * `InvocationRanges.lean` registers the same local trigger near the signed 64-bit limit at two `hydra-trigger-registry` listeners with separate SQLite files.
  * One evaluator journal accepts two fresh bindings. After inclusive exhaustion, restart and assignment reordering, exact retry retains its receipt. Changed input conflicts and new triggers remain exhausted.
* * `InvocationRanges.lean` also registers distinct project and jobset scopes under two owners. Both use one fixed admission pool and one protected evaluator running an empty producer.
  * Check each {bpref "direct-evaluation-grant-recovery"}[grant request] against its attempt, source and operation. Restart the listeners, disable gateway resolution and observe both original terminals. A writable allocator copy can reuse the first terminal for another scope with identical launch parameters. Changing the operation fails both the grant check and Start.
* * SQLite ownership and reader access
  * Reject overlap, duplicate owners and changed peer ranges. Exactly one racing owner binds the database. The scheduler can read but cannot allocate.
* * `PostgresInvocationRanges.lean` tests SQLite and PostgreSQL separately.
  * PostgreSQL rollback frees the first identifier. Two clients race for each final identifier. After PostgreSQL restart both registries reopen, page the last allocation and replay the winner.
:::

## Change the registration writer during evaluation
%%%
tag := "check-scoped-registry-handoff"
%%%

The five-guest {bpref "independent-registry-scope"}[scoped registry] check passed at `c7cad537`. The script took 48.95 s before cleanup.

```
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-scoped-registry
```

With standby replay paused, the gateway acknowledged the original POST as invocation 51. The caller ran the Lean evaluator with a blocked scripted producer. Its journal stayed open and a separate SQLite ledger held one slot. The fixture stopped the gateway and first registry listener. The standby had received WAL through the writer’s flush position but still lacked the registration.

The fixture powered off the primary and supplied its cluster identity and cutoff to the promotion service. Promotion failed until replay resumed. Before promotion the standby showed the original allocation, scope map and exact registration. The former primary rebooted without its startup marker. PostgreSQL stayed inactive even after a start request.

The replacement gateway used the second listener at the same floating RPC address. Retrying the acknowledged POST returned 51. Changing `force` returned HTTP 409. The ledger identity, held grant and open journal matched the originals, with one producer launch. Releasing the producer let evaluation complete and freed the slot. A fresh token obtained 52 with a different operation and completed evaluation. The fixture checks direct evaluation under controlled writer exclusion. It leaves the ledger host live and performs no native build.

# Browser commands and recovery
%%%
tag := "check-browser-replay"
%%%

`JobsetGateway.lean` separates {bpref "jobset-gateway-checked-reply"}[HTTP reply validation] from {bpref "typed-gateway-registration"}[durable registration].

:::table +header
* * Input or failure
  * Response or effect
* * The Perl helper test `JobsetGateway.t` supplies partial reads, untagged route errors and ambiguous receipts.
  * Require a complete HTTP 200 reply for a successful read. Accept absence only on a 404 tagged `unknown_jobset` for detail or history, or `unknown_run` for an exact run. Keep local reuse distinct from durable replay.
* * Read history after changing the configured source and selections in `JobsetGateway.lean`.
  * List the older row without an epoch. Reject a gap and a stale epoch. The exact handle returns the registered source and selections.
* * `JobsetComparison.t` compares selections from two runs.
  * Preserve name segments and output names. Distinguish an unselected output from a selection with no reported build. Compare status and derivation path only when both sides supply them.
* * `JobsetGateway.t` reads successive replies for one build.
  * Accept success without a path. The Perl helper allows `outputPath`, `reportedPath` and `publication` only on successful builds. Both paths and the destination must be nonblank strings when present. With a publication, `retained` must match the presence of `outputPath`. A reported literal alone cannot confirm retention.
* * Scripted loopback service returns the wrong project or jobset, or returns registration for an anonymous trigger.
  * Generic HTTP 500. A blank identity instead yields 400.
* * First identified request raises an error.
  * One call until explicit token retry, then HTTP 202 with the scripted replay ID. The service owns persistence.
* * In-memory registry changes a fresh binding or any fresh or replayed force bytes, including whitespace.
  * No recovery callback. A racing replay keeps the earlier binding.
* * Lose success or raise after saving the run. Retry with an empty jobset configuration.
  * Recover the run and reject changed force. Recovery receives the same receipt twice after reply loss, once after the exception, despite returning false.
:::

The callback check covers one process and establishes no scheduling progress.

`NamedQueueGateway.py` sends HTTP restart requests after deleting the open parent journal. It checks the prior report and hold, rejects stale and conflicting requests and admits a fresh evaluation on a preconfigured alternate journal. The selected artifact is built anew. Exact retry after gateway replacement returns the original child. The Perl restart test checks form submission and redirects against a scripted gateway.

## Follow a form through the local launcher

:::table +header
* * Linux guest scenario
  * Observation
* * `jobset-gateway` sends a Perl form to the packaged {bpref "jobset-web-gateway"}[Lean gateway].
  * While native Iets waits, the selected build succeeds and its output has the expected bytes. Closing evaluation preserves the run ID. A second jobset produces its own artifact.
* * Follow the run and build links, then trigger the second jobset again.
  * Compare the rendered step kinds and subjects in order with the reported activities. A fresh local build must show a closed build step for its derivation with no reported step outcome. History must link both runs. The original run and build links must still return the same JSON data.
* * Compare the two runs with the newer one as the base.
  * Preserve the chosen order. Report the same selection and derivation path. Link to both runs and both builds.
* * `local-hydra` runs the {ref "local-hydra-deployment"}[bundle] with warm binaries from pinned Lean.
  * Independent gRPC health probes reach the standalone evaluator and bundled evaluator and worker. The form produces an Iets report and a managed local Nix build.
* * The same guest runs `hydra-local-direct` on `examples/local/deployment.json`.
  * The `local/hello` form yields a derivation and greeting checked against the local daemon. The {bpref "direct-jobset-profile"}[direct profile] must reject both the service configuration and a misspelled `remote` key before announcing the UI or creating either database.
* * Competing launcher, shutdown and restart
  * The second launcher cannot acquire the directory. Shutdown empties the service cgroup and closes ports. Replay recovers worker and artifact path with one evaluation attempt and one worker execution.
* * Ordinary worker, fresh ledger, web launcher killed
  * Artifact and successful UI result coexist with a consumed hold. Cleanup stops remaining groups and closes four ports. The hold stays charged.
:::

The first guest uses neither PostgreSQL nor a legacy evaluator. Apple Silicon Darwin coverage stops at evaluation of stock app and package attributes.

## Select a remote builder

Both three-guest fixtures check selected bytes and absence from other stores.

:::table +header
* * Configuration
  * Observation
* * `stock-nix-distribution` runs the packaged launcher, Perl site and gateway together. Native gRPC reaches separate Iets and managed worker guests. Controller and worker share one fixed PostgreSQL authority.
  * Explicit signed HTTP transfer stages the derivation closure in a cold worker store. The form selects the configured worker. A separate stock Nix import rejects its signature until explicit trust.
* * `jobset-distribution` uses the pinned Nix gRPC store adapter without SSH. Two one-slot workers trust a fixture signing key.
  * Each receives a different derivation during gated evaluation. RPC logs show uploads and builds. Both outputs and dependencies are readable. The UI retains both under one run after evaluation closes.
:::

The stock run passed with incrementally built pinned Lean binaries, a preconfigured worker profile and application closures without the optional store plugin.

## Recover delivery between stock Nix guests
%%%
tag := "stock-delivery-checks"
%%%

Run `nix build -L --no-link .#checks.x86_64-linux.stock-nix-delivery` to repeat the browser build and compare transfers of its selected output. The worker sends the same artifact to two isolated controller stores. One uses signed HTTP. The other pushes over a test-only link to an untrusted stock Nix daemon on the controller.

The worker first cuts each inter-host stream. The controller checks the received prefix, 106 of 144 NAR bytes on the direct lane and 76 of 152 compressed archive bytes on the HTTP lane. A separate trial receives each complete body and cuts local delivery at the same prefix. The failed deliveries leave no valid root. A trial with an untrusted HTTP cache signature forwards zero archive bytes. Each retry completes. Both independently retained closures survive collection after the worker shuts down, and each receiving root can be released separately.

## Recover a remote start or an unread result

:::table +header
* * Interruption or conflict
  * Observation
* * `evaluator-start` on two guests, independent protobuf caller
  * Read the first report while Iets waits. Recover the sealed page after worker restart. Exact retries launch one child. A changed profile fails and a fresh attempt launches separately.
* * Attributed Start across restart
  * Start echoes the token. The sealed page and exact retry preserve its binding. Changed or missing tokens fail.
* * Native probe drops begin after SQLite commit.
  * `UNAVAILABLE`, then the original open attempt with an empty journal on retry.
* * `remote-jobset-gateway` on three guests, configured profile over native Lean gRPC, realization through the Nix gRPC store
  * A browser trigger yields `ci.job^debug` in the worker store before evaluation closes. Replay after gateway restart retains one run and launch.
* * Native probe kills the gateway during assignment.
  * Evaluation continues. The replacement recovers run and evaluation success with guarded realizations pending.
* * Another SQLite gateway reuses the numeric attempt for a different operation on the same profile.
  * Binding mismatch leaves evaluation pending without builds or another evaluator launch.
* * Drop a successful Nix gRPC build reply for a distinct output.
  * The artifact exists at the worker. Realization stays pending across evaluation seal, restart and exact replay.
:::

The {bpref "web-native-worker-realization"}[native worker route] can recover an exact retained result. A native probe recovered definitive refusal with no eligible worker. The tests use selected stores, fixture signing trust and isolated plaintext gRPC. General {bpref "jobset-gateway-transport-refinement"}[gateway correspondence] and evaluator journal authority replacement remain open.

## Check admission across gateways and shards

:::table +header
* * Admission boundary
  * Failure and required observation
* * Linux {bpref "shared-gateway-evaluation"}[gateway quota], separate processes and one gated native evaluator
  * Another gateway registers while the only slot is held. Replacement sees the hold. Reconciliation admits the waiter after exit, with one launch per run. Reject quota changes on the used registry.
* * Lost grant and Start replies
  * Read a report before exit. Reject a foreign terminal. Settling the superseded attempt leaves its successor charged.
* * {bpref "named-capacity-evaluator-dispatch"}[Named evaluator], fresh attempt and independent callers
  * Both CPU and shared charges survive lost replies. Changed descriptor demand blocks launch and settlement. One launch reports before exit. Seal without quiescence retains both charges. Exact release admits the waiter with its own CPU charge.
* * Packaged {bpref "headless-named-evaluation-consumer"}[headless scheduler]
  * An unreachable evaluator consumes one scan entry. Another CLI starts the next evaluation and reads a positive report before exit. Later passes replay Start and ignore the realization.
* * Headless release failure
  * Seal retains capacity until trusted direct exit. Failed release preserves success and hold. The next scan releases only the recovered terminal grant’s allocation.
* * {bpref "shared-shard-evaluator-admission"}[Shard quota], two provisioned native endpoints and retained jobsets sharing one slot
  * Kill the gateway between exact release and child settlement. Replacement resumes both parents with one launch and charged slot per handoff. Substituting successor source bytes in a separate grant test releases neither hold.
:::

Four evaluation-pool cases passed on pinned PostgreSQL 17 without evaluator processes.

* Concurrent compatible gateways provision one policy. Ordinary and pooled startup select one mode. Failed bootstrap rolls back both policies and pool schema. Existing trigger history blocks quota activation.
* After loss of a committed grant reply, a fresh adapter recovers attempt, journal authority and operation. The rival still waits for the only slot.
* Startup rejects changed journal roster, capacity, producer policy or writer scope.
* Closing the PostgreSQL gate prevents an open adapter from reading the grant or retrying Start through the old writer.

## Validate the producer binding and stage the input

:::table +header
* * Fixture
  * Binding and effect
* * `ManagedEvalJobs.lean` substitutes scripts for systemd and both providers. {bpref "detached-managed-evaluator-capture"}[Detached helpers] write SQLite.
  * The managed `nix-eval-jobs` script evaluates with stock Nix. Check job name and signed derivation cache entry. Changing default Iets preserves admission without relaunch. Changing provider or arguments conflicts.
* * Fresh Iets attempt with the same script
  * {bpref "managed-provider-arguments"}[Arguments] include `eval-jobs`. The journal separates exit 23 from the scripted manager join.
* * `JobsetRecovery.lean`
  * A 31-byte operation token leaves the scope empty. A valid registration can reuse the trigger.
* * `TriggerRegistryGateway.py` in `evaluator-comparison`, offline execution endpoints
  * Switching managed `nix-eval-jobs` to Iets, then changing only input NAR size, affects only fresh triggers. Replay preserves executable and binding. Synthetic metadata exercises no closure verification.
* * `StagedInput.lean`, protected SQLite, direct and managed profiles for both providers, detached capture without systemd
  * Missing, duplicate or unrelated routes and changed source identities fail before admission. A detached replay under a wrong or omitted journal identity fails before creating a handoff.
* * Missing transfer tools after admission
  * Seal a generic staging diagnostic with no reports. Changing only the cache route recovers that attempt. Changed operation or input identity conflicts.
* * Warm private daemon on Linux
  * Check the same input against two file caches. Withhold the referenced payload archive in one cache after verifying it. Stage from the intact cache before each fresh Start against the incomplete one. All four profile combinations reject before launching a producer, even with both paths registered. Exact replay with the healthy route recovers the refusal. The sandbox supplies immutable files for local verification. This test covers cache availability and binding only.
:::

## Keep the evaluator charged until its descendants exit

{bpref "managed-evaluator-execution-boundary"}[Settlement] requires positive evidence for all charged processes. In a Linux memory-restart probe with pinned Iets, killing the collector left inherited stderr open and the slot charged until worker exit. Separate streams reproduced premature release with Iets still live.

:::table +header
* * Interruption
  * Observation
* * Quota wrapper exits with a known error. An owned descendant waits on separate streams.
  * The gateway reports the exact failure and the next trigger waits.
* * `managed-iets-evaluator` VM, {bpref "managed-local-evaluator-join"}[managed local execution] through the web gateway
  * A daemon derivation is readable while Iets holds the only slot. Killing the launcher leaves Iets blocked on separate streams in the same cgroup. Recording launcher exit permits no admission until the group drains.
* * Lose the manager reply after complete delivery.
  * Logical terminal and physical hold both persist.
* * Drop one of two valid reports.
  * Prefix stays open and charged despite recorded exit.
* * Ordinary gateway mode
  * Managed registry refuses it. A fresh registry retains the prior binding under ordinary mode.
* * Replace the gRPC process during {bpref "detached-managed-evaluator-capture"}[detached capture].
  * Death before submission leaves no begin. After commit, death and blocked acknowledgement leave capture alive. Replacement reads the prefix while owner and Iets run. Further replacement replays completion with one producer launch.
* * Standalone native Start
  * With a 40,000-byte argument, Start returns `admitted` and retry returns `existing`. A journal read confirms the exact source and a completed terminal with no reports.
:::

## Match the evaluator recording to the forecast
%%%
tag := "managed-iets-recording-check"
%%%

At `283bb597c`, `checks.x86_64-linux.managed-iets-evaluator` passed. While the fixture withheld the committed begin reply, the guest saved the attempt and exact source bytes from the sole SQLite row. All three reads of the live {bpref "managed-evaluation-sample-source"}[start marker] matched that source. The row still matched when the recording appeared. The command exit receipt and joined failure seal carried the same bytes. The full script took 86.64 seconds and cleanup finished at 87.68 seconds.

At `43e26acc6`, the extended check passed on x86-64 Linux. It audited 24 CPU increments totaling 175,964 microseconds across listener replacement, and rejected a changed epoch, missing observations or samples and a changed source. The audit subtest took 45.18 seconds. The full script took 162.90 seconds and cleanup finished at 163.45 seconds.

The VM enables the {bpref "managed-evaluation-phase-observer"}[observer] on a provisioned journal. The fixture makes pinned Iets wait before and after a burst of hashing. The launcher starts a detached descendant.

The extended check retains the boot ID and the device and inode reported by `stat` with the command’s meter binding. While the first report is already streaming and the grant remains charged, save the marker and binding before killing the listener. Require the recording still to be absent. The manager wrapper reads `usage_usec` from a separate file descriptor under the command directory, timestamps the read on the monotonic clock and compares the open directory with the path. Check the initial attachment and all 50 surrounding observations against the command unit, invocation, path and epoch.

After checking the forecast, `ManagedIetsUsage.lean` attaches through the real manager without adding to the wrapper log. It runs the {bpref "managed-cpu-series"}[per-reading audit] against the three retained files and the original journal source. The interval bounds come from the recording, so this checks its measured prefix. Usage outside the prefix remains unknown.

:::table +header
* * Measurement
  * Required result
* * Before submission and during withheld committed begin reply
  * No launch marker, meter reads or recording.
* * Replace the API and replay after one open-journal report.
  * Launcher and Iets remain in the command cgroup. One recording matches journal authority, attempt, command nonce, systemd invocation and cgroup.
* * 24 intervals
  * The 25 retained endpoints reproduce all durations and CPU deltas, positive charged memory and unknown runnable demand. Independent `cpu.stat` reads bracket each endpoint.
* * Listener replacement during streaming
  * A full pair of observations precedes the kill and a later pair follows restart and the burst. The capture PID, command invocation, meter epoch and original charged grant must agree at the checks.
* * Substitute the capture owner’s epoch into one command observation. Omit an observation, a pair or a retained sample. Change the supplied source.
  * Each change must withhold the audited total. Neither the recording nor the original measurement log changes.
* * Sum of interval CPU times
  * It covers the observed post-restart increase (at least 10 ms) and is bounded by the total CPU increase measured across the sampling window.
* * `sampleLimit` while charged
  * Sampling stops with initial offset retained. Replay after join preserves every byte.
* * `hydra-phase-forecast` for one proposed evaluation during the hold
  * Check execution identity and add both offsets, grid origin to post-spawn marker and marker to first reading. That reading lies one microsecond inside a slot.
* * Exclude both partial edges and omit one interior memory baseline.
  * 99 full CPU slots each take the largest overlapping rounded-up interval average. Memory covers 98 slots. CPU remains available at the gap.
* * Omit the longest interval’s CPU increment in a separate copy with the same citation and execution.
  * Listing both files makes {bpref "recording-selection"}[selection] ambiguous. With the copy alone, exactly the overlapping CPU slots disappear. Memory charges stay unchanged.
* * Replace the missing increment with zero in the same copy.
  * Fully contained slots now carry zero CPU. Boundary slots still include the rates of other overlapping intervals.
* * Change historical occurrence, workload key or reference event independently.
  * No usable forecast. Projection leaves the recording unchanged.
:::

The {bpref "managed-evaluation-phase-replay"}[observer] checks the original recording before publication. The citation identifies an occurrence under the history owner’s conventions. It does not authenticate the file’s contents. The test changes the copy between reads and leaves the producer’s file untouched.

The projection assumes hypothetical limits and zero held loads outside the memory gap. It exercises neither automatic history selection nor a later grant. {bpref "managed-evaluation-phase-attachment"}[General attribution] and {bpref "recording-forecast-correspondence"}[future demand correspondence] remain open. Samples establish neither producer restart continuity nor physical release.

## Reading two retained outputs of one native job
%%%
tag := "native-joint-history-check"
%%%

At `682e5c068`, `checks.x86_64-linux.lean-laws.tests.retained-publication` passed with the packaged web gateway, native evaluator and worker. In `NativeWorkerGateway.py --published` a scripted report named one derivation with unknown paths for `out` and `dev`. The fixture matched each result to its own winning dispatch and checked both outputs at one receiving store. A fresh gateway’s {bpref "native-joint-history"}[historical read] returned the exact paths in the requested order, `dev` then `out`. The trace showed both roots together in recursive `path-info` calls before and after `store verify`.

The fixture failed only the combined query, removed a dependency of `dev`, substituted the dispatch binding of `out` into the `dev` receipt and removed the indirect root of `dev` in separate checks. Each read withheld both paths and kept both successful outcomes. After the fixture restored the receipt, both paths were visible again. The original receipts and two launch claims survived the checks. Reads caused no additional worker builds.

## Publishing a managed evaluator’s selection before the journal seals
%%%
tag := "managed-publication-checks"
%%%

`nix build -L --no-link .#checks.x86_64-linux.managed-iets-evaluator` runs `NativeWorkerGateway.py --managed-published`. Managed Iets instantiates through the guest daemon and waits after reporting. The separate `--published` regression scripts its report.

Iets and the direct worker share a store. The receiving store trusts the worker key and uses a separate physical root with the same logical `/nix/store`. Submit the packaged Perl form and retain its trigger token and the run identity reported after redirect. Match that invocation to the evaluation grant and managed launch, the selected report, the realization grant and the claimed worker launch. Interrupt the gateway three times on one guest, preserving the SQLite histories.

:::table +header
* * Interruption or action
  * Required observation
* * Keep the worker proxy closed. Kill the gateway after the first citation and grant commit. Open the proxy and restart the gateway.
  * At interruption, the operation and profile match the open journal. No worker launch or output exists. The replacement uses the same citation and grant to build the reported derivation’s `out`.
* * Withhold the worker’s reply after it records success. Kill the gateway before publication. Stop the worker but keep its store available.
  * The receiving store initially lacks the output and its dependency. The replacement {bpref "native-retained-publication"}[publishes the closure] and records the retention reference.
* * Kill the gateway after publication commits but before querying status. Delete the source output, then restart the gateway.
  * While Iets waits, the reopened UI displays the retained path on the exact run page. The publication record and retention reference match the run’s winning worker result. NAR hashes, sizes and references match the original closure. Both files are readable.
* * Release Iets and replay the trigger after success.
  * The same run seals with one producer launch and one worker `nix build`. The direct slot stays charged.
* * Remove the destination GC root.
  * A fresh gateway reports success with `retained` false and the reopened UI hides the path. Output bytes remain readable. The success receipt and publication reference persist.
:::

The reserved SQLite {bpref "reserved-selection-publication"}[selection check] also runs in `lean-laws`. It publishes two registered jobs with the same store path through separate grants. Removing either root independently leaves the other output verifiable in isolation. The HTTP view preserves both success decisions and withholds both current paths. The fixture also rejects a foreign grant, a changed citation, an incomplete selection and a mismatched destination.

## Replace an evaluator after journal loss

`lean-laws` runs headless scheduler and evaluator processes over loopback. A scripted producer reports one job and waits. The fixture checkpoints that report and then either preserves the old journal or stops the producer and removes its journal. Two capacity settings test refusal and acceptance of a replacement. With spare capacity an explicitly chosen successor emits its own reports, seals and releases its charge. The lost predecessor stays charged, and its prior materialization remains bound to the original report. Exact retry recovers the grant. Browser ingress, automatic reassignment and reconstruction of missing reports remain separate obligations.

A separate pair keeps both producers alive. The scheduler reaches a closed port for the original journal. Same-journal replacement fails. An explicit `nextAt` reserves a successor on a distinct protected journal with spare capacity. The next scheduler sweep starts it. Both attempts hold two CPU units each. The predecessor finishes while its route is unavailable. Both holds persist.

Restore the route before letting the successor finish. The old success must leave the request pending under the successor. With `trustDirectSuccess` enabled for the original route, only the original hold clears. With it disabled, both remain. The successor route trusts success in both cases. Its own completion decides the request and clears its hold. These direct producers run one foreground shell with no delegated work.

Replay the replacement and check both grant descriptors. Distinct final derivations make mistaken attribution visible. The original child, citation and copied first report must survive unchanged. The {bpref "sqlite-report-admission"}[report checkpoint] must stay open at ordinal one. Neither producer’s last report may register another child. Both cases use the headless scheduler without browser ingress. The predecessor host and journal survive throughout.

## Recover a registration without another submission

:::table +header
* * Scenario
  * Observation
* * `remote-jobset-gateway` reads a sealed journal with a genuine Iets report followed by a contradiction at the same name.
  * The earlier output succeeds and accounting fails. Restart and replay preserve both with one Nix build. Gated loopback also exposes the contradiction during realization and checks final bytes.
* * Register beyond page one with evaluator down. Restart with a changed profile for future runs.
  * On evaluator return, {bpref "remote-jobset-registration-recovery"}[periodic recovery] uses the retained binding without resubmission. Output appears during evaluation. One producer launches per accepted run.
* * `lean-laws`, two SQLite scopes, four busy coordinations
  * After the four leave, the deferred receipt enters with original trigger and attempt before the busy scope refills from its next page. The earlier sweep let the busy scope refill first. The busy scope resumes and exact replay preserves binding.
:::

*Registry checks.* Focused `lean-laws` runs passed with pinned SQL tools without VMs.

* Separate Lean processes recover SQLite trigger, attempt, source binding, report and seal. A registration inserted between pages appears later in order.
* Two Linux clients of one isolated PostgreSQL writer check exact concurrent replay, changed-request collision, distinct allocations, scoped inventory and latest selection, and replay after exhaustion.
* Both backends return ordered pages exclusive of the cursor within scope, including zero limit and empty tail.

:::table +header
* * Listener failure
  * Required observation
* * Two {bpref "native-trigger-registry"}[native listeners] race a binary trigger against shared SQLite, then one PostgreSQL writer. Kill one after another commit before reply.
  * The survivor accepts a fresh trigger in the same scope before retry. Replay returns the original request, binding and attempt. The fresh run remains latest. Check exact receipts in ordered one-entry pages and unordered inventory. Reject changed submissions, foreign authority, oversized request and extra unary frame.
* * {bpref "web-native-trigger-registration"}[HTTP gateway] registers through two listeners with evaluator unavailable. Remove one, then both.
  * The second replays the receipt. With both down fresh registration fails.
* * Restore one and replace the gateway.
  * Recovery starts the original evaluation without resubmission. Retry preserves receipt and a fresh trigger takes the next invocation.
* * Copied database or changed evaluator quota
  * Startup refuses the listener or configuration. A separate open SQLite handle rejects reads and writes after file substitution at the same path.
:::

## Follow the same receipt through a proxy

Both proxy fixtures keep one PostgreSQL writer available. A replacement observes the committed binding before the original listener fails and the same client channel retries.

:::table +header
* * Ingress
  * Fault and observation
* * `native-ingress-recovery`, three guests, Nixpkgs HAProxy over HTTP/2
  * Pause the first SQL client after commit before reply and kill its listener. The original address returns the exact receipt. Check changed submission, separate bindings across scopes and refusal of a foreign authority.
* * `envoy-ingress-recovery`, four guests separating Envoy, PostgreSQL and the two listeners
  * Crash the preferred guest after commit before reply. The lower-priority replacement replays the exact binding. Losing its process yields `UNAVAILABLE`. Restart restores health and binding.
* * Stop Envoy.
  * Ingress fails while direct replacement reads still work. Proxy restart restores the receipt.
:::

HAProxy passed in KVM and nspawn with incrementally built pinned Lean listeners. The container command requires a Linux builder with `uid-range`.

```
nix build --no-link .#checks.x86_64-linux.native-ingress-recovery-container
```

Distinct systemd unit names matter in nspawn. With identical names the all-member signal killed both listeners and HAProxy reported unavailability.

Envoy uses plaintext [HTTP/2](https://www.envoyproxy.io/docs/envoy/v1.40.2/api-v3/extensions/upstreams/http/v3/http_protocol_options.proto) on both hops and active [gRPC health checks](https://www.envoyproxy.io/docs/envoy/v1.40.2/api-v3/config/core/v3/health_check.proto). A reply once preceded the preferred commit marker. To establish attribution the fixture checks the upstream log for a preferred lookup with both healthy, pauses the replacement, rechecks the preferred listener and submits. Only after the marker does the replacement resume and independently read the receipt.

## Replace a listener behind Kubernetes ingress

Both two-guest runs passed on pinned K3s with preloaded images.

:::table +header
* * Fixture
  * Observation
* * `kubernetes-ingress-recovery`, packaged registry, PostgreSQL writer and client on the other guest
  * The replacement pod reads the committed receipt before deletion of the first pod loses its pending reply. With only the replacement ready, a new call through the original NodePort returns identical bytes. Check exact replay, changed input, scope isolation and foreign authority refusal.
* * Opt-in `kubernetes-gateway-api`, Envoy Gateway 1.10.1 and incrementally built pinned Lean SQLite registry
  * An independent protobuf client registers and replays through the controller-created Envoy service. Unlisted methods fail.
* * Remove `Lookup` and wait for reconciliation.
  * `Lookup` returns `UNIMPLEMENTED` while `Register` still replays.
:::

The NodePort fixture requires a named ready node, default service account, imported pause and registry images and space for blobs and unpacked layers. Control plane and writer stay reachable. Nix preloads controller and Envoy images for the [Envoy Gateway installation](https://gateway.envoyproxy.io/docs/install/install-yaml/). The controller programs `GatewayClass`, `Gateway` and [`GRPCRoute`](https://kubernetes.io/docs/concepts/services-networking/gateway/#grpcroute) to the ClusterIP service.

A separate probe reads a recovery page and inventory above 4 MiB. Inventory above its configured limit fails while bounded pages remain readable. Two frames for a unary reply yield no observation.

# Running a local scheduled jobset
%%%
tag := "local-scheduled-checks"
%%%

:::table +header
* * Focused check
  * Observation
* * Linux {ref "local-scheduled-comparison"}[scheduled greeting], inline planner, shared daemon and two direct evaluator profiles
  * Distinct invocations share derivation and output paths. Each selection retires one launch claim and releases all holds. Restart and replay preserve histories. A claim cannot establish a Nix rebuild.
* * Two-service initializer, pinned templates and `--provision-journal` without bundle execution
  * One journal per service. Each serves both jobsets in the configuration. Launcher configuration checks run before launch.
* * `lean-local-test.py` substitutes health probes and also starts a real child.
  * Exercise reversed file order and mismatched authorities and routes. Losing evaluator one during the second health check stops both children before site startup. The package check also observes an exited child twice before reaping and verifies actual process-group signaling for one group leader on Linux.
* * Both {ref "local-planner-deployment"}[supervised planners], evaluator and worker unreachable
  * Pausing before submission permits registration but no grant by deadline. Resume allows admission. Removing the queue’s planner endpoint after validation permits inline admission during the pause. Role files must stay private and stable.
:::

The opt-in `local-scheduled-hydra` VM runs the {ref "local-hydra-deployment"}[launcher], named queue, managed Iets and managed Nix worker on one guest without the selected output.

:::table +header
* * Intervention
  * Required result
* * Mismatch planner port.
  * Fail before registry, ledger or journal creation.
* * Match endpoints, pause HiGHS and submit the Perl form.
  * Planning timeout, one registration and no grants.
* * Resume HiGHS while Iets waits on a pipe.
  * Logged remote choice of one offer, derivation matching the first report, expected bytes, worker join and released worker slot. Evaluation stays charged until pipe release and seal.
* * Kill `execute-realizations` after success. Restart with the reference planner and replay.
  * Bundle fails and stops. Restart preserves one run, sealed attempt, worker receipt and released grants.
* * Kill the planner and restart inline.
  * Bundle stops again. Run and settlement survive. Both planner switches follow settlement.
:::

At `a8ba10310` the VM script passed in 66.59 s (67.19 s through cleanup). {bpref "scheduled-route-observation"}[Route checks] default to off. The checkout example discloses the scheduler’s roster, enables gateway checks and lets the worker answer. After the scheduled greeting settled, one `/machines` JSON read showed claimant `19`, one evaluator profile and both pool slots free. A separate read returned `answered` for `19` at 50.92 s elapsed. This checks a route reply without measuring host load or testing the Machine status HTML.

The example took 13.54 s and the restart check took 14.34 s. Before and after restart the same build link returned identical JSON and showed claimant `19` in HTML. The VM checked the route only before restart.

At `89b3f556c` the VM script passed in 101.66 s (102.20 s through cleanup). In the HiGHS greeting example, `/status?history=1` JSON matched both released grants by request, generation, operation, claimant and assignment. Exactly one row carried a {bpref "scheduled-proposal-view"}[proposal]. Its batch token, position one, operation and claimant agreed with the HTML scheduling cell. After restarting the example without submitting work, the JSON still showed both successful rows and the same grants. Neither row carried a proposal.

## Restart before evaluator dispatch
%%%
tag := "alpine-scheduled-replay"
%%%

At `9a08c8d9`, a fresh account (UID 2142) ran the {ref "local-scheduled-comparison"}[scheduled greeting] in Alpine 3.22.2 x86-64 userspace on a NixOS host kernel. Only loopback was available. An empty home and private Nix state had no host daemon socket. The account ran a trusted Nix 2.35.6 daemon with sandboxing and substitution off. The test registered the pinned input and application closures before launch. This covers neither installation from scratch nor native Darwin execution.

At `17092426`, QEMU booted the same Alpine minirootfs with a fixture init and Nixpkgs Linux 6.18.66. A per-boot nonce and a boot ID distinct from the host identified the guest. It had two CPUs, 3 GiB of RAM, `vm.overcommit_memory=1`, loopback only and the same fresh-account and offline store setup. The seed excluded the greeting. The restart below preserved the accepted Iets binding. The fresh trigger used `nix-eval-jobs` and matched both the derivation and output paths. This tests a separate kernel boot. An installed Alpine system with its distribution kernel and services remains untested.

A separately booted NixOS guest repeated the test at the same revision with an empty home for UID 2142. The system Nix 2.35.6 daemon reported the account as untrusted. Sandboxing was enabled and substitution disabled. The store contained the pinned inputs and applications but lacked the greeting. Both providers matched the Alpine derivation, output and greeting bytes. The account owned the scheduler and jobset state. This example uses Nix’s built-in `buildenv` builder.

Start in a fresh checkout with access to a Nix daemon. Keep both profiles and their report selection rules from the first launch. The ledger pins those rules. Copy the configuration so the gateway can change independently.

```
umask 077
mkdir -p .lake/tmp _out/comparison-config
export TMPDIR="$PWD/.lake/tmp"
config=$(nix build --no-link --print-out-paths .#hydra-evaluator-comparison)
cp -L "$config"/*.json _out/comparison-config/
chmod u+w _out/comparison-config/*.json
nix run .#hydra -- ./examples/evaluator-comparison/scheduled.json
```

1. Pause the bundle’s `hydra-scheduler execute-evaluations` child with `SIGSTOP`. Submit [compare/iets](http://127.0.0.1:3002/jobset/compare/iets) and save the form’s `triggerId`. After HTTP 303, confirm one registration and no evaluator attempt. Stop the bundle.
2. In `_out/comparison-config/scheduled-gateway.json`, copy just `profile` and `nixEvalJobs` from the `nix-eval-jobs` entry in `remote.profiles` to the `iets` entry. Repeat only the `nix run` command. Resubmit the saved form at the same URL, wait for success, then submit a fresh form there.
3. Compare each stored producer binding and operation with its evaluator journal source. Replay preserved run 1 and Iets. Run 2 used `nix-eval-jobs`. Both sealed one report, released both grants and returned the same output path with the expected `greeting.txt` bytes. The second run could reuse the first output.

# Placing evaluations and builds independently
%%%
tag := "named-competition-check"
%%%

The Linux {ref "evaluator-comparison-check"}[evaluator comparison] runs `NamedQueueCompetition.py` with four fresh HTTP triggers per provider. Two protected journals serve one profile. Each evaluator and each of two workers has a separate one-unit limit. Pauses between scheduler commands keep selected grants charged.

:::table +header
* * Competing work
  * Inline placement and attribution
* * First evaluation holds claimant 7.
  * Second takes 8. Each worker wins one build regardless of report order. Replay after settlement keeps the second journal.
* * Both final evaluations use 7. Third build holds 19.
  * Fourth build uses 20.
* * Every grant
  * Match proposal and charge, journal operation and profile to registration, and report to build offers. The other journal has no attempt for that run.
* * Stop worker 20 with 19 still running.
  * Latest JSON initially names the successful worker and path. Evaluator path and success remain visible while worker attribution and observed path disappear. Replay preserves eight grants and four launch records.
:::

Loopback services share one private store per provider. The fixture provisions derivations and trusts direct success for closed commands. Warm results can satisfy later launches. Coverage excludes the Perl form, sustained load and cross-host transfers.
