import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Jobset triggers and remote execution" =>

# Allocating invocations across registries

`InvocationRanges.lean` starts two `hydra-trigger-registry` listeners backed by separate SQLite files. Each registers the same local trigger near the signed 64-bit limit. The driver presents both allocated attempts to one evaluator journal and requires two distinct fresh bindings. It exhausts the inclusive {bpref "registry-invocation-ranges"}[ranges] and restarts the listeners. Reordering the assignment must preserve the original receipt. Changed input must still conflict and a new trigger must remain exhausted.

The SQLite checks reject overlapping intervals, duplicate owners and a changed peer range. Exactly one of two owners racing to bind one database may succeed. The scheduler reader must see the registration without gaining permission to allocate.

`PostgresInvocationRanges.lean` exercises the SQLite and PostgreSQL adapters separately. An aborted PostgreSQL reservation must leave the first identifier available. Two clients compete for each final identifier. After a PostgreSQL restart, the checks reopen both registries, recover the last allocation by page and retry the winning trigger. The tests require one shared allocation plan and exclusive histories. A registry cannot detect another installation using a conflicting plan.

# Browser commands and recovery
%%%
tag := "check-browser-replay"
%%%

`JobsetGateway.lean` tests {bpref "jobset-gateway-checked-reply"}[reply validation] over loopback HTTP with a scripted service. The adapter must return a generic HTTP 500 for a detail with the wrong project or jobset and for a registration reply to a trigger without an identity. A blank identity must yield HTTP 400. The service also raises an error on the first identified trigger. The adapter must make only one call until the client retries the token, then return HTTP 202 with the scripted replay ID. This leaves durable registration to the service.

The same test calls the {bpref "typed-gateway-registration"}[durable gateway] directly with an in-memory registry. Fresh acceptance with a different binding and fresh or replayed replies with different force bytes must leave recovery untouched. This includes whitespace changes that preserve the decoded flag. A racing replay must retain the earlier binding.

The caller then discards a successful reply or the registry raises an exception after saving the run. Retrying through a gateway with an empty jobset configuration must recover the same run and reject a changed force flag. Recovery gets the same receipt twice in the first case and once in the second, even though it returns false. This checks callback delivery within one process. It establishes no scheduling progress.

## Follow a form through the local launcher

The packaged `jobset-gateway` VM passes a browser trigger through the Perl UI to the {bpref "jobset-web-gateway"}[Lean gateway]. With native Iets held at an evaluation gate, the UI reports the named output's successful local build. The same run ID remains visible after evaluation closes. A second configured jobset gets its own run and artifact. The guest uses a local Nix daemon and neither a legacy evaluator nor PostgreSQL.

The `local-hydra` VM runs the {ref "local-hydra-deployment"}[multi-service launcher] with warm binaries compiled by the pinned Lean toolchain. An independent probe checks the standalone evaluator and the bundled evaluator and worker through standard gRPC health calls. A trigger from the Perl form produces a real Iets report and a managed local Nix build.

A second launcher cannot acquire the same state directory. Stopping the bundle empties its service cgroup and closes its listening ports. Restarting and submitting the same trigger recovers the original worker and artifact path with one evaluator attempt and one worker execution.

The same fixture opts into an ordinary worker with a fresh ledger. It checks the realized artifact and successful browser result while one consumed hold remains recorded. Killing only the web launcher forces the bundle to clean up the remaining service groups and close all four ports. The hold remains charged. The stock app and package attributes evaluate for Apple Silicon Darwin, with runtime checks on Linux.

## Select a remote builder

The `stock-nix-distribution` fixture starts the packaged local launcher with the gateway and Perl site on one guest. The gateway uses native gRPC to reach the standalone Iets evaluator and managed Nix worker on separate guests. It uses one fixed PostgreSQL authority for the worker and controller. The test stages the evaluator's signed derivation closure in the worker's initially cold store over HTTP, submits the Perl form, and verifies the selected bytes and worker identity.

The other local stores lack that output at completion. A separate stock Nix import then rejects the worker's untrusted output signature and succeeds after explicit trust configuration. The ordinary application closures use stock Nix and omit the optional gRPC store plugin. The three-guest run passed with native binaries built incrementally using the pinned Lean toolchain, a preconfigured worker profile, and explicit store transfers.

The three-guest `jobset-distribution` run used the pinned Nix gRPC store adapter without SSH. While evaluation is gated, each of two one-slot workers receives a distinct derivation. The workers' RPC logs show store uploads and build requests. The test reads both selected outputs and their dependencies, confirms each output is absent from the other stores, and checks that the UI keeps the outputs associated with the same run when evaluation closes. The workers trust a fixture signing key.

## Recover a remote start or an unread result

In the two-guest `evaluator-start` run, an independent protobuf client reads the first report while Iets waits, then recovers the exact sealed page after a worker restart. The launch log records one child across exact retries. A changed profile is refused and a fresh attempt launches its own child.

For an attributed attempt, the client checks the token echoed by Start and the binding exposed in the sealed page. A changed or omitted token is refused, and the exact request recovers the same binding across restart. A separate native gRPC probe drops the begin result after the SQLite binding commits. The caller sees `UNAVAILABLE`, and an exact retry returns the original open attempt with an empty journal.

The three-guest `remote-jobset-gateway` check starts a configured evaluator profile from a browser trigger over native Lean gRPC. The gateway reads report pages and orders realization over the Nix gRPC store adapter. It observes `ci.job^debug` in the worker store before the evaluator closes.

After the gateway restarts, retrying the same browser trigger returns the same durable run and the launch log still contains one entry. A separate native probe kills the gateway during assigned work. The remote evaluator continues and the replacement recovers the run and successful evaluation while the guarded realizations remain pending.

An independent SQLite gateway in the same test receives the same numeric attempt for a distinct operation targeting the same worker profile. The gateway sees a binding mismatch, reports a pending evaluation with no builds, and causes no additional evaluator launch. The fixture uses selected evaluator and worker stores, fixture signing trust, and plaintext gRPC on an isolated network.

Its direct realization route can leave work pending after a lost build result. The {bpref "web-native-worker-realization"}[separate native worker route] can recover an exact retained result. General {bpref "jobset-gateway-transport-refinement"}[gateway correspondence] and replacement of the evaluator journal authority remain open.

A further run builds a distinct output and discards the successful Nix gRPC build reply. The fixture reads the artifact directly at the worker and observes that realization stays pending through evaluation seal, gateway restart, and exact trigger replay. A focused native probe separately recovers a definitive refusal when the configured pool has no eligible worker.

## Check admission across gateways and shards

The Linux {bpref "shared-gateway-evaluation"}[evaluation quota] case runs separate gateway processes, a native gRPC evaluator, and a gated report-producing fixture. One gateway holds the only slot while a second registers another run. A replacement observes the same hold, and periodic reconciliation admits the waiting operation after the first producer exits.

The launch log contains one producer per run. Opening the used registry with a different quota is refused. The same fixture loses grant and Start replies, reads a report before producer exit, and rejects a terminal observation from a different binding. A superseded attempt releases its own slot while leaving its successor charged.

The {bpref "named-capacity-evaluator-dispatch"}[named evaluator] case uses the same native evaluator and a fresh producer attempt. Independent caller processes keep both the CPU and shared charges through lost grant and Start replies. Changing only the demand in the retained descriptor prevents both launch and settlement.

The original report arrives before producer exit, and the seal keeps the charge while quiescence is unavailable. Exact release lets the waiting call acquire the shared resource and its own distinct CPU charge. The evaluator launches the original producer once.

The {bpref "headless-named-evaluation-consumer"}[headless consumer] case registers evaluations and a realization, then uses the packaged scheduler to grant them. An unavailable evaluator route occupies the first one-entry scan. Another CLI process starts the next evaluation and its journal delivers a positive report while the producer stays active.

Further passes replay the same Start and leave the realization alone. The seal retains capacity until the route supplies a trusted direct-exit policy. An injected release failure leaves logical success and the original hold intact. The next scan recovers that terminal grant and releases only its own allocation.

The PostgreSQL evaluation-pool fixture checks that compatible gateways can provision the same policy concurrently and that ordinary and pooled startup select one mode. A failed bootstrap rolls back both policies and the pool schema. Existing trigger history blocks enabling a quota. After a committed grant reply is withheld, a new adapter recovers the exact attempt, journal authority, and operation while a rival still waits for the only slot.

Changes to the journal roster, capacity, producer policy, or writer scope fail the startup comparison. A separate routed run closes the real PostgreSQL gate and verifies that the previously opened adapter can neither read the grant nor retry Start through the old writer. All four cases passed against pinned PostgreSQL 17 without starting evaluator processes.

The {bpref "shared-shard-evaluator-admission"}[shard quota] case uses two provisioned native evaluator endpoints, two retained jobsets, and a shared one-slot pool. It kills the gateway after an exact hold releases while the original child settlement has yet to commit. The replacement resumes both parents, and the gated producer log checks one launch and one charged slot at each handoff. The independent grant fixture also substitutes the successor's source bytes for the original terminal observation and checks that neither hold releases.

## Validate the producer binding and stage the input

In `ManagedEvalJobs.lean`, scripts stand in for systemd and both providers. The {bpref "detached-managed-evaluator-capture"}[detached evaluator helpers] record the reports and outcome in SQLite. For the managed `nix-eval-jobs` profile the script uses stock Nix to evaluate a derivation. The test checks the reported name and the signed cache entry for that derivation. Reopening with a different default Iets executable must recover the same admission without another launch. Changing the provider or its arguments cannot reopen the same attempt.

A fresh Iets attempt uses the same script. Its {bpref "managed-provider-arguments"}[recorded arguments] must include the extra `eval-jobs` subcommand. The journal must preserve command failure with exit code 23 and the manager's separate join observation. The test supplies that observation through the script.

In `JobsetRecovery.lean` a resolver supplies a 31-byte operation token. Registration must fail with the scope still empty. A valid registration then uses the same trigger.

The `evaluator-comparison` check also runs `TriggerRegistryGateway.py`. With execution endpoints offline, the gateway registers one managed trigger for `nix-eval-jobs`, then reopens the registry with Iets. Replaying the first token must preserve its original executable and binding.

A new token must record Iets. Another restart changes only the declared NAR size of an input. Replaying the original token must preserve the old binding. A fresh trigger must retain the new size. These are registration checks with synthetic metadata. The gateway does not verify the closure in this test.

`StagedInput.lean` uses a protected SQLite journal and both providers' direct and managed profiles. Missing, duplicate or unrelated routes and changed source identities must fail before admission. With the expected binding but missing transfer tools, the admitted attempt must seal with a generic staging diagnostic and no reports. Changing only the cache route must recover that attempt. A changed operation or input identity must conflict. The fixture calls the detached capture entry point directly and starts no systemd service.

## Keep the evaluator charged until its descendants exit

A focused Linux probe ran pinned Iets in its memory-restart mode with a collector and a separate worker. With inherited stderr open, the journal stayed open after the collector was killed, and the gateway kept its slot charged until the worker exited. A launcher with separate streams reproduced early release in the former failure path while its Iets process stayed live.

The quota fixture now runs a wrapper that exits with a known error while an owned descendant is gated on separate streams. The gateway publishes the exact failure and a later trigger still waits for the charged slot. {bpref "managed-evaluator-execution-boundary"}[Whole-attempt evaluator settlement] needs positive evidence for all charged processes.

The `managed-iets-evaluator` VM exercises {bpref "managed-local-evaluator-join"}[managed local evaluation] through the web gateway. It reads a real instantiated derivation from the daemon while Iets still holds the only evaluator slot. Killing the launcher leaves Iets blocked in the same cgroup with separate streams. The helper can record the launcher exit, but the gateway admits the waiting request only after that cgroup drains.

An injected lost manager reply after a complete delivery retains the command's logical terminal and the physical hold. Dropping one of two valid reports leaves the accepted prefix open and the hold charged, even with a recorded command exit. An ordinary gateway mode is refused by the managed registry and retains the previous binding on a fresh registry.

The same VM exercises {bpref "detached-managed-evaluator-capture"}[detached capture] across replacement of the evaluator's gRPC process. Killing it before submission leaves no begin. Killing it after a committed begin and obstructing the acknowledgement leave the original capture alive.

A later replacement reads the retained prefix while that owner and its Iets process remain active. The completed trigger replays after another replacement with one original producer launch. A standalone native Start also sends a 40 KiB argument through both protected handoffs and recovers its original joined result.

## Match the evaluator recording to the forecast

The VM provisions a journal and enables the {bpref "managed-evaluation-phase-observer"}[evaluation observer] for the gated profile. Before submission and again while the committed begin reply is withheld, the driver must find no launch marker, meter reads or recording. With one committed report and the journal still open, it replaces the evaluator API and retries the trigger. The launcher and Iets process must remain in the original command cgroup.

The driver asks Iets to compute a series of hashes and then wait. It checks one recording against the journal authority, attempt, command nonce, systemd invocation and cgroup. The 24 elapsed intervals must show positive charged memory and leave runnable demand unknown. Independent `cpu.stat` readings bound each interval's CPU time. The driver must observe at least 10 ms of additional group CPU time after the restart.

The sum of the recorded CPU times must cover that observed increase and fit the total measured across the sampling window. The recording retains the initial offset and stops at `sampleLimit` while the slot is still held. Replay after the command joins must preserve the recording byte for byte. The {bpref "managed-evaluation-phase-attachment"}[general attribution obligation] remains open. These samples cannot establish continuity across a producer restart or physical release.

While that producer still holds its slot, the driver runs `hydra-phase-forecast` on the intact recording for one proposed evaluation. It adds the delay from the proposed grid origin to the post-spawn marker and the recorded delay from that marker to the first reading.

The first reading falls one microsecond inside a slot. The driver excludes both partially covered edge slots and checks 99 full CPU slots against the highest rounded-up interval average that overlaps each one. Withholding one interior memory baseline must leave 98 memory slots, with CPU still available at the gap.

The driver checks the execution identity and both offsets. Changing only the historical occurrence, the requested workload key or the reference event must leave no usable forecast. The fixture supplies hypothetical capacity limits and zero held loads except at the memory gap. It checks that the recording stays unchanged. This projection check exercises no automatic history selection or subsequent grant. The {bpref "recording-forecast-correspondence"}[correspondence with future demand] remains open.

## Publishing a managed evaluator’s selection before the journal seals
%%%
tag := "managed-publication-checks"
%%%

Run `nix build -L --no-link .#checks.x86_64-linux.managed-iets-evaluator` for the guest case `NativeWorkerGateway.py --managed-published`. The separate `--published` regression uses a scripted report. Here managed Iets instantiates a job through the guest daemon and waits after reporting it. The driver matches the registered operation and profile to the journal and checks the reported derivation and `out` path against the direct worker’s committed result.

Withhold a worker reply after SQLite records success. Kill the gateway before publication and stop the worker. Keep the store shared by Iets and the worker available. The replacement gateway must {bpref "native-retained-publication"}[publish the closure] while evaluation is pending. The receiver trusts the worker’s public key. Its store has a separate physical root on the same guest with the same logical `/nix/store`. Compare NAR hashes, sizes and references in both stores. Read the received output and its referenced input.

Release Iets, replay the trigger after success and check the terminal record. Require one producer launch and one worker `nix build` invocation. The direct worker’s slot stays charged. Delete the source output and recheck the receiving closure and its bytes. Remove the destination GC root. A fresh gateway must report success with `retained` false and hide the output path. The bytes remain readable and the success receipt and publication reference persist.

## Recover a registration without another submission

The `remote-jobset-gateway` fixture also serves a sealed evaluator journal whose first page contains a genuine Iets derivation report and a later contradiction at the same name. The gateway realizes the earlier selected output and reports failed accounting. Reopening the gateway and replaying the trigger recovers both observations with one Nix build invocation. A gated loopback probe also displays the contradiction while the original realization is running and checks the selected output's bytes after letting the build finish.

The {bpref "remote-jobset-registration-recovery"}[periodic recovery] scenario registers a trigger beyond the first page of old runs while the evaluator is down. The gateway restarts with a changed profile for future registrations while the original evaluator is still offline. When the evaluator returns, the gateway uses the retained binding to start the same run without another trigger. Its selected output is realized while evaluation is open, and the launch log records one producer for each accepted run.

The `lean-laws` recovery check reads two scopes from SQLite. Four ongoing coordinations fill the gateway's slots, and the other scope's receipt is deferred. Once the four leave, the deferred receipt enters with its original trigger and attempt before the busy scope can refill capacity from its next page. The busy scope then resumes. An exact trigger replay still returns the original binding. With the earlier sweep, the busy scope took capacity first.

The `lean-laws` registry checks run without VMs. Separate Lean processes reopen SQLite and recover the original trigger, attempt, source binding, report, and seal. On Linux, two clients of one isolated PostgreSQL writer check exact concurrent replay, collision on a changed request, distinct allocations, scope-local inventory and latest-run selection, and replay after allocator exhaustion.

Both backends check exclusive ordered pages that stay within the requested scope, including a zero limit and an empty tail. In the SQLite case a fresh registration between pages appears later in the same order. Both backends passed focused runs with pinned SQL tools.

The {bpref "native-trigger-registry"}[native trigger registry] fixture races an exact binary trigger through two separate listener processes sharing a SQLite registry, then repeats against one PostgreSQL writer. The winning registration commits once. The fixture kills one listener after a different trigger commits and before the client observes its reply.

The surviving listener replays the original binding over a new connection, refuses a changed submission, and keeps recovery pages, latest, and inventory in their requested scope. It checks refusal of an unrelated authority, an oversized request, and an extra request frame sent to a unary method. This covers loss of a listener with the same registry still reachable.

The {bpref "web-native-trigger-registration"}[gateway trigger fixture] accepts an HTTP trigger through two native listeners while its evaluator is unavailable. It removes the first listener, replays through the second, and then removes both. The gateway cannot register a fresh run during that outage. After reopening a listener and replacing the gateway, periodic recovery runs the original evaluation without another browser trigger.

Exact retry keeps its receipt and a fresh trigger uses the next invocation. Startup refuses a listener on a copied database and a changed evaluator quota. A separate SQLite probe replaces the file at the same pathname and checks that an already attached handle refuses reads and writes against the substitute.

## Follow the same receipt through a proxy

The three-guest `native-ingress-recovery` check runs Lean listeners behind Nixpkgs HAProxy over HTTP/2, with one reachable PostgreSQL writer. The first listener's SQL client pauses after committing a trigger and before returning the receipt. The replacement listener observes the committed binding independently before the test kills the first listener.

The same client channel and ingress address then recover that exact receipt. The client also checks a changed submission, distinct bindings for the same trigger in separate scopes, and refusal of another logical authority. This passed in KVM with the listener built incrementally using the pinned Lean toolchain. The failure exercised here is loss of a listener process while the proxy and database remain available.

Run `nix build --no-link .#checks.x86_64-linux.native-ingress-recovery-container` to exercise the same scenario through the NixOS nspawn driver on a Linux builder with the `uid-range` feature. The container run passed with the incrementally built listener and distinct systemd unit names. With identical unit names, the all-member signal sent to the first unit also killed the replacement in that test environment. HAProxy returned an unavailable observation when both listeners were gone.

The four-guest `envoy-ingress-recovery` check places Envoy, the PostgreSQL authority, and both native Lean registry listeners on separate guests. Envoy uses plaintext HTTP/2 on both hops, active gRPC health checks, and a lower-priority replacement. The test crashes the initial guest after PostgreSQL commits the trigger and before its receipt reaches the client. The same client channel retries through Envoy and recovers the exact binding already observed at the replacement. Losing the remaining listener process produces `UNAVAILABLE`.

Restarting it restores health and the original binding. Stopping Envoy interrupts ingress while the replacement still reads the original binding directly. The restarted proxy exposes the same receipt. The PostgreSQL guest stays up throughout. [Envoy upstream HTTP/2](https://www.envoyproxy.io/docs/envoy/v1.40.2/api-v3/extensions/upstreams/http/v3/http_protocol_options.proto) [Envoy gRPC health checks](https://www.envoyproxy.io/docs/envoy/v1.40.2/api-v3/config/core/v3/health_check.proto)

A registration response once arrived before the preferred listener recorded its commit marker. To identify the answering listener, the fixture checks Envoy's per-request upstream log for a successful preferred lookup while both listeners are healthy. It pauses the replacement and checks the preferred listener again before submitting the registration. After the commit marker, the replacement returns and reads the original receipt directly before the preferred guest is cut.

## Replace a listener behind Kubernetes ingress

The two-guest `kubernetes-ingress-recovery` check runs pinned K3s and a NodePort Service with locally imported images. The harness waits for a named ready node, the default service account, and the imported registry and pause images before creating pods. A separate guest hosts the PostgreSQL writer and client. PostgreSQL commits the first pod's registration while its reply is held, and the replacement pod independently reads the original receipt. The pending call loses its reply after the first pod is deleted.

Once Kubernetes lists only the replacement as a ready Service endpoint, an independent gRPC call through the original NodePort must return the byte-identical receipt. The fixture also checks exact replay, changed inputs, scope isolation, and refusal of a foreign authority. The check passed using the packaged registry with a guest disk sized for both the image blobs and unpacked layers. The Kubernetes control plane and PostgreSQL writer remain reachable during pod replacement.

The opt-in `kubernetes-gateway-api` fixture installs Envoy Gateway 1.10.1 and its Gateway API resources on pinned K3s. Nix preloads the controller and Envoy images. The controller programs a `GatewayClass`, a `Gateway`, and a `GRPCRoute` to the ClusterIP service for Hydra's native SQLite registry. The independent protobuf caller reaches the controller-created Envoy service, registers and replays an exact trigger, and observes an unlisted method being refused.

A later route revision removes `Lookup`. After reconciliation, `Lookup` returns `UNIMPLEMENTED` through that endpoint and `Register` still replays the committed trigger. The two-guest test passed with the registry built incrementally using pinned Lean. [Envoy Gateway release installation](https://gateway.envoyproxy.io/docs/install/install-yaml/) [Gateway API gRPC routing](https://kubernetes.io/docs/concepts/services-networking/gateway/#grpcroute)

A separate volume probe reads a complete recovery page and inventory above 4 MiB. An inventory beyond the configured byte limit returns an error, and bounded pages over the same history remain readable. A peer sending two frames for one unary reply supplies no observation.

# Running a local scheduled jobset
%%%
tag := "local-scheduled-checks"
%%%

A focused Linux run of the {ref "local-scheduled-comparison"}[scheduled greeting example] used the inline planner, one shared daemon and two direct evaluator profiles. Distinct invocations produced the same derivation and output paths. Each selection had one retired launch claim and all holds were released. Restart and trigger replay preserved the histories. A claim does not establish that Nix rebuilt the output.

The two-service initializer provisions one journal per service. Each serves both jobsets. A focused setup check used the pinned templates and the evaluator's `--provision-journal` command. It exercised launcher configuration checks without running the bundle. The `lean-local-test.py` supervisor test substitutes processes and health probes. It checks reversed file order, mismatched authorities and routes, and loss of the first evaluator during the second health check. In that case the supervisor must shut down both children before starting the site.

A separate host probe exercised both {ref "local-planner-deployment"}[supervised planners] with the evaluator and worker unreachable. Pausing the planner before submission allowed a durable registration but no grant by the planning deadline. Resuming it allowed admission. Removing the queue’s planner endpoint after validation allowed inline admission during the pause. Keep role files private and stable while the launcher is running.

The opt-in `local-scheduled-hydra` VM runs the {ref "local-hydra-deployment"}[launcher] with the named queue, managed Iets and a managed Nix worker on one guest. The guest starts without the selected output. A mismatched planner port must fail before the registry, ledger or journal appears. With matching endpoints, the driver pauses the HiGHS planner, submits the Perl form and requires a planning timeout with one registration and no grants.

After resuming HiGHS the test requires a logged remote decision selecting one offer. The selected derivation must match the first journal report. While the evaluator waits on a pipe, the driver must read the expected output and observe the worker's join receipt and released slot. Evaluation must still hold its slot. Releasing the pipe allows evaluation to seal and return the remaining slot.

After success the driver kills the `execute-realizations` loop. The bundle must fail and its processes must stop. On restart with the reference planner, submitting the original token must preserve the single run, sealed attempt, worker receipt and released grants. Killing the planner must again stop the bundle. An inline restart must recover the original run and settlement. The switches occur after settlement.

# Placing evaluations and builds independently
%%%
tag := "named-competition-check"
%%%

The Linux {ref "evaluator-comparison-check"}[evaluator comparison] also runs `NamedQueueCompetition.py`. It submits four fresh triggers through the gateway HTTP API for each provider. Each configuration has two protected evaluator journals serving the same profile and two realization workers. Each destination has a separate one-unit limit. The test pauses between scheduler commands to hold capacity during the next decision.

The first evaluation reserves claimant 7. While that grant remains charged, the inline planner must choose 8 for the second evaluation. Both workers must win a build in the first pair. The two reports can register in either order. After settlement, replay of the second trigger must still use its original journal. The last two evaluations both use 7. Holding the third build on 19 forces the fourth onto 20.

The checks match each proposal and charge to its grant, the winning journal's operation and profile to the registration, and the selected report to its build offers. The other journal must have no attempt for that run. The latest run’s JSON response must identify the successful worker and path. Stopping worker 20 leaves the evaluator's path and success visible but removes the worker attribution and observed path, even with 19 still running. Replay must leave all eight grants and four launch records unchanged.

These are loopback services with one private store per provider. The fixture provisions the derivation and trusts successful direct returns for these closed commands. A warm result can satisfy another launch. The comparison exercises reserved capacity and attribution independently of the Perl form, sustained machine load or cross-host transfers.
