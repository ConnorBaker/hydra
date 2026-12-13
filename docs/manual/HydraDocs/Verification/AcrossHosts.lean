import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Evaluation across hosts" =>

Choose {ref "check-jobset-commands"}[a single scheduled jobset] to inspect admission or {ref "check-comparison-commands"}[a comparison] to follow both providers through delivery.

# A scheduled web submission
%%%
tag := "scheduled-web-checks"
%%%

The `scheduled-jobset` KVM test reads and submits the Perl form with `curl`. The first guest runs the gateway, scheduler, SQLite authority and managed Nix worker. The second runs managed `iets`. A blocked sibling keeps discovery open. The evaluator must wait for its grant.

After the first report the {bpref "producer-derivation-publication"}[managed producer] publishes the selected derivation's closure. The test checks each signed path and the producer's verification result before exposing the cache over HTTP. The fixture provisions trust for the preinstalled shell on each guest. Only the worker imports the derivation into its cold store.

In the base case the driver also starts a scheduled gateway without local evaluation or realization tool settings and reads the jobset over HTTP. For this Iets profile, startup must fail when neither the remote evaluator route nor the fallback settings specify the executable.

With independent resources the worker receives an HTTP 404 while the published directory is hidden. The charge remains intact and the launch is unconsumed. The same grant then imports the closure and produces a successful output while discovery is still open.

The `scheduled-jobset-shared-slot` control requires the build to compete with evaluation for one slot. There must be no cache fetch, grant or output before the evaluator joins and releases the resource. Both cases replay the form token and recover the original run. These controls delay visibility of an existing export.

The `scheduled-jobset-repair` variant serves the real cache throughout and withholds the signing key. The producer must log an unconfirmed export while its first report remains committed. The test restarts only the evaluator API. The capture and managed evaluator units must retain their systemd invocation IDs and main process IDs. A real HTTP 404 must leave both grants charged and launch permission unused.

After restoring the key, the driver tries `--repair-publication` with a wrong authority, missing ordinal, changed operation token or unprotected configuration. Each must leave the cache without any `.narinfo` entries.

The driver then enables the {bpref "producer-publication-sweep"}[startup scan] with `repairPublicationOnStartup` and restarts the evaluator API again. That invocation must verify the export and populate the cache while the original capture and evaluator units keep running. The journal, citation, grants and charges must be unchanged, with no build launch.

Two exact manual retries must verify the warm export. The worker then imports the signed closure and builds while discovery remains open. This case supplies the restart and retains the origin, journal and signing key. It leaves periodic repair and evaluator host loss open.

The faster `lean-tests/NamedQueueGateway.py` regression submits the HTTP API command directly. It provisions the derivation in a private store, uses loopback gRPC and explicitly trusts direct worker success. Changing the configured placement after acceptance must preserve the original grant. Two competing ledgers, including one already open before enrollment, must issue no grants. This case assumes stable file targets while processes are live and one writable history for each retained identity.

At revision `f45e9787`, the named queue could save a valid first registration and still reject its reply. A retry could recover the run, masking the defect. The gateway now prepares the queue metadata before registration so the complete proposed binding can be checked against fresh acceptance. The fixture requires HTTP 202 and a fresh receipt on the first submission without retrying it. After replacement it requires the same ID with the replay flag set.

A second run of the HTTP fixture exercises the ordinary native worker. Before the correction, a pending first reply left the gateway waiting for the end of evaluation even after Nix wrote its output. The gateway now revisits the same intent while the producer remains open. It observes success with one launch. That direct worker lacks a whole-attempt quiescence witness, so its retired claim remains charged even after the seal.

The trusted direct worker case also checks the {bpref "scheduled-worker-result"}[worker result] for claimant 19. A pending claim supplies neither path. After build success the worker supplies the selected path while evaluation is still open and after settlement.

Deleting the output leaves the cached observation intact. Disabling the route, configuring only claimant 18, stopping the worker or restarting it without that cached result leaves the successful status and evaluator’s path intact but no worker path. The final replay must leave one intent and one launch record.

A separate local probe exercised a copy of the scheduled detail branch with typed completion entries, with and without a reported path. Only success requested a worker observation. Substituting assignment zero for the winner failed the case won by assignment 17. The reader returned no result in this probe. The HTTP fixture separately requires an observation from a live worker.

# Competing destinations across hosts
%%%
tag := "scheduled-host-competition"
%%%

The opt-in `scheduled-jobset-competition` test submits two jobsets through the Perl forms. The controller runs the queue, gateway and a gRPC authority listener per worker claimant. Each of the other two guests runs an evaluator and a direct worker with its own Nix daemon. Both jobsets offer both journals and both builders. The preferred evaluator and builder are on opposite guests.

A FIFO holds the first evaluation open after its positive report. The driver defers execution of the first build after admission. With both preferred resources charged, the second jobset must receive the other evaluator and builder. The driver checks the offered operations, winning journals, citations, assignments and charges. Both stores must contain the same derivation and lack the output. A one-entry sweep must produce the output only on the preferred builder. Further visits must produce it on the other builder too.

After settlement, replaying both form tokens with capacity free must preserve the registrations, intents, grants, launch records, journals and results. Stopping the second build’s worker must remove its observation even though both stores contain the output. The evaluator’s reported path must remain visible. The test trusts the isolated links and successful direct returns for these closed commands. Each evaluator instantiates the derivation independently. Transfer and recovery after host loss require separate checks.

# Comparing scheduled builds from both evaluators

The first two opt-in comparisons give Iets and `nix-eval-jobs` separate guests. Each guest uses its own queue and writable Nix store across two buildable revisions. The providers receive identical inputs within each comparison. These inputs differ from the {ref "evaluator-comparison-check"}[timing inputs]. For each revision the driver submits the Perl form with `curl`, retries the same token and checks that the evaluator starts only after a grant.

Neither comparison prescribes which job the evaluator visits first. The driver compares reports by segmented name and checks each selection against its actual ordinal in that guest's journal. It checks the producer command and verifies that none of the reported derivations or outputs appeared in the guest's initial store inventory. Just before dispatch, the selected derivation must be valid in the store and both of its outputs must be absent.

In `scheduled-evaluator-comparison` a third guest adds a fresh comment to each revision and creates a Nix expression that imports that file. The driver reads the expression's path, NAR hash and size from the trusted origin store independently of the HTTP cache. On each provider guest, the driver first checks that both paths are absent. In a separate transfer probe, increasing the expected size by one byte must trigger the root identity check and leave both paths absent.

Each provider's first trigger tests {bpref "evaluator-input-staging"}[input staging] with a missing dependency. After the wrong-size probe, the driver keeps the cache offline through the evaluation grant. It then serves both metadata files but withholds the payload archive. A request for that archive must receive HTTP 404.

The journal must seal with `prelaunchRejected` and zero reports. The web API must report the staging failure. The producer wrapper must log no invocation and the registry must contain no realization intent. The first dispatch leaves the grant charged. The next dispatch must record failure and release that charge.

After restoring the archive, the driver retries the original form and reruns reconciliation and evaluation dispatch. The rejection, binding and original grant record must remain unchanged. The slot must stay released. A fresh trigger for the same revision must succeed. The driver rechecks the failed attempt after each successful revision.

For each successful attempt, both input paths must still be absent when the scheduler grants capacity. The evaluator stages the closure into its Nix daemon. The wrapper checks that both files exist on entry and waits before executing the producer. The driver confirms HTTP 200 for the payload, stops the cache, checks that connections fail and verifies the two paths recursively. NAR hashes, sizes and references must match the origin. It then releases the wrapper. The fixture supplies resolved paths, fixed placements and installed tools.

The driver waits for the terminal journal entry before granting a build. It selects `dev` only for the literal name `early.job`. The two segments `early`, `job` name a different job whose output must remain absent. Across the four builds the sibling must stay unchanged while the selected derivation and `dev` path change together. The driver verifies the selected output with `nix-store --verify-path` on each guest and checks for `one` then `two`, each followed by a newline.

After checking both revisions, the `scheduled-evaluator-comparison` driver emits four `scheduled-evaluator-timing` JSON records. Each uses one guest boot and reads `/proc/uptime` in 10 ms ticks. The `offsetMs` fields measure from just before the first POST. They mark wrapper entry, the point before executing the evaluator, the validated intent after the seal, the point before executing `nix build` and observation of the joined result.

SQLite polls bound visibility of the literal job’s `dev` report and the completed seal. For each, `windowMs` runs from the start of the last negative query through the first positive observation with one tick of padding at each end, bounded below by submission. Both can appear in one poll. The elapsed time includes the token retry, manual scheduling, input staging, cache shutdown and the wrapper’s wait. It cannot isolate evaluator cost or establish when the builder process began.

## Hold the producer open during a build

The `scheduled-evaluator-comparison-overlap` variant selects `dev` for both names before evaluation. Both jobs change across revisions. With one evaluator worker, each job imports a separate file. A Linux file lease helper allows whichever import arrives first and blocks the second. The driver checks the waiting reader's process ID, start time and membership in the evaluator's control group before and after the first build.

While the same reader waits, the first build must finish, verify its output and release its slot after joining. The web API must show that build as successful while the evaluation and run remain pending. The journal must still contain the same single report and no terminal entry. Only then does the driver release the second import. After the journal seals, it checks the original report bytes and realization intent again and builds the second report's `dev` output.

All eight builds in the overlap run passed. Both evaluators reported the two-segment job first on both revisions. Its `dev` output contained `sibling-one` or `sibling-two` followed by a newline. In all four cases the build succeeded while the import for the literal name was still blocked. In both comparisons the evaluators must agree on the system, derivation and named output paths for each job on each revision.

Both drivers retry the form after success and check that replay adds no run. Each successful selection must have one retained intent and worker claim. Counting claims does not establish the number of Nix processes. Successful direct evaluations supply no quiescence evidence, so both successful evaluation charges remain held on each guest.

The managed worker uses independent capacity and shares its guest's store with the evaluator. The overlap variant starts with both revision expressions already in each guest's store. Neither fixture transfers derivations to a separate builder or establishes general equivalence or relative performance.

# Observing continuous scheduling
%%%
tag := "scheduled-live-comparison"
%%%

The third comparison, `scheduled-evaluator-comparison-live`, gives each provider a guest with both revision expressions already installed. It adds 128 unselected jobs to the two names above and uses report pages of 32. Only the literal `early.job` selects `dev`. For all 130 jobs it checks the system and compares derivation paths and named outputs across providers by segmented name. The second revision reuses the guest store.

After initialization, separate loops reconcile the queue, execute evaluations and execute realizations, each with a 50 ms interval after a pass. From the first form submission until observation of both the seal and the join file, the driver issues no further web requests or scheduler commands. It checks the grants and output afterwards and retries the trigger after success.

Four `scheduled-evaluator-live` records use the same guest clock and polling bounds as the sealed comparison. They add windows for the intent and the appearance of the worker’s quiescence file. After seeing the pre-execution Nix marker or that file, the observer opens a fresh journal read. A true `openAfterDispatch` or `openAfterJoin` means the journal still lacked a seal at that read. A false value cannot rule out earlier overlap. Neither outcome is required. These observations establish neither simultaneous CPU use nor a provider speed ranking.

With the same driver, the observer found an open journal after the Nix wrapper marker in both Iets trials at `e83923ed`, only the first at `1aede85e` and neither at `38786519`. No trial saw an open journal after that marker for `nix-eval-jobs` or after the join file for either provider. In the second Iets trial at `1aede85e`, the marker and seal windows overlapped despite a false flag.

At `38786519`, all four seal windows ended before the marker, even allowing one clock tick on each side of its offset. On the path from submission through the selected report, intent, marker and join file, the longest interval in each trial was from intent registration to the marker.

Its bounds across the four trials spanned 1.63–1.74 seconds. This includes scheduling and startup of the managed execution helpers. The 50 ms sleep after each pass puts no upper bound on the delay. The marker precedes execution of Nix and cannot establish when a builder started.

# Transferring scheduled work between hosts
%%%
tag := "scheduled-cross-host-checks"
%%%

In the cross-host comparisons, each provider starts with a pair of guests. One hosts the web form, queue and managed builder. The other runs the managed evaluator and publishes derivation closures to a signed cache. Each pair processes two revisions of the same jobset, `demo/main`.

Two more guests supply the evaluation inputs. An initially empty replica copies each revision's wrapper and required payload over HTTP. The driver checks both transfers against the origin's records and shuts down the origin before placement. The test assumes a configured replica and completed replication before the outage.

In the gated variants, at the evaluation grant the producer must still lack both paths. The driver checks the grant's profile binding, then requires the replica to serve both paths. It stops the replica's HTTP service and verifies the producer's copy before letting the wrapper start the evaluator. Neither path may appear in the builder's store or have metadata in the signed derivation cache.

In those variants a loopback proxy forwards the first form submission and reads the full HTTP 303 response. It checks the redirect target and independently confirms through a read-only SQLite connection that the sole registration matches the run ID and trigger token. It then closes the client connection without forwarding any response bytes. The client must observe `RemoteDisconnected`.

In the gated variants the driver restarts the web service and retries the same token. The page must identify the original run before the producer starts. The driver compares the run ID, token, scope, submission and binding with the committed values after the disconnect, after restart and after replay.

The driver selects `dev` for the literal name `early.job` and for the two segments `early`, `job`. The segmented job uses floating content addressing in the first revision and the literal job in the second. For that job the evaluator report and its citation must keep both `dev` and `out` paths null. The worker descriptor names `dev` with no expected path. The other job has two distinct known paths.

The gateway’s {bpref "scheduled-report-path"}[reported path] comes from the admitted report. A successful build needs exactly one matching output entry with an absolute path to populate `reportedPath`. The paired tests require this field to stay null for the pending build in the shared-slot variant and for the floating output even after worker retention. The `publication` field stays null in every variant.

The shared-slot variant omits `resultWorkers`. The other variants configure the local worker under claimant 19. Optional worker calls share a one-second budget per detail request. This does not bound database or page latency.

With inspection enabled the driver retries JSON and HTML reads separately and requires both worker results together in one response of each kind. It checks each `outputPath` against the realized `dev`, including the floating result. The HTML must mark both as worker observations without claiming current availability or retention.

In variants with worker inspection, the driver stops the worker service after replay. The same latest run must still succeed with unchanged history. Here and in the shared-slot variant `outputPath` is null and the HTML shows both derivations with only the known `dev` path labeled as evaluator-reported. Neither unselected `out` may appear in either display. The separate Perl template test checks escaping and suppresses reported paths for pending and failed builds.

## Controlling the order of evaluation and dispatch

In the gated variants a file lease blocks the second import. While the same reader waits, the first report must remain the only entry in the open journal. The driver checks the first realization intent against that report and observes the evaluation charge.

* In `scheduled-jobset-comparison` and its {ref "scheduled-niks3-checks"}[niks3 variant], the first build has independent capacity. It must succeed and release its charge before the driver unblocks the second import.
* In `scheduled-jobset-comparison-shared-slot`, both kinds of work require the same slot. After reconciliation and a dispatch attempt, the first build must remain pending with no grant, launch or request for the derivation's cache metadata. The driver unblocks the import and checks that evaluation releases the slot before either build. Either build can go first.

## Observing live cross-host scheduling
%%%
tag := "scheduled-paired-live"
%%%

In `scheduled-jobset-comparison-live` the controller and evaluator have independent build and evaluation capacity. The replica is online before submission. The driver takes a builder inventory, posts the form and checks the redirect. It defers replay until the run succeeds. Three services reconcile, execute evaluations and execute realizations independently, with a 50 ms sleep after each pass.

Each job forces 500,000 SHA-256 iterations during evaluation. No lease or FIFO holds the producer. The replica stays online through the seal. After both builds settle, the driver checks both input requests, stops the replica’s HTTP service and verifies the transferred closure.

Each `HYDRA_PAIRED_LIVE` record uses the test driver’s monotonic clock from just before the POST. Times are first observations in whole milliseconds, including polling and network delays. They cannot be compared directly with the guest timestamps in the {ref "scheduled-live-comparison"}[130-report comparison].

For each newly observed build wrapper line or quiescence file the driver checks a subsequent evaluator journal snapshot. It matches the operation binding, report bytes and ordinal to the selection and checks the recorded digests against the command and join evidence.

A `prefix-open` observation means the sibling report was still absent at that read. With `both-open` both reports were present and the terminal was absent. A `sealed` read cannot order the marker and the seal. Held units and `chargedTogether` describe sampled reservations. Polling can miss simultaneous charges. The test requires successful settlement without requiring overlap, measuring CPU or memory, or ranking the providers.

## Checking the selected results

Both jobs in a revision directly reference the same prerequisite derivation. The driver checks that the signed derivation closures include this prerequisite and that the cache lacks metadata for its output. While the shared slot blocks dispatch, the builder must have neither path and must make no request for the prerequisite derivation's metadata.

For each build the driver checks the exact grant and worker admission. In the gated variants, before dispatch the builder's store must lack the job's derivation, its evaluator-created input and any known outputs. The prerequisite derivation and its output must also be absent before the first dispatch and valid before the second, whichever job goes first.

The live variant checks cold paths against the pre-submission inventory instead. All variants check HTTP requests for both derivations and the input and compare the imported derivation closure with the original. They check the prerequisite's contents and build log, the job's log marker after reading both inputs, and both job outputs. These observations do not establish that Nix builds the prerequisite only once.

The joined worker command must report only `dev` for the selected derivation. For the floating job the driver queries `nix store build-trace info` offline with builders disabled. The two trace keys must name the same resolved derivation. The driver checks that the distinct output paths have recursive SHA-256 content addresses and compares `dev` with the worker report. Neither realized path may appear in the builder's initial inventory for that check.

All comparisons enable {bpref "named-output-handover"}[output protection] by setting `managedNix.retentionDirectory` to an absolute path and disable `keep-derivations` and `keep-outputs`. The driver checks that the managed Nix command used `--out-link` and that the resulting `result-dev` link is the sole root for `dev`.

A retention request with the wrong assignment must leave that link in place. Nix must refuse to delete `dev`. As a control the driver deletes the first handover’s unselected `out` on each revision and verifies that the selected closure is unchanged.

With the matching grant, `--retain-named` must report `dev` as the sole root and return the expected closure. The driver checks that the provisional link is gone and the registry link now protects the output. Nix must exclude the entire selected closure from collection before and after this change. With spare capacity and a gated import, the first retention must finish before the second import proceeds. In the live variant both handovers follow the seal and settlement of both builds.

After both scheduled builds, the driver checks that the evaluator guest still lacks the prerequisite output. That guest then builds each selected `dev` output directly with substitution and remote building disabled. For the floating job a second trace must give the same two paths.

Each store must contain exactly three paths in the selected closure. The `dev` output directly references the job's input file and the shared prerequisite output. The driver compares paths, NAR hashes, sizes and references across stores. This comparison checks contents at query time.

The driver checks each producer's executable, arguments, exit status and report count. The providers must agree on the shared prerequisite and, by segmented name, on reported derivations and output mappings, realized paths and selected closures. Report order may differ. Both derivations and both jobs' realized paths must change across revisions.

Only after the first run succeeds does the driver change the jobset source, the gateway's profile mapping and the evaluator's publication profile. Before a fresh trigger, the jobset must show the new source while its latest run retains the old source. Replaying the first token must identify that run and leave the stored records unchanged. The driver submits a fresh token at the same URL and checks that both runs share one scope and each retains its own source and profile.

After the second run succeeds, replaying the first token must still identify the first run while the page shows the second as latest. The driver reruns reconciliation and both dispatch commands. The second run must remain latest, with both runs, their reports, citations, grants and launch records unchanged.

After replay the driver requires four distinct retention references. A sibling's reference must fail. The driver runs garbage collection and checks that the original derivations and remaining unselected `out` paths are gone. It verifies every selected closure before retrying with the original references and checks that the scheduler history is unchanged. These checks observe both ends of the root change. They do not cover collection during that change.

## Receiving the selected closures
%%%
tag := "scheduled-receiver-checks"
%%%

In every comparison, each provider’s evaluator guest shuts down before a fresh receiver starts. The receiver must lack all four selected outputs, their dependencies, the job derivations and the unselected outputs. The fixture serves the worker’s retained closures from a signed HTTP cache. The receiver has no configured substituters and disables local and remote builds. Without the signer’s key, Nix must reject verification of the shared input-addressed prerequisite.

The driver supplies the signer’s public key and each trusted worker receipt and reference. A swapped worker reference must fail before transfer. Cache trust alone cannot bind a receipt to the selected job. Each closure must receive a distinct destination reference. The driver uses the packaged worker’s `--receive-named` command except for the {ref "scheduled-niks3-checks"}[first selection in the niks3 comparison]. There, gRPC coordinates delivery and Nix fetches the bytes from the cache. The {bpref "named-receipt-recovery"}[operator directs delivery] separately from the browser workflow. The driver saves each returned JSON report on the receiving guest.

The worker then shuts down and the cache must be unreachable. Receiver garbage collection must remove an unrooted control path. After collection and before any further retry, the driver verifies each selected closure offline and compares its paths, NAR hashes, sizes and references with the worker and direct build. The job derivations and unselected outputs must stay absent.

The `--observe-received` command must reject a swapped destination reference and an altered prerequisite size. The {bpref "saved-receipt-recheck"}[saved report check] uses `--recheck-received` with the original worker evidence. It must reject a sibling’s saved report. Changing a prerequisite size in the saved report must fail even with the correct reference. Both commands must return the same receiving reference and a tag different from the original on valid input.

After the driver removes one receiving root, the bytes must still verify. Both commands must refuse active retention without restoring the link or changing the binding. This checks {bpref "named-receipt-transfer"}[receiving evidence] at the current observation. The tag alone cannot authenticate the earlier report.

## Publishing selected outputs through niks3
%%%
tag := "scheduled-niks3-checks"
%%%

The opt-in `scheduled-jobset-comparison-niks3` repeats the gated spare-capacity comparison for Iets and `nix-eval-jobs`. After worker retention and garbage collection, the driver starts niks3 on each provider’s controller with local PostgreSQL, a disposable RustFS bucket and guest-generated credentials.

For each provider, the driver requests the first retained `dev` output from the first run of `demo/main`. A newer run has already completed and the evaluator guest has shut down. The controller runs `--issue-named` with the original trigger and invocation, the segmented job name, the worker’s original retention report and its reference. The driver also supplies the local registry and ledger configuration, pinned history and scope, and intended receiver.

Both `["early.job"]` and `["early", "job"]` have positive reports. Substituting the other job while keeping the receipt must fail at a fresh path without creating an order or issuance record. Issuing twice for the correct selection must preserve both files. Changing the receiver between calls must fail and leave both files unchanged. The driver compares the issued fields with the original worker evidence and the full grant descriptor from the managed admission.

The driver copies the issued order to the separate receiver. The receiver runs `--serve-named-receiver` with its own cache route, signing public key and retention directory. The test trusts the provisioned inputs and isolated network and keeps upload rights on the controller.

The receiver probes the niks3 HTTP read proxy with `curl`. Metadata for every path in the four selected closures must initially return 404. The controller runs `--deliver-named`. A test wrapper runs `niks3 push` for the first selection and returns failure after a successful upload. Both delivery records must remain pending. The receiver must still lack every selected path, and `--check-named-delivery` must fail. Metadata for the first closure must now return 200 and the rest 404. After the driver pushes the other three outputs, every selected path must return 200 while job derivations and unselected outputs must return 404. Each positive response must name the expected `StorePath` and include a line starting with `Sig: outputs:`.

Retrying the same order must call the publisher again, install just the first closure and yield matching confirmation records on both guests. The other three outputs follow the manual route. The driver then stops the cache endpoint and restarts the receiving listener. It simulates a lost acknowledgement by restoring only the caller’s pending record after success. Delivery and a subsequent check must return fresh observations of the original destination reference without a third publisher call. Grant identifiers, slot holds and the build log must match their earlier values. The {ref "scheduled-receiver-checks"}[offline checks] include this first receiving report after the controller shuts down.

## Checking the delivery adapter in isolation

The worker fixture in `lean-tests/NamedRetention.lean` combines the SQLite grant ledger with simulated execution records. It checks that {bpref "named-delivery-worker-read"}[issuance can read an original grant after settlement] and rejects a mismatched claimant, a reference to the same output under another generation, a released binding and a replacement grant. A replacement can still justify worker retention.

`lean-tests/NamedDeliveryGrpc.lean` runs in `lean-laws` without a live listener or Nix store. It changes the selected assignment while keeping the artifact and nonce fixed. The {bpref "named-delivery-echo"}[reply decoder] must reject the old confirmation. The fixture also forces the unary handler to reject an oversized reply after a simulated installation. A new probe then succeeds without publishing, and a read pinned to the recovered reference returns a fresh observation.

To regenerate the bindings, build `protocGenLean4Grpc` from the pinned `lean-grpc` package. From the repository root, run `bash lean/Hydra/Controller/NamedDelivery/regenerate.sh` with `PROTOC` set to the Nix-provided compiler. The script adjusts the final namespace terminator for the Lean parser.

# Evaluation shards

The two-guest `evaluation-shards` fixture starts two pinned Iets chunks over native evaluator gRPC using one store-resident source. An independent protobuf client checks their exact bindings. The fixture checks each reported derivation against both daemon stores. Nix realizes the left shard's selected `debug` output on the producing evaluator while the right shard remains open.

The test kills the right evaluator and checks exact replay of its unsealed prefix after restart, then directly starts a fresh configured attempt. It compares segmented names, derivations, named outputs, systems, and the expected diagnostic with an unsplit run. Both jobs and diagnostics carry advisory Iets readings.

The test supplies chunk assignments and the source snapshot. It checks the reports and the early build for this partition. The {bpref "distributed-evaluator-refinement"}[general correspondence] covers the remaining scope and coverage conditions. Separate pinned-Iets probes reproduced disagreements from changed relative argument files, ancestor errors in another partition, and cross-shard aggregate constituents.

A second scenario uses the native Lean shard driver to generate and read exact profiles on both guests. It distinguishes equal child attempt numbers under different authorities. The source checks that explicit pure evaluation overrides an ambient impure evaluator setting. Changing the claimed origin refuses Start before an entry appears in that child's journal. The unchanged peer can still replay its report.

## Recover a partial inventory

The standalone `iets-inventory-journal` check runs the patched Iets collector with one unpartitioned walk and both slices of a split walk. It checks that opt-in output contains one inventory per observed branch and preserves ordinary job and diagnostic rows.

A Lean fixture also launches the pinned collector directly and verifies that SQLite can read each live row before the terminal append. Replay preserves bytes, ordinals, Unicode names, and partition ownership. Changing the command binding or authority conflicts, and exhausting the live row budget leaves the prefix unsealed.

Another fixture loses the configured mixed evaluator's first Start reply, retries after the leading inventory, and settles its original SQLite grant. Both physical rows remain in order. Foreign operations and managed terminal envelopes leave the original grant held.

The shard driver fixture then reopens its controller against the same journal, keeps a realization at its original positive ordinal, and refuses closure for a contradictory inventory. The check runs without a VM or a Nix daemon. See the {bpref "iets-live-inventory-capture"}[live inventory capture], {bpref "iets-mixed-inventory-journal"}[mixed inventory journal], and {bpref "iets-mixed-profile-admission"}[mixed profile admission].

The shard driver also exercises local polling cancellation with mock readers. A stop observed during an empty page prevents the idle wait. Cancelling the coordinator reports cancellation for running and queued readers, and queued readers never start. Remote producers retain their separate authority and in-flight calls have their own deadlines.

## Resume the gateway at a new listener

The `sharded-jobset-gateway` fixture runs the web gateway and two native Iets evaluator services with independent Nix daemons inside one guest. The two derivations exist in their own producer stores, and a third private store realizes the selected outputs under a shared one-slot quota.

The left artifact is usable while the right producer is gated. A replacement gateway completes the original run after the gate opens without a browser trigger replay. A second trigger uses the original worker profiles and a fresh operation identity. Launch counts distinguish recovery from a second producer for the same retained attempt.

The ordinary gateway fixture starts with a replay budget of zero. After both producers finish, HTTP still reports a pending evaluation and identifies the blocked replay. SQLite contains no parent seal. A restarted gateway closes the same run with a budget of one row per pass even though one child has two rows.

The original two producer launches and final checkpoints are observable. A three-process SQLite fixture also resumes successive one-row ranges, checks equality with whole replay, and refuses changed sources, terminal counts, policy versions, and mismatches with frozen reports. An expired or unavailable journal supplies no child witness even from a finished checkpoint.

`sharded-jobset-gateway` and `sharded-inventory-gateway` stop a listener while the parent remains open and configure a new port. An empty replacement journal with the exact configured producer profile records zero attempts while the other shard settles. The controller then reconnects at the new port to the original SQLite journal, keeps the run and early realization identities, and seals without another producer launch. The mixed mode also exercises reattachment with an existing shared evaluator grant. A fresh trigger uses the updated route.

The standalone shard registry check recovers the exact frontier across independent Lean processes and SQLite connections. It races two claims, replaces a child during certificate verification, and checks that the old settlement cannot commit.

A separate fixture pauses the real SQLite transaction immediately before commit and kills the writer. A concurrent reader and a reopened process both see the original obligation and early realization key. An exact retry installs both successor obligations and its receipt together. The fixture starts with the early intent already registered.

## Replace one producer without accepting a late report

The {bpref "numbered-iets-replacement"}[numbered replacement] case uses separate Lean processes and SQLite producer journals. An old report has already been read and verified when another assignment commits. Resuming that admission refuses the old report. A compatible successor preserves the exact first realization key and origin. Returning to the original worker selects a third distinct journal attempt. The controller can recover the final seal and first report receipt after all evaluator routes become unavailable.

The old producer journal still accepts appends after replacement. Its separate reservation stays charged through the parent seal. While it and its successor occupy the two slots, the capacity ledger refuses a third producer's reservation.

Additional SQLite cases race exact and conflicting positive reports, preserve the first citation through replacement, and reconstruct a realization registration after a lost write or lost reply. Four independent Lean processes exercise the resulting parent seal. They reject incomplete replay or uncertified diagnostics, recover exact historical receipts, and preserve missing knowledge under partial failure.

An empty sealed journal with the expected attempt and a different source leaves the requested name unknown. An empty seal at the provisioned source and attempt passes the same fixture policy. These cases use simulated evaluator events recorded in SQLite producer journals and a supplied coverage certificate. They complement the Iets and gRPC fixture above.

The same fixture exercises a finite request with no eligible result. A missing replay witness, unresolved route, or insufficient replay bound leaves the request open. With the exact report sequence within its bound, the controller retains the reason for the unmet request and its replay citation. An independent process replays that receipt with the checker unavailable. The unreported requested name remains unknown.
