import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Evaluation across hosts" =>

Commands for {ref "check-jobset-commands"}[admission checks] and {ref "check-comparison-commands"}[provider comparisons].

# A scheduled web submission
%%%
tag := "scheduled-web-checks"
%%%

`scheduled-jobset` submits the Perl form via `curl`. One KVM guest hosts the gateway, scheduler, SQLite authority and managed Nix worker. The other runs managed `iets` after admission. A blocked sibling holds discovery open.

The {bpref "producer-derivation-publication"}[producer] publishes the selected derivation closure after its first report. In the base and shared-slot cases, check each signed path and producer verification before HTTP exposure. Each preinstalled shell is trusted. Only the worker imports into its cold store.

:::table +header
* * Scenario
  * Required observation
* * `scheduled-jobset`
  * Independent slots. Hiding the export yields HTTP 404, a charged grant and unused launch permission. The same grant imports and builds before the seal.
* * `scheduled-jobset-shared-slot`
  * No build grant, cache fetch or output until evaluation joins and releases the slot.
* * Form replay in both cases
  * The same token recovers the original run.
* * Base gateway without local tools
  * HTTP jobset reads work. Startup fails if neither the remote route nor fallback settings supply the Iets executable.
:::

Both gated capacity VMs passed at `cf2e4cad`. In the independent-slot run, the unavailable export left both grants charged and no build had started. The same admitted build imported the closure and joined while the evaluation journal was still open. In the shared-slot run, the open journal and a reconciliation pass left only the evaluator charged, with no realization launch record or build invocation. Once the producer sealed and evaluation settled, the same request acquired the slot and finished. The ungated fixtures measure physical launch separately.

## Building a Nixpkgs release job before the seal

Run `nix build -L --no-link .#checks.x86_64-linux.scheduled-jobset-release`. A sibling attribute deliberately blocks on a FIFO. This tests whether one selected job can finish before the seal. For the same job without a gate, see {ref "scheduled-release-live"}[live scheduling].

Before submission the controller signs its preinstalled shell and `stdenv` closures, deletes the signing key and verifies the toolchain under the worker’s configured keys. Fourteen setup scripts already in the image also belong to the selected derivation’s closure.

At Hydra revision `398b50e6`, stock Nix and the first journal report agreed on the derivation and `out` path of `hello.x86_64-linux` from Nixpkgs `cb426f0cdcff`. The worker initially lacked both paths. After an HTTP 404 the same grant staged the signed 778-path derivation closure. The resulting executable printed `Hello, world!`

The managed build joined and released its charge. A subsequent journal read still showed one report and no terminal outcome, with the evaluation grant held. Only then did the driver unblock the sibling. The journal sealed, both charges cleared and replaying the form token left one run and one build invocation.

## Observing a release job without a gate
%%%
tag := "scheduled-release-live"
%%%

The grouped Linux suite runs the two release checks separately. Each allocates 4 GiB per guest for two guests. The live driver starts a six-minute polling window at submission to observe the journal seal, valid output and worker join. The build can finish before or after the seal.

Run `nix build -L --no-link .#checks.x86_64-linux.scheduled-jobset-release-live`. This projection of Nixpkgs `cb426f0cdcff` orders `hello.x86_64-linux` first and evaluates the Haskell package set under `unselected`. Only `hello` is selected for realization. Three recurring scheduler commands start before submission. Neither the evaluator nor the builder waits for a test signal.

In both trials early commands for build operation 29 went unconfirmed. The same assignment completed. The driver recorded these observation windows on its monotonic clock, in seconds from submission.

:::table +header
* * Observation
  * Hydra `cfe6ada8`
  * Hydra `19063d00`
* * Nix reported the initially absent output valid
  * 69.504406–69.650893
  * 127.543437–127.740982
* * The managed worker’s join record was present
  * 69.650895–69.679832
  * 128.005038–128.035210
* * A later read found the same producer attempt open
  * 69.679835–69.715832 at 6,032 reports
  * 128.035216–128.073037 at 6,074 reports
* * The driver first observed the seal at 8,204 reports
  * 81.998441–82.007143
  * 140.747914–140.783799
:::

At `19063d00` a separate read after the validity probe and before the join probe also found the journal open at 6,050 reports (127.771899–127.804902 s). In both trials the worker finished before the journal sealed. The samples do not establish when Iets stopped computing or how much time this ordering saved. The check requires functional success regardless of the observed order.

Both trials selected the same derivation and output path. Producer and worker agreed on the 778 paths in the derivation closure. The worker verified those paths and the output, whose executable printed `Hello, world!` The controller copied all 8,204 reports. The producer and controller SHA-256 digests over the ordered query rows (ordinal and hex-encoded report) matched within each trial. They differed across trials.

* `cfe6ada8` produced `bedd2d328ecd9268f811d06174a74d9e9e0335982fe172e15c804b3835f3f7ca`.
* `19063d00` produced `2bb540fe1ff2feb58c970be1d760d3f774026dd0968fba8033769654ecda7932`.

At `8c3e722f` the driver observed the worker’s join record at 49.273475–49.311362 s. A subsequent read found the producer still open at 5,886 reports. The first seal observation was 66.428174–66.440056 s at 8,204 reports. This run verified the same output. After replaying the same form token, the latest run was still run 1. Its producer and controller digest was `81bd182499f3fc7f5184881cf19600ec95ab36dd52677be42683ee1979b74f1b`.

In two separate local Iets runs of the same projection, 183 of 8,204 JSON records differed only in `stats.wallMs` or `stats.allocBytes`. The production report decoder returned identical ordered reports. The cause of the VM digest differences remains unknown.

With single-transfer staging at `ae9ba070`, the VM selected the same derivation and output. The producer served exactly one successful GET for each of the 778 distinct archives, compared with 1,542 successful GETs for those same archives at `19063d00`. These are request counts. The driver observed the worker's join record before reading the journal open at 5,948 reports. The later seal covered all 8,204 reports. The {ref "worker-locality-checks"}[locality fixture] separately checks a missing source archive while the worker already has the bytes.

In each trial evaluation operation 17 and build operation 29 succeeded and released their charges. Replaying the form token returned the original run 1 with one successful build and the expected reported path. The gateway had no worker result route.

## Repairing a missing export

`scheduled-jobset-repair` serves the cache throughout. Across both evaluator API restarts, the capture and evaluator units must keep their systemd invocation IDs and main PIDs.

1. Withhold the signing key. The first report commits despite an unconfirmed export in the log. After API restart, HTTP 404 leaves both grants charged and the build launch unused.
2. Restore the key. Each invalid `--repair-publication` request leaves no `.narinfo` entries. Cases cover wrong authority, missing ordinal, changed operation token and unprotected configuration.
3. Enable `repairPublicationOnStartup` and restart the API. The {bpref "producer-publication-sweep"}[scan] must verify and populate the cache without changing the journal, citation, grants or charges. No build starts.
4. Verify the warm export on two exact manual retries. The worker imports and builds before discovery closes.

Requires explicit restart and surviving origin, journal and key. Periodic repair and evaluator host loss remain open.

## Gateway and worker observations

`lean-tests/NamedQueueGateway.py` uses the HTTP API, loopback gRPC and a provisioned derivation in a private store. The trusted case accepts direct worker success. File targets stay stable and each retained identity has one writable history.

:::table +header
* * Case
  * Required observation
* * First submission
  * HTTP 202 and a fresh receipt without retry. Replacement returns the same ID marked as replay.
* * Placement changes
  * Preserve the original grant. Two competing ledgers issue none, including one open before enrollment.
* * Ordinary native worker
  * Revisit the pending intent before the seal. One launch succeeds. Without whole-attempt quiescence evidence the retired claim stays charged after the seal.
* * Trusted claimant 19
  * Neither reported nor worker path while pending. After success the {bpref "scheduled-worker-result"}[worker path] appears before the seal and after settlement.
* * Output deletion
  * The cached observation survives.
* * Disabled route, claimant 18 only, stopped worker or restart without cache
  * Success and evaluator path survive. Worker path disappears. Final replay leaves one intent and one launch record.
:::

At `f45e9787` retry could mask a committed registration with a rejected first reply. Preparing queue metadata before registration permits a full binding check on fresh acceptance. A separate regression covered waiting for the seal despite completed Nix output.

A local copy of the detail branch used typed completions with and without a reported path. Only success requested an observation. Replacing winning assignment 17 with zero failed the check. This reader returned no result. The HTTP case requires a live worker observation.

# Competing destinations across hosts
%%%
tag := "scheduled-host-competition"
%%%

The opt-in `scheduled-jobset-competition` fixture submits two Perl jobsets. The controller hosts the gateway, queue and one gRPC authority listener per claimant. Two other guests each run an evaluator, direct worker and Nix daemon. Both jobsets offer both journals and builders, with opposite guests preferred for evaluation and realization.

The `DurableQueue.lean --highs` fixture compares identical snapshots from named mixed evaluation and realization registrations. In batches of 2, 4 and 8 requests with 3, 7 and 14 offers, first fit selects 1, 3 and 6 requests and HiGHS selects 2, 4 and 8. Reversing evaluator offers in the four-request case lets both select all four. The fixture offers alternate assignments with equal objective value and checks the returned descriptors, grants and slot loads. It times the planner callback and a separate validation replay. Queue wait and execution time need a running workload.

:::table +header
* * Condition
  * Required observation
* * FIFO after the first report, first build admitted but deferred
  * With both preferred slots held, HiGHS selects the only evaluator and builder whose demands still fit. The check matches each selection to its grant receipt and ledger entry. Journals and citations must agree with these assignments.
* * Same derivation in both stores, neither output present
  * One sweep entry produces the output only on the preferred builder. Further visits produce it on both.
* * Both tokens replayed after settlement
  * Registrations, intents, grants, launches, journals and results stay fixed.
* * Second builder stopped
  * Its observation disappears despite both stores having the output. The reported path remains.
:::

Each evaluator instantiates independently. The fixture trusts isolated links and successful direct returns for these closed commands. Transfer and host loss remain untested here.

# Comparing scheduled builds from both evaluators

In both opt-in comparisons Iets and `nix-eval-jobs` each use one guest, queue and writable Nix store across two revisions. Both receive identical inputs within each comparison, distinct from the {ref "evaluator-comparison-check"}[timing inputs]. The managed worker shares the evaluator’s store with independent capacity.

* Submit each revision’s Perl form by `curl`, then retry the token. Verify admission before launch and the exact producer command. After success, replay adds no run.
* Compare system, derivation and named output paths by segmented name and revision. Check selections against each journal’s own ordinals. Report order may differ.
* All reported derivations and outputs start absent. At dispatch the selected derivation is valid and both outputs absent.
* Each successful selection retains one intent and worker claim. Claims do not count Nix processes. Direct evaluations lack quiescence evidence, so both successful evaluation charges remain held per guest.

These fixtures cover neither separate builder transfer nor general evaluator equivalence or relative speed.

## Build after the seal

In `scheduled-evaluator-comparison` a third guest adds a fresh comment to each revision and creates an importing expression. The origin store supplies the reference path, NAR hash and size independently of HTTP. Tools, paths and placement are fixed.

:::table +header
* * {bpref "evaluator-input-staging"}[Input staging]
  * Required observation on each provider
* * Expected size increased by one byte
  * Root check fails. Both paths remain absent.
* * First trigger, cache offline through grant, then both metadata files but no payload
  * Archive request returns 404. Journal seals with `prelaunchRejected` and zero reports. Web API exposes the failure. No wrapper invocation or realization intent.
* * Failed dispatch
  * First dispatch retains the charge. Next dispatch records failure and releases it.
* * Archive restored, original form replayed, reconciliation and dispatch repeated
  * Rejection, binding, grant record and released slot persist through both successful revisions. A fresh trigger succeeds.
* * Successful grant
  * Both paths absent at grant. Staging into the daemon fetches the payload with HTTP 200. The wrapper finds both files and waits.
* * Cache stopped and connections refused
  * Recursive checks match origin hashes, sizes and references before the wrapper runs the evaluator.
:::

After the terminal entry, grant only `dev` of literal `early.job`. The two-segment sibling `early`, `job` stays unchanged and unbuilt. Across four builds the selected derivation and path change together. Each guest checks `nix-store --verify-path` and the bytes `one` then `two`, each with a trailing newline.

The four `scheduled-evaluator-timing` JSON records use guest `/proc/uptime` within one boot, in 10 ms ticks from just before first POST.

* `offsetMs` marks wrapper entry, evaluator pre-exec, validated post-seal intent, the point before `nix build` and the observed join.
* `windowMs` bounds SQLite visibility of the literal job’s `dev` report and seal. Each window spans the last negative query’s start through first positive observation, padded one tick per end and clipped at submission. One poll can see both.

Retry, manual scheduling, staging, cache shutdown and wrapper waits contribute to elapsed time. Evaluator cost and physical builder start remain unmeasured.

## Hold the producer open during a build

`scheduled-evaluator-comparison-overlap` preinstalls both revisions and selects `dev` for both changing jobs. One evaluator worker imports a separate file per job. A Linux file lease permits the first import and blocks the second. Reader PID, start time and evaluator cgroup membership must match across the build.

1. Before unblocking, the first build must finish, verify and release after joining. The API shows success with evaluation and run pending. The journal contains one unchanged report and no seal.
2. After release and seal, verify the original report bytes and intent again. Build the second report’s `dev`.

All eight builds passed. In all four trials the segmented name came first, producing `sibling-one` or `sibling-two` plus newline while the literal name’s import waited.

# Observing continuous scheduling
%%%
tag := "scheduled-live-comparison"
%%%

`scheduled-evaluator-comparison-live` preinstalls both revisions on each provider’s guest and reuses its store. Pages of 32 cover both names and 128 unselected jobs. Select `dev` only for literal `early.job`. Compare systems, derivations and named outputs by segmented name across all 130 jobs.

Independent reconciliation, evaluation and realization loops sleep 50 ms after each pass. Between submission and observation of both seal and join file, the driver issues no web requests or scheduler commands. It checks grants and output afterwards and retries after success.

Four `scheduled-evaluator-live` records use the preceding guest clock and polling bounds, adding intent and quiescence file windows. `openAfterDispatch` and `openAfterJoin` mean a fresh journal read after the Nix wrapper marker or join file respectively found no seal. A false flag leaves earlier overlap possible.

:::table +header
* * Revision
  * Iets open after marker
* * `e83923ed`
  * Both trials
* * `1aede85e`
  * First only. Marker and seal windows overlapped in the second.
* * `38786519`
  * Neither. All four provider trials sealed before the marker even with one tick of marker uncertainty each way.
* * `01765811`
  * Neither. In all four trials the intent window ended before the seal window began. Each Nix build marker (`offsetMs.build`) followed its seal window even with one tick of marker uncertainty.
:::

No `nix-eval-jobs` trial observed an open journal after the marker. Neither provider observed one after join. At `38786519` the longest interval in each submission → report → intent → marker → join sequence was intent to marker. Bounds spanned 1.63–1.74 seconds including scheduling and managed helper startup. The post-pass sleep sets no upper bound. The marker precedes Nix. Either overlap outcome passes. These checks establish neither simultaneous CPU use, physical builder start nor provider ranking.

# Transferring scheduled work between hosts
%%%
tag := "scheduled-cross-host-checks"
%%%

Checks cover {ref "scheduled-paired-live"}[live scheduling], {ref "scheduled-receiver-checks"}[receipt in a fresh store] and {ref "scheduled-niks3-checks"}[publication through niks3].

Per provider, two guests process two revisions of `demo/main`. One hosts the form, queue and managed builder. The other runs the managed evaluator and publishes derivation closures to a signed cache.

Two additional guests provide inputs. An empty replica copies each wrapper and payload over HTTP. The driver verifies both against origin records before shutting down the origin. Placement assumes a configured, synchronized replica.

## Gated admission and replay

:::table +header
* * Cut
  * Required observation
* * First POST
  * A loopback proxy reads HTTP 303, checks the redirect and confirms the sole registration’s run ID and token via read-only SQLite. Closing without forwarding bytes yields `RemoteDisconnected`.
* * Disconnect, web restart and replay
  * Run ID, token, scope, submission and binding match at all three cuts. Replay identifies the original run before producer start.
* * Evaluation grant
  * Profile matches. The evaluator lacks both inputs. The replica must serve both before its HTTP service stops.
* * Wrapper released
  * The evaluator’s copy verifies before execution. Neither path enters the builder store or signed derivation cache metadata.
:::

## Selection and web observations

Both names select `dev`. The two segments `early`, `job` use floating content addressing in revision one, the literal `early.job` in revision two. Both `dev` and `out` paths must remain null in the floating report and citation. The worker descriptor specifies no expected path. The other job has distinct known paths.

:::table +header
* * Field
  * Evidence
* * `reportedPath`
  * {bpref "scheduled-report-path"}[Admitted report], successful build and exactly one matching absolute output path. Null while pending and for floating outputs even after retention.
* * `outputPath`
  * Observed worker `dev`, including the floating result. No `resultWorkers` in the shared-slot case. Other variants query local claimant 19. One second covers optional calls per detail request, excluding database and page latency.
* * `publication`
  * Null in all variants.
:::

With inspection enabled, retry JSON and HTML independently. Each must show both results together, with HTML labeling worker observations without promising availability or retention. Stop the worker after replay. History and latest success persist. Here and in the shared-slot case worker paths are null. HTML shows both derivations and labels only the known `dev` as evaluator-reported. Neither display may expose unselected `out`. Perl tests check escaping and suppress reported paths for pending or failed builds.

## Controlling the order of evaluation and dispatch

A file lease blocks the second import. While the same reader waits, require exactly one report in the open journal, a matching realization intent and a charged evaluator.

* `scheduled-jobset-comparison` and its {ref "scheduled-niks3-checks"}[niks3 variant] require first-build success and release of independent capacity before unblocking.
* `scheduled-jobset-comparison-highs` keeps Iets and independent capacity on both stacks. Only the second queue calls HiGHS over gRPC. Check the planner mode, each fresh remote decision and the submission receipt for evaluation and both builds at each revision. Require equal derivations, reported paths, resolved outputs and verified closures for each segmented name. Each request has one placement, so this checks dispatch and retention under substitution. The competition fixture exercises placement choice.
* `scheduled-jobset-comparison-producer-recovery` uses spare capacity with both evaluators. After the first build is retained and both reports seal in revision one, flush the guest disk and crash the producer before the queue releases its charge. Replay the POST through the surviving controller and verify the retained closure. Reboot with the original journal, store and cache. Check the authority, histories and managed exit, release the grant and build the sibling without relaunching evaluation. Revision two must use the same URL and released capacity. This cut requires a joined producer and surviving disk.
* `scheduled-jobset-comparison-shared-slot` requires a pending build after reconciliation and attempted dispatch. No grant, launch or derivation metadata request may occur. Evaluation must release the slot after unblocking and before either build. Build order is free.

## Observing live cross-host scheduling
%%%
tag := "scheduled-paired-live"
%%%

`scheduled-jobset-comparison-live` uses independent capacity. Inventory the builder before POST. Check the redirect. Replay after success. Three independent services reconcile, evaluate and realize, each sleeping 50 ms after a pass.

Each job forces 500,000 SHA-256 iterations without a lease or FIFO. The replica stays online from before submission through seal. After both settlements, check both input requests, stop replica HTTP and verify the closure.

`HYDRA_PAIRED_LIVE` records first observations in whole milliseconds from just before POST on the driver’s monotonic clock. Polling and network delay preclude direct comparison with {ref "scheduled-live-comparison"}[guest timestamps]. Each new wrapper line or quiescence file triggers a journal read. Match selection to operation, report bytes and ordinal. Match digests to command and join evidence.

:::table +header
* * Observation
  * Meaning at the subsequent read
* * `prefix-open`
  * Sibling report absent.
* * `both-open`
  * Both reports present without seal.
* * `sealed`
  * This read alone leaves marker and seal order unresolved.
* * Held units and `chargedTogether`
  * Sampled reservations. Polling can miss overlap.
:::

Each request records `builderOrder` after matching the cold selected output, its builder log and the joined command. The wrapper appends before invoking Nix. The selected job has finished by quiescence. Use this order within one invocation, attempt and generation.

* `before-seal` requires an open journal read after observing quiescence.
* `after-seal` requires observing seal, then reading the append-only command log while the wrapper line is still absent. `lastAbsentScan` records when the driver began the last scan without that line and whether seal was already known. It is null if the first scan saw the wrapper.
* `unknown` includes a wrapper first seen after seal without a scan proving absence after seal. An open read after the wrapper alone also leaves the builder start unresolved.

These observations order execution relative to seal. They give no physical start timestamp. Millisecond ties preserve the order of the driver’s checks.

Settlement is required. Overlap, CPU and memory use and relative performance remain unconstrained.

At `01765811`, evaluation and realization reservations overlapped in all four provider and revision combinations. All eight selected builds had `builderOrder` equal to `after-seal`. Both receivers verified the selected closures offline after worker shutdown.

### Compare queue wake policies
%%%
tag := "scheduled-wake-policies"
%%%

Run `nix build -L --no-link .#checks.x86_64-linux.scheduled-jobset-comparison-wake`. Two independent deployments use Iets with the same two revisions and selections. One polls and the other enables file hints. The check requires these observations in each deployment.

* Drop the confirmed trigger reply, restart the gateway and start only the reconciliation driver. The first request must hold one evaluation unit before any producer or builder launch.
* Verify the base shell closure with the worker’s trust settings and require a signature on every path. Only then mark the controller disk to skip reloading the same VM image’s unsigned store registrations on reboot.
* Flush the controller disk and crash the controller VM. Keep the producer and input replica online. After a new kernel boot, verify the closure again under the original settings. Compare the SQLite registration, request, grant descriptor, ledger identity, charge and service settings with the originals. Restart the gateway and worker and observe the same pending run at the Perl URL before starting the live drivers. Elapsed samples include the reboot.
* Finish the original request before replay. Submit the second revision through the same ingress and read both exact historical results. A mismatched epoch with the original invocation must return 404. Compare reports, realized paths and closures across the two policies for each revision. Verify the selected closures at the separate receivers after worker shutdown.

At `c26b7257`, the VM test passed in 346.81 seconds. Both controllers recovered the original pending grant for request 1, generation 0, operation 17, with one evaluation unit still held. Replaying the first trigger after the second revision left run 2 current. Both historical reads matched the original results in each deployment, and both crossed requests returned 404.

The driver observed overlapping reservations in all four runs. All eight selected builds had `builderOrder` equal to `after-seal` and released their grants. Both receivers verified the matching selected closures after worker shutdown and garbage collection.

Each controller recovers its own disk. Switching a live journal, surviving a torn commit and consuming a particular file hint require separate evidence.

## Checking the selected results

### Build evidence

* Both signed derivation closures include the shared direct prerequisite. Its output lacks cache metadata. While the shared slot blocks dispatch, neither prerequisite path is present and no metadata request targets its derivation.
* Check grant and worker admission per build. Before each gated dispatch the builder lacks that derivation, evaluator-created input and known outputs. Prerequisite derivation and output must be absent before the first dispatch and valid before the second. Live runs use the pre-submission inventory for cold paths.
* Check HTTP requests for both derivations and input, imported closure against origin, prerequisite bytes and build log, job log marker after reading both inputs, and both outputs. In the gated niks3 fixture, retain one internal JSON trace per scheduled Nix build command. The first command must start the shared derivation and its own selected derivation locally. The second must start only its own selection. Follow the resolution event for a floating derivation. Match activity IDs to stops and compare completed goals to the pinned Nix client’s build and resolution counts. Require the joined success report as well. These counts cover the client’s observed activities within those commands. Other fixtures do not measure prerequisite build counts.
* Joined commands must report only the selected derivation’s `dev`. For floating outputs, query `nix store build-trace info` offline with builders disabled. Both keys must identify one resolved derivation with distinct recursively SHA-256 addressed outputs absent from the initial inventory. Match `dev` to the worker report. In the niks3 fixture also compare both eventual output names against direct directory listings, including unregistered entries and dangling links, taken on the evaluator before submission and on the worker before dispatch.

### Protection and independent comparison

Set `managedNix.retentionDirectory` to an absolute path for {bpref "named-output-handover"}[output protection]. Disable `keep-derivations` and `keep-outputs`.

:::table +header
* * Check
  * Required observation
* * `--out-link`
  * `result-dev` is the sole root for `dev`. Wrong assignment leaves it intact. Nix refuses deletion.
* * Unselected output
  * Deleting the first handover’s `out` per revision preserves the selected closure.
* * Matching `--retain-named`
  * Sole root `dev` and expected closure. Registry link replaces provisional link. Entire closure excluded from collection before and after. Collection during replacement remains untested.
* * Timing
  * With spare capacity and gated imports the first retention precedes the second import. Live handovers follow seal and both settlements.
:::

After both scheduled builds the evaluator still lacks the prerequisite output. It builds each `dev` directly without substitution or remote builders. Floating traces must recover both paths. Each selected closure has exactly three paths. The output directly references its input file and the shared prerequisite output. Compare paths, NAR hashes, sizes and references at query time.

Verify each producer’s executable, arguments, exit and report count. Providers must agree on the prerequisite, reported derivations, output mappings, realized paths and selected closures by segmented name regardless of order. Both derivations and both jobs’ realized paths change across revisions.

### Registration and collection

1. After first success change source, gateway profile mapping and evaluator publication profile. The jobset shows the new source while the latest run retains the old one. Replaying the first token preserves that run and stored records.
2. Submit a fresh token at the same URL. Both runs share one scope and retain distinct sources and profiles. After second success the original token still identifies the first run. The second stays latest through reconciliation and both dispatch commands. Runs, reports, citations, grants and launches remain intact.
3. Require four distinct retention references. Reject a sibling’s reference. Collection removes original derivations and remaining `out` paths. Verify each selected closure before retry with the original references and check scheduler history remains unchanged.

## Receiving the selected closures
%%%
tag := "scheduled-receiver-checks"
%%%

In each comparison shut down each provider’s evaluator before receiver startup. The fresh receiver lacks all four selections, dependencies, derivations and unselected outputs. Disable local and remote builds and configure no substituters.

:::table +header
* * Scenario
  * Required observation
* * Signed HTTP cache without signer’s public key
  * Nix rejects verification of the shared input-addressed prerequisite.
* * Public key and trusted worker receipts
  * Reject swapped worker references before transfer. Cache trust alone cannot bind jobs. Save each receiving JSON report with a distinct destination reference.
* * Worker stopped and cache unreachable
  * Collection removes an unrooted control. Before retry, verify offline against worker and direct builds by path, NAR hash, size and references. Derivations and unselected outputs stay absent.
:::

The {bpref "named-receipt-recovery"}[operator] runs `--receive-named` outside the browser workflow. The {ref "scheduled-niks3-checks"}[first niks3 selection] instead uses gRPC coordination and Nix cache retrieval.

* `--observe-received` rejects swapped destination references and altered prerequisite sizes.
* `--recheck-received` compares the {bpref "saved-receipt-recheck"}[saved report] with original worker evidence. Reject a sibling report or changed prerequisite size even with the correct reference.
* On valid input both return the same receiving reference with a changed tag. Removing one receiving root preserves verifiable bytes. Both must refuse active retention without restoring the link or changing the binding. {bpref "named-receipt-transfer"}[Receiving evidence] concerns the current observation. Tags alone cannot authenticate earlier reports.
* After this root loss, collect again offline. The selected output and its private input disappear. Both commands must still refuse active retention. Verify the sibling’s closure including the shared prerequisite and both later selections before rechecking their saved reports.

## Publishing selected outputs through niks3
%%%
tag := "scheduled-niks3-checks"
%%%

The opt-in `scheduled-jobset-comparison-niks3` fixture repeats gated spare-capacity runs for both providers. After worker retention and collection each controller starts niks3 with local PostgreSQL, disposable RustFS storage and guest-generated credentials.

After the newer run completes and the evaluator stops, issue the first retained `dev` of the first `demo/main` run. `--issue-named` takes the original trigger, invocation, segmented name, worker report and reference, local registry and ledger configuration, pinned history, scope and receiver.

* Both `["early.job"]` and `["early", "job"]` have positive reports. Swapping names while retaining the receipt must create neither order nor issuance record at a fresh path.
* Make `order.json.new` a directory. Require failure with a saved record and no export. Remove the directory. Reject the same job’s second trigger and invocation, which select a different path.
* Remove the request and receipt files. Run `--resume-named`, delete the export and resume again. Require identical exports and an unchanged record. Reject an order without its record.
* Exact issuance retry preserves both files. Changing receiver fails without modifying them. Check issued fields against the original receipt and full admission descriptor.
* Copy the order to the receiver. `--serve-named-receiver` uses its own route, public key and retention directory. Trust provisioned inputs and isolated links. For these scheduled orders, the controller alone uploads.

Probe the niks3 HTTP read proxy with `curl`. Each positive response must identify the expected `StorePath` and include a line beginning `Sig: outputs:`.

:::table +header
* * Cut
  * Required observation
* * Before publication
  * HTTP 404 for every path across four closures.
* * `--deliver-named` wrapper fails after successful `niks3 push`
  * Both records pending. Receiver has no selected paths. `--check-named-delivery` fails. HTTP 200 only for the first closure.
* * Three more uploads
  * HTTP 200 for all selected paths. Derivations and unselected outputs return 404.
* * Retry the same order, blocking the Iets sender’s confirmation write
  * The Iets receiver records the exact order and report. The sender receives the reply but cannot save it.
* * Limit the second listener to the size of its exported order in bytes
  * For `nix-eval-jobs`, the probe and installation requests fit, as does the reply requesting upload. The receiver saves its report, then rejects the oversized confirmation with gRPC status 8.
* * Stop the cache and restart each receiver at its original limit
  * On each run the sender record remains byte-for-byte pending after two publisher calls. Delivery and check each return a fresh observation of the original receiving reference without a third publisher call.
:::

*Damaged dependency.* Before the pending `nix-eval-jobs` retry, bind a different file of the same length over the shared dependency in the receiving guest. The selected output alone still verifies. Its root link and recursive registration metadata still match, but Nix and the receiver’s local `--recheck-received` both reject the damaged dependency. Require the live probe to return gRPC status 14 and leave both records and the publisher count unchanged. Remove the mount, verify the complete closure and retry with the cache still offline. This checks a stable fault visible to the verifier. It assumes an honest local Nix store and gives no protection against changes between checks.

After automated installation the receiver has the first selected closure. Paths unique to the other selections are still absent. Deliver the remaining outputs manually before stopping the cache.

*Same output, different histories.* Before retrying the pending Iets delivery, keep its receiver online with niks3 stopped.

1. On the second controller, match the segmented job name in invocation one. The descriptor, claimant, output path and closure must agree. The ledger history, scope and source retention reference must differ.
2. Issue a second order for the first receiver. The first receiver must refuse the probe. The publisher stays idle and no new receiving record or root appears. The first sender stays pending and its receiver’s confirmation stays unchanged.
3. Delete the first controller’s exported order. Require `--resume-named` to reproduce it byte for byte before retrying delivery.

Each issuer checks its own registration and worker evidence. The receiver trusts its provisioned order and channel and cannot inspect either ledger. A later scheduled run producing the same output within one history remains untested.

During the overlap, two controllers, one evaluator, one receiver and the input replica have a combined 11,776 MiB of configured guest memory, plus host overhead.

Grant IDs, slot holds and build log stay fixed. The {ref "scheduled-receiver-checks"}[offline checks] cover the first receipt after controller shutdown.

*Timer retries.* With niks3 offline and the receiver restarted, keep the original sender pending and give `--reconcile-named` only a sibling order. The timer confirms the listed sibling. It skips the saved report on a later pass while the omitted order stays pending.

Expand the inventory to include the original order and a copy with a wrong assignment. Keep the original confirmation write blocked. A checked pass skips the sibling and reports two unresolved orders. Restore writable storage. The timer saves the original order’s confirmation exactly once, with a fresh tag and the same receiving reference and closure. After the receiver stops, a later pass skips both saved confirmations and leaves the wrong assignment unresolved.

The timer reports the supplied inventory. Discovery of all orders and current availability after a saved confirmation require separate evidence.

*Historical receiving observation.* The second controller uses the {bpref "named-publication-index-read"}[protected ACKs] from this timer scenario. The fixture deliberately restores a pending ACK to test recovery. Production deployments must preserve the first confirmation against rollback.

Keep the second evaluator guest available with its evaluator and cache services stopped during issuance. Reopen the evaluator on its original journal. Keep the original managed worker through collection and check that its service invocation stays the same. Configure the gateway with both first-run ACKs and only the first selection’s trusted listener. Use the original epoch and invocation to check the historical JSON and HTML.

* With only the sibling confirmed, both paths remain worker observations. The sibling’s listener serves a different order.
* After the timer confirms the selected order, require {bpref "named-publication-read"}[current retention] only for its output. The other job has the same dotted spelling.
* Stop both listeners. Both worker results must remain visible without a receiving claim. The latest run and the recorded grants, launches, reports and build log must remain unchanged.
* Stop the worker. Both the latest and original runs must still succeed with their evaluator literals, without worker paths or publication.
* Start a new invocation of the same managed worker service against its original SQLite ledger. Leave both listeners down and direct retained observations disabled. Require both historical worker paths to return without publication.
* Reopen only the first receiver with its original order and trust key. Require the {bpref "scheduled-publication-observation"}[historical display] to regain exactly the first receiving claim. Compare both ACKs, their protected associations, the receiver record and the worker and gateway configurations before and after recovery. The publisher must still have exactly two calls.

*Both revisions through Perl.* The Niks3 VM passed at `05e36f51` with the cold-store activity checks enabled. Capture the responses consumed by the mounted Perl client. For each revision require the form token to reach the gateway twice, with a durable acceptance followed by replay of the same run ID. The first browser redirect is dropped after registration. The replacement gateway must recover it from the original history.

After worker replacement, follow the same segmented job on both runs. Compare the protected registration and report citation to the original SQLite rows, the order to the managed launch and the received closure to the independent direct build. Each listener serves one order. Provision the second order before manual installation, then reopen it and obtain confirmation with niks3 offline. For each run check the JSON from the very GET rendered by Perl against its epoch, invocation and source. Identify the HTML row by the encoded selection link and require its worker, output and destination. The sibling must stay a worker observation.

On the first run, replace only the report in a separate ACK copy with the Iets receiver’s genuine confirmation for the same job, output and closure under a different trigger and ledger. Require the read-only sender check to reject the receiving reference. Both worker results must remain visible without publication. Restore the original confirmation and require publication again on the same live route. Compare the launch logs, grants, attempts, reports and publisher count across these reads. The two histories are independent and the fixture makes no simultaneous observation across revisions.

At `e3fb2334`, a replacement reported neither worker result despite successful evaluation and retained artifacts. Its sweep visited unsettled bindings and observation required a local entry. The {bpref "managed-retired-observation"}[managed fallback] now checks a scoped winner and protected quiescence evidence after a cache miss. That evidence records past work. Only the separate receiver check can restore a receiving claim.

## Compare direct delivery with the same four cached selections
%%%
tag := "scheduled-direct-checks"
%%%

Run `nix build -L --no-link .#checks.x86_64-linux.scheduled-jobset-comparison-delivery`. This variant adds one cold guest to the {ref "scheduled-niks3-checks"}[niks3 comparison]. Use the Iets controller’s retained results for both segmented jobs at both revisions. Wait for the first receiver to retain all four selected closures and stop niks3. Keep the delayed sibling and original worker grants, build log and source registry.

On the controller and new guest, run the {ref "check-delivery-channel"}[delivery channel] with separate test certificates. Pin each guest’s public certificate at its peer. The disposable guests used root-run proxies without a chroot and assumed trusted local processes. Sign the selected closures on the controller. Trust that signing key on the new guest’s dedicated untrusted Nix daemon and listener. Disable substitution. Check that all selected paths, derivations and unselected outputs start absent.

For each original worker reference and receipt, issue a new order bound to the direct guest. For the first two jobs compare the cache orders field by field, allowing only the receiver and its directory to differ. The other cache imports used the receipt directly. Before each direct delivery check that its selected output remains absent. Compare both retained reports with the worker evidence for the exact roots, NAR identities, sizes and references. Require separate receiving references and a sole managed root. Check the original grants and build log again.

Stop both channel processes and the import daemon. After shutting down the controller and checking the cache receiver, run the same {ref "scheduled-receiver-checks"}[offline collection and root loss checks] on the direct guest. The two receiving stores must independently retain each selection through collection and preserve the sibling after losing one root. The {ref "check-delivery-routes"}[stream interruptions and handoff cuts] use separate isolated stores.

This VM passed at `fd4f936f` in 392.32 seconds on x86-64 Linux. The four selected output paths, NAR identities and references agreed across the two receivers. The `delivery-channel` and `delivery-routes` checks passed at the same revision. Continuous availability across authority loss remains a separate obligation.

At `ef30db152` the `scheduled-jobset-comparison-delivery` test passed on x86-64 Linux in 600.76 seconds (Nix store path hash `63a2rfs5v14x6m4yq0wam99701i3i0p3`). From 597.57 to 599.57 seconds the `nix-eval-jobs` receiver exercised the packaged {bpref "named-family-command"}[family command] after sender shutdown. It refused a different key, an acknowledgment paired with another job’s issuance and a selection mixing both jobs. The approved policy retained only the sibling job’s selected `dev` output. After the driver unlinked the original member root and ran garbage collection, the family root alone protected that output. The old member check failed. A fresh worker process reported `existing` and returned the same family reference, root and closure with a new observation tag.

## Which headless request published the selected output?

At `9ad10f01` the Niks3 comparison passed the {ref "remote-managed-headless"}[managed remote case] and the separate foreground refusal below. The CI client used Python gRPC and the public ingress schema without a Nix plugin. The controller held the only queue files. A separate executor staged the signed derivation and input. The selected `dev`, unselected `out`, input and derivation were initially absent there and at the receiver. Output substitution was disabled.

* *Registration and admission.* Reject a caller-supplied destination. Discard the successful Submit reply at the client. After ingress replacement recover the key through Observe, replay Submit and check the held grant. Replay again after release and after worker and authority process replacement. A fresh scheduler pass must leave one Nix build invocation for this request.
* *Attribution.* Check the managed decision and joined report, then hand the provisional root to the exact retention key. Independently submit a second token for the same derivation and output. Its own selected closure matches, but its receipt and reference fail issuance for the first request. A changed receiver also fails. Retry correct issuance after deleting the export and require identical bytes.
* *Publication.* Give the executor the disposable upload credential and provision the order independently on the receiver. Limit the listener reply so the receiver records the complete closure before the confirmation fails. After listener replacement with the cache offline, retry the pending order. Require the original receiving reference and one publisher call. After executor and controller shutdown and receiver collection, recheck the selected output and its dependency. Both controls stay absent.

The operator invoked retention, issuance and delivery. The public ingress reported the queue decision and charge. This test discards a returned registration reply and suppresses a receiving confirmation. Recovery of a lost launch permission and replacement after loss of the executor disk remain separate obligations.

## What survives a foreground worker shutdown?

The Niks3 VM passed at `30093048`. The sole eligible foreground executor lacked the derivation, the selected input and both outputs. It checked the signed cache closure and built `dev` locally under the named authority’s grant. While the worker was live, replay and another consumer step left one Nix build and one builder start.

After the worker, authority listener, planner and cache stopped, restarted ingress recovered the same successful assignment and released charge from the surviving SQLite histories. This is a status observation. Issuance refused the grant because it lacked a retired managed claim.

## Checking the delivery adapter in isolation

* `lean-tests/NamedRetention.lean` uses SQLite and simulated execution records. {bpref "named-delivery-worker-read"}[Issuance] reads the original grant after settlement. It rejects wrong claimants, another generation’s reference for the same output, released bindings and replacement grants. Replacement can still justify worker retention. With a synthetic citation and two grants for one closure, recovery must reject a changed invocation and fail once the original hold ends.
* `lean-tests/NamedDeliveryGrpc.lean` in `lean-laws` needs no listener or store. With artifact and nonce fixed, the {bpref "named-delivery-echo"}[decoder] rejects an old confirmation after reassignment. Oversized replies fail after simulated installation. A fresh probe succeeds without publication and a read pinned to the recovered reference gives a fresh observation.

For regeneration, build `protocGenLean4Grpc` from pinned `lean-grpc`. Set `PROTOC` to the Nix-provided protobuf compiler and run `bash packages/store/implementations/delivery-grpc/HydraDeliveryRpc/NamedDelivery/regenerate.sh` from the repository root. The script adapts the final namespace terminator to Lean.

# Evaluation shards
%%%
tag := "check-shard-recovery"
%%%

`evaluation-shards` uses two guests, two pinned Iets chunks, native evaluator gRPC and one store-resident source. The fixture supplies the partition and snapshot.

:::table +header
* * Scenario
  * Required observation
* * Independent protobuf client
  * Exact bindings. Check reported derivations in both daemons. The left evaluator realizes `debug` while the right stays open.
* * Right evaluator killed
  * Restart replays the exact unsealed prefix. Start a fresh configured attempt directly.
* * Unsplit reference
  * Compare segmented names, derivations, named outputs, systems and expected diagnostic. Jobs and diagnostics carry advisory Iets readings.
* * Lean driver generates and reads profiles on both guests
  * Distinguish equal child attempt numbers across authorities. Explicit pure evaluation overrides ambient impurity. Changed claimed origin blocks Start before journal insertion. The peer still replays.
* * Right producer reboots, then loses its journal
  * Recover the exact sealed page with disk retained. After journal removal, the same call reports absence and the typed checkpoint still has an open obligation. A new right attempt agrees with the whole run and preserves the first citation.
:::

At `a9a0fdaf` all eight VM cases passed. The SQLite driver checked the exact five checkpoint entries before replacement and eight afterward, including the first citations and final frontier. It submits observations obtained from the evaluators to the typed authority. This checks the configured trace. The separate `ShardRestart.lean` check used the same packaged interpreter and SQLite. An attempt omitted from the roster was refused, and the checkpoint stayed empty.

{bpref "distributed-evaluator-refinement"}[General correspondence] also requires scope and coverage evidence. Separate pinned probes found disagreements from changed relative argument files, ancestor errors in another partition and aggregate constituents across shards.

## Recover a partial inventory

* `iets-inventory-journal` runs the patched collector unsplit and on both slices. Opt-in output adds one inventory per observed branch while preserving job and diagnostic rows.
* {bpref "iets-live-inventory-capture"}[Direct Lean capture] checks SQLite visibility before terminal append. Replay preserves bytes, ordinals, Unicode names and partition ownership. Changed command or authority conflicts. Row exhaustion leaves the prefix open.
* {bpref "iets-mixed-profile-admission"}[Mixed evaluator] loses the first Start reply. Retry after the leading inventory settles the original SQLite grant with both physical rows ordered. Foreign operations and managed terminal envelopes leave the charge held.
* Reopening the controller against the {bpref "iets-mixed-inventory-journal"}[same journal] preserves the positive ordinal and refuses closure on contradictory inventory. This driver check needs neither VM nor Nix daemon.
* Mock readers skip idle wait on stop during an empty page. Coordinator cancellation covers running and queued readers. Queued readers never start. Remote authority and in-flight deadlines remain separate.

## Resume the gateway at a new listener

`sharded-jobset-gateway` runs a gateway and two native Iets services with independent daemons in one guest. Each derivation resides at its producer. A third private store realizes selections under a shared one-slot quota.

:::table +header
* * Scenario
  * Required observation
* * Right producer gated
  * Left artifact usable. Replacement gateway finishes after unblocking without browser replay. Second trigger retains profiles with a fresh operation. Count launches per attempt.
* * Zero replay budget
  * Both producers finish. HTTP identifies blocked replay and pending evaluation. No SQLite parent seal. Restart with one row per pass closes the same run despite a two-row child. Check both launches and final checkpoints.
* * Three SQLite processes
  * Resumed one-row ranges equal whole replay. Reject changed sources, terminal counts, policy versions or frozen reports. Expired or inaccessible journals supply no child witness even at a finished checkpoint.
:::

Both `sharded-jobset-gateway` and `sharded-inventory-gateway` change ports during an open parent. An empty replacement journal with the exact profile records zero attempts as the peer settles. A second replacement has a copy of every report and the same attempt and terminal count. Change one operation byte in its source. After observing reads of the changed journal, check that the historical HTTP run is pending, the left scope remains open and the parent has no seal. The first successful build keeps its output path. Reattaching the original SQLite journal preserves the original registration bytes, realization key and canonical report and seals without relaunch. Mixed mode retains a shared evaluator grant. Fresh triggers use the new route.

A separate run in `sharded-jobset-gateway` leaves the original left journal offline. With ordinary unreserved evaluation and the right scope settled, use {bpref "web-shard-replacement"}[explicit reassignment] to replace the left authority at epoch one. The new protected journal must finish attempt three under the original invocation, operation, profile and artifact origin. Check the second assignment epoch and the exact source of that attempt. Stop both evaluators and reopen the gateway. The historical run still succeeds. Replaying the trigger preserves the first realization key, report bytes and worker path. This test depends on the surviving gateway registry and origin store.

* Independent Lean processes and SQLite connections recover the exact shard frontier. Race two claims. Replacement during certificate verification fences old settlement.
* Kill the SQLite writer immediately before commit with the early intent already registered. A concurrent reader and reopened process see the original obligation and early realization key. Exact retry installs both successors and receipt together.

## Replace one producer without accepting a late report

The {bpref "numbered-iets-replacement"}[numbered replacement] check uses separate Lean processes and SQLite producer journals.

* Reassignment after verification blocks admission of the old report. A compatible successor preserves the first realization key and origin. Returning to the original worker requires a third distinct journal attempt.
* The old journal still accepts appends. Its reservation stays charged through parent seal. While both slots remain occupied a third reservation fails. With all evaluator routes unavailable the controller recovers the seal and first report receipt.
* SQLite races exact and conflicting positives, preserves first citation through replacement and reconstructs registration after lost write or reply. Four independent Lean processes reject incomplete replay and uncertified diagnostics, recover historical seal receipts and preserve uncertainty under partial failure.

For simulated SQLite events with a supplied coverage certificate, an empty seal at the correct attempt but wrong source leaves the name unknown. The provisioned source and attempt pass.

For a finite request with no eligible result, missing replay evidence, unresolved routing or insufficient bounds keep the request open. Exact bounded replay retains the unmet reason and citation. Another process replays the receipt without the checker. The unreported requested name remains unknown.
