import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Verification" =>
%%%
tag := "verification"
%%%

Choose a question below or go straight to {ref "verification-commands"}[the Linux test runner]. For a quick check of one boundary, start with {ref "verification-focused"}[an individual target]. The full release comparisons and multi-host failure tests need separate runs.

:::table +header
* * Operational question
  * Where to look
* * Can I use a report while evaluation is still open?
  * Check {ref "check-open-producer"}[the first build] and {ref "check-journal-replay"}[replay after producer failure].
* * Do the two evaluators agree?
  * Start with {ref "evaluator-comparison-check"}[small snapshots] before comparing {ref "full-release-streams"}[full Nixpkgs streams].
* * Did a retried form start a second run?
  * Follow {ref "check-browser-replay"}[the trigger receipt] through {ref "check-concurrent-gateways"}[gateway replacement].
* * Can a cold worker build and deliver the selected output?
  * Trace {ref "scheduled-cross-host-checks"}[the handoff], then check {ref "scheduled-receiver-checks"}[the receiving store].
* * Why did the scheduler choose that worker?
  * Compare {ref "check-planner"}[planner replies], {ref "check-load"}[measured demand] and {ref "worker-locality-checks"}[missing inputs].
* * Did choosing the warmer store reduce cache traffic?
  * Compare {ref "warm-transfer-checks"}[cache traffic] separately from {ref "warm-pressure-checks"}[activation under load].
* * When can another job use the slot?
  * Check {ref "check-managed-settlement"}[descendant exit] and {ref "check-grant-retry"}[the recovered reservation].
* * What survives losing a writer?
  * Separate {ref "check-promotion"}[database promotion] from {ref "kubernetes-failure-checks"}[client-visible recovery].
:::

Lean checks the definitions and theorems attached to each Blueprint card. The standalone `lean-laws` check runs finite scenarios for reconciliation and placement and elaborates examples of availability, evidence demands and completion choreography.

NixOS fixtures exercise particular executions with real stores, databases or gRPC peers. Correspondence with the abstract models remains an obligation wherever the Blueprint leaves the adapter proof open.

# Reproduce the checks
%%%
tag := "verification-commands"
%%%

Run from the repository root on x86-64 Linux. Set up the temporary directory once for the commands on this page.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
```

The Linux workflow builds the manual and runs the grouped suite below. The runner needs access to KVM for the {ref "integration-test-backends"}[guest failure tests]. A single build job can start several guests concurrently. Allow room for the host in addition to 12 GiB of guest memory for `kubernetes-cluster` or 8 GiB for `kubernetes-managed-builders`.

```
nix build -L --no-link .#hydra-design-manual
bash scripts/test-lean-linux.sh
```

The runner snapshots the Git flake once and evaluates groups of guests separately to limit memory use. All groups share the same packaged runtime.

The runner lists the standalone and VM checks in one place. The standalone checks live in `lean-tests/` and `subprojects/nar-transfer/`. VM definitions live in `nixos-tests/`. Interpreted Lean fixtures use the compiler and modules from `hydra-lean-runtime.lean`.

The manual package runs the native Blueprint checker, then `scripts/check-blueprint-graph.cjs` against the generated site. The second check follows every claim to its local anchor, verifies the preview association and rejects cycles or missing graph nodes. A valid graph can still contain open specifications. Inspect the prose backlog and the prerequisite frontier of the guarantee under review.

## Integration test backends
%%%
tag := "integration-test-backends"
%%%

The NixOS test driver runs QEMU guests defined by `nodes` and systemd-nspawn containers defined by `containers`. On Linux, the QEMU fixtures use KVM. Separate guest kernels make a powered-off listener, a crashed data writer, and the Kubernetes container runtime and networking part of the tested failure domain. The ingress fixtures exercise receipt recovery through a stable address while the authoritative history remains available.

An all-container HAProxy run also exercised the application exchange and listener process loss. That fixture used distinct unit names for its listeners. The container backend shares the host kernel and needs a builder with `uid-range` support. It is a faster option for proxy and service-level checks where the host kernel and namespace isolation are outside the claim. The startup and failover of real Kubernetes pods and the whole-guest outage checks use QEMU. [Pinned NixOS test driver manual](https://github.com/NixOS/nixpkgs/blob/c8885d2a398f53541d10ffc942829889bb43c941/nixos/doc/manual/development/writing-nixos-tests.section.md#test-machines-ssec-nixos-test-machines)

## Check one component
%%%
tag := "verification-focused"
%%%

To build the production executables independently, run `nix build -L --no-link .#hydra-lean-runtime.production`. That target skips the fixture executables and interpreted fixture modules.

Run `nix build -L --no-link .#checks.x86_64-linux.lean-laws` for the standalone journal, recovery, allocation and publication checks. To run the collector and mixed-journal check on its own, use `nix build -L --no-link .#checks.x86_64-linux.iets-inventory-journal`.

To run one target from `scripts/test-lean-linux.sh`, substitute its name for `lean-laws` in the command above. A fixture described inside a check may share its parent target. See {ref "local-injected-checks"}[local fault injection] for examples.

On Linux, run `python3 nixos-tests/test-lease-gate.py "$TMPDIR"` in the pinned development environment. The temporary filesystem must support file leases and `/proc/sys/fs/lease-break-time` must exceed 15 seconds. The helper's six cases cover both import orders, a lost or replaced reader, a lost lease owner and a timeout.

## Choose an opt-in run

The following targets run separately from the grouped suite. Choose one command at a time. Budget for the host and image layers in addition to guest memory. A Nix cache hit reuses earlier observations.

### Build directly or schedule a jobset
%%%
tag := "check-jobset-commands"
%%%

The {ref "iets-grpc-direct-check"}[direct Iets test] needs two guests with 2 GiB each. The {ref "local-scheduled-checks"}[local launcher] exercises the scheduled web path.

```
nix build -L --no-link .#hydraJobs.nixosTests.iets-grpc-direct.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.local-scheduled-hydra.x86_64-linux
```

Follow {ref "scheduled-web-checks"}[a form submission] or compare {ref "scheduled-host-competition"}[two destinations]. The three competition guests allocate 7 GiB in total.

```
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-competition.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-shared-slot.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-repair.x86_64-linux
```

### Compare evaluators and transfer the results
%%%
tag := "check-comparison-commands"
%%%

Compare {ref "scheduled-live-comparison"}[evaluation and scheduling] first. For end-to-end delivery choose a {ref "scheduled-cross-host-checks"}[cross-host comparison] below.

```
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-evaluator-comparison.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-evaluator-comparison-overlap.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-evaluator-comparison-live.x86_64-linux
```

Each cross-host comparison defines eight guests. After the input origin shuts down, the providers run in succession alongside the input replica. Allow 5 GiB for the active controller and evaluator, plus memory for the replica. The evaluator shuts down before the receiver starts. At that point allow 4.5 GiB for the controller and receiver, plus memory for the replica.

```
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-comparison.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-comparison-niks3.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-comparison-shared-slot.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-comparison-live.x86_64-linux
```

### Inspect scheduling decisions and resource samples
%%%
tag := "check-placement-commands"
%%%

Use {ref "check-measurement"}[the scheduler experiment] to compare decisions on the same workload. For the separate tests of process and Pod behavior, see the commands for {ref "check-cpu-arbitration"}[pausing a build] or {ref "check-pod-timing"}[starting a fresh Pod].

```
nix build -L --no-link --print-out-paths .#hydraJobs.nixosTests.scheduler-measurement.x86_64-linux
```

The printed store path for `scheduler-measurement` contains `measurement.json` with the workload, forecast, common result and placement decisions. The adjacent `live-placement.json` records the three live placement decisions, report counts and charges through settlement. The CPU readings appear in `HYDRA_LIVE_PLACEMENT` log entries. Timing and resource samples for the four benchmark runs appear together on one labeled line in the build log. A cache hit collects no new samples. To extract the JSON if the build log is available, run

```
nix log .#hydraJobs.nixosTests.scheduler-measurement.x86_64-linux | sed -n 's/^.*HYDRA_SCHEDULER_MEASUREMENT //p'
```

For fresh samples after a cached build, add `--rebuild` to the measurement build command above and read the line in the live `-L` output.

### Compare warm workers

Run the three-guest checks for {ref "warm-worker-checks"}[scaling on demand], {ref "warm-pressure-checks"}[prewarming] or {ref "warm-jobset-checks"}[two live forms] from their individual instructions. For comparable measurements, use {ref "warm-transfer-checks"}[the paired command] to keep the outputs and logs of these two targets.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-transfer.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-transfer-reference.x86_64-linux
```

### Interrupt an active deployment
%%%
tag := "check-loss-commands"
%%%

Run `nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-gateway-api.x86_64-linux` for the opt-in Envoy Gateway reconciliation test.

The PostgreSQL component uses three guests with 12 GiB of memory in total and three 8 GiB virtual disks. Each {ref "kubernetes-failure-checks"}[four-guest failure scenario] allocates 16 GiB of guest memory and four 20 GiB virtual disks.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-postgres-component.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-hydra.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-hydra-evaluator-loss.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-hydra-builder-loss.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-concurrent-gateways.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-concurrent-gateways-writer-loss.x86_64-linux
```

### Traverse a full release

For {ref "full-release-streams"}[a comparison of both evaluators], use the release driver. For a full traversal with Iets alone, run the opt-in matrix below. Read `summary.json` under the resulting `result` link for the report counts, runtimes and selected derivations for both revisions.

```
nix build -L .#hydraJobs.nixosTests.nixpkgs-release-matrix.x86_64-linux
```

# Evaluation, realization, and transfer

## Two evaluators on the same snapshots
%%%
tag := "evaluator-comparison-check"
%%%

`evaluator-comparison` runs the pinned `iets eval-jobs` and `nix-eval-jobs` on two immutable source revisions. It uses one worker per invocation, the same memory option and `--no-instantiate`. Each revision has four positive reports and one nonfatal diagnostic.

The literal name `early.job` and the two segments `early`, `job` must remain distinct. Compare the system, derivation and output mapping by name, including a content-addressed output with an unresolved path. Only the literal dotted job changes on the second revision. Preserve each diagnostic's text while comparing its location, severity and cause.

For each revision, the test runs Iets then nix-eval-jobs, then repeats in reverse order. All eight timed invocations run serially and share an initially fresh test store and XDG cache. The fixture disables the Iets cache, substitution and import from derivation. Run `nix build --no-link -L .#checks.x86_64-linux.evaluator-comparison` and add `--rebuild` for fresh samples after a cached build.

### Read the timing and CPU samples

After the comparisons succeed, each timed invocation contributes one `evaluator-sample` JSON record on standard error. It records the command arguments, unique and duplicate report counts and monotonic times from before process startup. `firstReportNs` includes parsing and ingestion of the first new report, which can be a job or a diagnostic.

For newly accepted `x86_64-linux` jobs with nonempty derivation and output paths, `firstKnownOutNs` measures time to the first known `out` and `selectedDevNs` measures time to the literal `early.job` job's `dev`. The field `elapsedNs` measures time through process exit and stream draining. `localSealNs` also includes closing the in-memory report table. These samples exclude durable sealing, handoff and realization.

`waitedChildTicks` gives user and system CPU ticks from the driver's `/proc/self/stat` counters for children it waited for. The fixture assumes no concurrent child waits. Daemon work and detached descendants can escape accounting. Use `ticksPerSecond` to convert ticks. A zero delta can mean less than one tick. Missing or decreasing counters or a missing clock rate yield null with a reason. Cache warmth is unknown. The test sets no speed threshold and measures no peak memory.

## Starting work from an open producer
%%%
tag := "check-open-producer"
%%%

In a separate case the gateway acknowledges a trigger before either evaluator is available. The replacement gateway selects a different provider for new work. Both authorities remain configured. The old operation reaches the original provider once, and a fresh operation reaches the replacement once. The ordinary `lean-laws` case uses controlled reports. The comparison check runs both pinned executables. These cases establish finite observations and route recovery. They leave source transfer, certified coverage and comparative cost open.

The `iets-evaluator` check runs the {bpref "single-job-controller"}[one-shot controller] with native `iets`. A report for `ci.job` starts a worker that realizes `out` in the daemon store.

The worker compares the report with the recursive derivation document and checks the output's closure, including its requested `dev` dependency, before releasing the pipe that holds the next evaluation report. A separate comparison checks that `hydra-run controller` preserves the supplied source and selection and returns the same derivation and named output as a direct request in that store.

In the {bpref "nix-derivation-handoff"}[separate-store handoff], `iets` reports an admitted derivation registered in the evaluation store. At admission, the isolated build store has neither the derivation nor its selected output, and the evaluation store has not realized that output. The worker stages the derivation and realizes `out` only in the build store.

Before releasing evaluation, the fixture compares the staged derivation's bytes and reported requisite paths, checks the output's reference to `dev`, and reads the contents of both output objects. The fixture uses two local stores in the same namespace with substitutions and remote builders disabled.

For the handoff, the guest signs the fixture builder's closure and passes the public key only to the test invocation. The earlier signed VM run exercised this configured trust with Nix signature validation enabled.

A controlled producer tests delivery before exit and cleanup after an invalid report or a callback failure. The {bpref "iets-report-stream"}[stream adapter] drains stderr concurrently. Its failure report retains the last 64 KiB before decoding and marks truncated diagnostics. The {bpref "iets-discovery-refinement"}[evaluator correspondence] still needs an account of source identity and which scopes a terminal observation covers.

Another gated report declares `out` with an unresolved path. The worker follows the producer's realized output to the generated derivation, then compares the composed lookup with the nested Nix build. It checks that a distinct destination lacks the final artifact, copies the artifact, and checks the exact three-path closure, the two reference edges, and file contents in both stores before releasing the gate.

This exercises the {bpref "job-output-to-store"}[job-to-store obligation] with one selection, one generated hop, and one transfer. The general argument still needs coherent observations and any retention promise specified by the destination contract.

The same fixture runs the {bpref "nix-exact-publication-selection"}[exact selection and receiving check] on the real generated build. It verifies the generated derivation and output NARs in the origin store, then verifies the output and its closure in the separate store.

The checker rejects a missing requested output, a capture for the wrong observation, and a capture that contains a reference but omits the selected root. An injected metadata table preserves the exact root and still passes the closure check after substituting a dependency's identity. Comparing its rows to the origin rejects the substitution. The fixture uses an isolated signing key for the Bash build dependencies.

### Separate store registration from cache reuse

The `lean-denotation` VM exercises {bpref "nix-store-queries"}[store queries] through the daemon on a three-object chain, a leaf, and an unregistered path. The `lean-laws` check verifies acceptance of the complete closure and rejection of a shallow view using an abstract three-object chain.

Focused checks with pinned Iets and an isolated cache root observed a cold compiled IR write and a warm IR load, with the same unordered set of reports. The packaged `hydra-run controller` created an IR entry with default cache settings and respected `IETS_CACHE=false`. Another process read a NAR-pinned tarball from the fetched-input store after the original archive was removed, while the evaluation caches were disabled.

In an isolated daemon, the default evaluation registered the reported derivation without realizing its outputs. The `--no-instantiate` run reported the same identity without registering it. These checks distinguish input availability, compilation reuse, and store registration from journal replay.

A private-daemon check registered a source path that the Iets process could not read at its logical store location. Selecting that daemon as the evaluation store left the raw-file evaluation unable to open its input. With the same source bytes supplied at a locally readable path and the same daemon selected, Iets emitted a report and registered the resulting derivation.

## Building an existing derivation with Iets
%%%
tag := "iets-grpc-direct-check"
%%%

The x86-64 Linux run of the opt-in `iets-grpc-direct` test used two guests with 2 GiB each. On the client, `nix-instantiate` creates a derivation with outputs `out` and `dev` and a fresh input file. The worker already has Bash but lacks the derivation and input. Neither guest has either output. Substitution is disabled.

Pinned Iets runs `plumbing build` with its native gRPC client, executable fallback disabled and the local daemon route unavailable. The command must fail before the worker service starts. With the standalone {ref "nix-grpc-store-deployment"}[store server] running, require `AddMultipleToStore` and `BuildDerivation` for the submitted work. Check the uploaded files, worker build log, selected bytes and input reference. Iets reports only `dev`. The first successful call must leave both outputs absent from the client store and produce no `FetchNars`.

Repeat with `--fetch-to /run/fetched`. Require `FetchNars` and no additional `BuildDerivation`. Only the selected file appears in that directory. Its bytes still contain the input store path. Neither output is registered or present in the client store. In the two-guest probe the server logged two uploaded paths, two build outputs and one fetched path. The test uses plaintext inside the isolated VM network. It exercises no Hydra grant, farm deployment or niks3 publication.

## Compare an external builder

The `tribuchet-realization` comparison exercised Tribuchet's static external-builder path with the pinned Nix daemon. It checked a cold input on the worker, the selected `debug` bytes at the initiating daemon, and the recorded worker result. The {ref "distribution-study"}[component study] uses those observations to identify extraction boundaries. Reproduce this opt-in comparison with `nix build -L --no-link .#hydraJobs.nixosTests.tribuchet-realization.x86_64-linux`.

# Remote evaluation and report replay
%%%
tag := "check-journal-replay"
%%%

The `evaluator-journal` check runs a {bpref "grpc-evaluation-journal-page"}[native Lean server and client] on separate NixOS guests with a {bpref "sqlite-evaluation-journal"}[SQLite report journal]. A controlled producer commits an Iets-format report and remains open behind a gate. A controller reads it and commits a realization grant.

The test kills that controller before it saves the read position. A fresh process rereads the page, verifies the exact prior dispatch and grant receipt, and distinguishes an empty running page from termination. The fixture checks one selected output and records a grant without running a build.

The producer later records a failed exit. The server restarts, and the consumer resumes from the position saved by the replacement controller. It recovers the terminal outcome and the earlier positive work descriptor. A separate scenario captures reports from pinned Iets and consumes the typed job and diagnostic through the same native endpoint. Both scenarios passed in the two-guest VM test.

Focused checks with pinned SQLite kill a writer after commit and recover the exact report in a new process. Independent Lean and standard protobuf peer probes exercise attempt and position mismatches, report gaps, and failed or missing status. Correspondence for durable registration and report retention depends on the deployment's guarantees.

## Bound pages and reassemble large reports

The page-budget case requests a small report followed by two 2 MiB reports. The 4 MiB protobuf budget admits exactly the first two. Separate reads starting at ordinals 1 and 2 each request up to two reports and must return just the report at that ordinal. The verifier compares the attempt, source, starting position, ordinals and report bytes and requires the completed seal to retain its count of three. A single oversized report and an empty sealed journal with oversized source metadata must each return `RESOURCE_EXHAUSTED`.

The evaluator uses the library's stored gzip encoder and the controller uses Nix-pinned gzip. The fixture exposed a pipe deadlock in the original dependency. The tracked patch drains stdout and stderr while writing input with Lean's `IO.Process.binOutput`.

`EvaluatorReportChunks.lean` retains a valid JSON diagnostic larger than 4 MiB in SQLite. A page-only peer returns `RESOURCE_EXHAUSTED`. With {bpref "grpc-evaluation-report-chunks"}[range reads] the native client reconstructs the exact bytes at the original ordinal in five reads, preserves the source and seal and resumes ordinary paging at the next ordinal.

A pure session check distinguishes a complete empty report from an unfinished read. It rejects a repeated prefix, an empty suffix that makes no progress and changes of authority or ordinal. Over gRPC the client must reject a changed source or length, loss or alteration of a seal present on the first range and a missing suffix. Each retry starts at byte zero. If the first range has no seal, the observation stays open even if a later range carries one.

## Distinguish an unavailable reader from a refused start

Even a read bound to a journal authority depends on that authority {bpref "retained-report-chunk-reconstruction"}[preserving the bytes] at each ordinal. A scripted peer serves a prefix from one diagnostic and a suffix from another with the same source, length and seal. The client accepts the combination. It parses as a valid Iets report with bytes different from either original.

The `lean-laws` localhost fixture exercises {bpref "grpc-evaluator-deadlines"}[evaluator deadlines]. A peer reads the report client's HTTP/2 preface and sends no SETTINGS. The client reports a timeout and closes its socket. A second peer records a Start request and withholds its reply until the caller times out. The exact retry obtains the existing admission on a fresh connection after the first reply was released.

In `EvaluatorGrpcDeadline.lean`, a peer fragments the uncompressed replies to `Start`, `StartAtAuthority` and `Prelaunch` and waits for a PING acknowledgement after each fragment. Each reply requires more than 200 fragments. The native client must recover the existing admission and the occupied prelaunch decision. The peer supplies these decisions to test reply handling.

On the {bpref "legacy-start-trace"}[original Start route], a unary request containing two valid messages for different attempts must fail before the managed callback runs. One message on the same connection must invoke it exactly once. The client must reject two conflicting admission replies even with a successful RPC status. These framing checks need no producer or persistent journal. The reply omits the binding, so the caller still needs evidence that the response came from the matching invocation.

## Checking journal identity

The `lean-laws` fixtures check {bpref "journal-authority-binding"}[journal identity] at two boundaries. The {bpref "authority-indexed-evaluator"}[type checks] in `JournalAuthorityTypes.lean` ask Lean to accept a change of endpoint at the same authority and reject substitutions across authorities.

The fixture tries exchanging the reader, Start, Prelaunch, a receipt and a publication citation. It also tries to replace an evaluation through an ordinary endpoint. These are elaboration checks. They run no database or network operations. The adapter still has to associate a handle with the right physical journal.

`JournalAuthority.lean` changes the SQLite file behind an open handle. Operations against the wrong history must fail. It also kills a writer with an uncommitted insert on disk. The read-only repair path must refuse the read until a writable connection rolls back the insert. Page reads, chunk reads and reopening the journal each exercise recovery. The earlier committed report must survive. A copied identity cannot distinguish two forks of the same history. The operator still has to fence stale writers.

The {bpref "protected-evaluator-rpcs"}[native RPC checks] in `EvaluationPrelaunch.py` provision two distinct journals with the same executable and profile, plus an ordinary listener. A misdirected Start must leave the other journals untouched. The controls then run matching producers on both alternative listeners. Each has a successful terminal for the same attempt and attributed source while the original producer remains blocked. Neither rerouting the scheduler nor disabling the protected calls may let those foreign successes release a charge.

## Sealing an unused evaluation
%%%
tag := "prelaunch-checks"
%%%

The {bpref "prelaunch-journals"}[SQLite and PostgreSQL adapters] race a producer's first binding against a seal of the unused attempt. The checks cover both winners, rollback, conflicting bindings, restarts and lost replies. An ordinary zero-report terminal can have the same bytes as a cancellation. In `DurableEvaluator.lean` the two attempts have distinct identities, but both terminal observations contain zero reports and give the same web diagnostic. Only an exact retry at the authority distinguishes the winning operation.

The PostgreSQL promotion fixture pauses standby replay, discards each winning reply and verifies the difference between receiving and applying the log. It excludes the old journal role, stops the writer and checks replay through the protected position before promotion. Both original decisions must survive. After the former server restarts its journal role must remain excluded. The test controls writer access and changes the endpoint explicitly. The Start fixture stops at journal admission, before running a physical producer.

The {bpref "prelaunch-dispatch"}[headless scheduler check] delays an authorized Start, installs a successor and discards the successful seal reply at the controller boundary. After evaluator restart the scheduler must recover the original decision, release only the old grant and prevent the delayed request from launching.

A second case creates the seal through the scheduler itself. An ordinary identical marker and a successor sharing the old attempt both retain their charges. When Start wins, the test counts one launch on the original listener and requires separate evidence for release.

## Replacing an interrupted producer

`EvaluationRecovery.py` seeds one charged headless grant, starts a controlled producer and kills the evaluator listener after a report commits. The producer stays blocked. Restarting the listener and retrying Start must preserve the open prefix without another launch. A request to {bpref "evaluation-replacement-command"}[replace the evaluation] must fail before the original begin, while the listener is unreachable, with a changed predecessor or with reused attempt, operation or token.

Each attempt demands two CPU units. A pool of two must refuse replacement without changing the first grant. With four, two concurrent submissions of the same request must recover one new assignment. The scheduler starts a second producer. The test observes its first report while both holds remain charged, then unblocks the original producer separately.

It trusts direct success for the new attempt. Only that charge may be released. Repeating the request after completion must return the same assignment. The first journal stays open. This checks explicit headless replacement, without transferring a browser citation or proving the old producer quiescent.

# Durable registration and split-store realization

The `evaluator-registration` fixture runs a native Iets evaluator, a replaceable controller, and a worker in separate guests. After the first two reports, the third job's expression imports a FIFO, which blocks the evaluator itself. The controller commits two SQLite registrations and is killed before the second receipt or cursor advance. A new process enumerates the ungranted intents, recovers the exact keys through replay, and grants work.

The test driver relays assignments and results as JSON. The worker stages each derivation from a signed HTTP cache into its separate local store and builds `ci.first^out` and `ci.second^debug`. The fixture checks the selected bytes and reference closure, confirms neither output exists in the evaluator's store, and commits both guarded decisions before writing to the FIFO. Releasing the evaluator produces a late per-job diagnostic, and the test recovers the original registrations and receipts.

The three-guest NixOS fixture covers registration failure and handoff at the configured authority and store boundaries. A separate two-guest probe exercised the signed cache with evaluation still open.

## Repeating a missed publication

`PublicationRepair.lean` withholds the signing key while a positive report commits. The {bpref "producer-publication-repair"}[repair] must still fail until the key is restored. Two SQLite histories carry the same report at the same attempt. Substituting the other history after opening the reader must fail. Other cases change the token, executable, derivation or output, supply a diagnostic or a mismatched page, or add an origin store override to the citation.

With the key restored, the fixture starts the evaluator against the open journal. A changed profile source must leave the cache empty. With the original profile the scan must reach the sole eligible positive beyond the first 64 rows. It passes 63 reports without an operation token, a malformed row and a diagnostic. The driver requires a warning for the malformed row, exactly one verified export, two cache metadata files and unchanged journal bytes.

The fixture checks the signed derivation and dependency on manual retry. It then records a failed producer exit and repeats the repair. The signed metadata and retained journal must survive the retry unchanged. This local check assumes a protected origin and cache. The {ref "scheduled-web-checks"}[scheduled web cases] exercise the worker's independent import.

# Jobset triggers and remote execution

## Allocating invocations across registries

`InvocationRanges.lean` starts two `hydra-trigger-registry` listeners backed by separate SQLite files. Each registers the same local trigger near the signed 64-bit limit. The driver presents both allocated attempts to one evaluator journal and requires two distinct fresh bindings. It exhausts the inclusive {bpref "registry-invocation-ranges"}[ranges] and restarts the listeners. Reordering the assignment must preserve the original receipt. Changed input must still conflict and a new trigger must remain exhausted.

The SQLite checks reject overlapping intervals, duplicate owners and a changed peer range. Exactly one of two owners racing to bind one database may succeed. The scheduler reader must see the registration without gaining permission to allocate.

`PostgresInvocationRanges.lean` exercises the SQLite and PostgreSQL adapters separately. An aborted PostgreSQL reservation must leave the first identifier available. Two clients compete for each final identifier. After a PostgreSQL restart, the checks reopen both registries, recover the last allocation by page and retry the winning trigger. The tests require one shared allocation plan and exclusive histories. A registry cannot detect another installation using a conflicting plan.

## Browser commands and recovery
%%%
tag := "check-browser-replay"
%%%

`JobsetGateway.lean` tests {bpref "jobset-gateway-checked-reply"}[reply validation] over loopback HTTP with a scripted service. The adapter must return a generic HTTP 500 for a detail with the wrong project or jobset and for a registration reply to a trigger without an identity. A blank identity must yield HTTP 400. The service also raises an error on the first identified trigger. The adapter must make only one call until the client retries the token, then return HTTP 202 with the scripted replay ID. This leaves durable registration to the service.

The same test calls the {bpref "typed-gateway-registration"}[durable gateway] directly with an in-memory registry. Fresh acceptance with a different binding and fresh or replayed replies with different force bytes must leave recovery untouched. This includes whitespace changes that preserve the decoded flag. A racing replay must retain the earlier binding.

The caller then discards a successful reply or the registry raises an exception after saving the run. Retrying through a gateway with an empty jobset configuration must recover the same run and reject a changed force flag. Recovery gets the same receipt twice in the first case and once in the second, even though it returns false. This checks callback delivery within one process. It establishes no scheduling progress.

### Follow a form through the local launcher

The packaged `jobset-gateway` VM passes a browser trigger through the Perl UI to the {bpref "jobset-web-gateway"}[Lean gateway]. With native Iets held at an evaluation gate, the UI reports the named output's successful local build. The same run ID remains visible after evaluation closes. A second configured jobset gets its own run and artifact. The guest uses a local Nix daemon and neither a legacy evaluator nor PostgreSQL.

The `local-hydra` VM runs the {ref "local-hydra-deployment"}[multi-service launcher] with warm binaries compiled by the pinned Lean toolchain. An independent probe checks the standalone evaluator and the bundled evaluator and worker through standard gRPC health calls. A trigger from the Perl form produces a real Iets report and a managed local Nix build.

A second launcher cannot acquire the same state directory. Stopping the bundle empties its service cgroup and closes its listening ports. Restarting and submitting the same trigger recovers the original worker and artifact path with one evaluator attempt and one worker execution.

The same fixture opts into an ordinary worker with a fresh ledger. It checks the realized artifact and successful browser result while one consumed hold remains recorded. Killing only the web launcher forces the bundle to clean up the remaining service groups and close all four ports. The hold remains charged. The stock app and package attributes evaluate for Apple Silicon Darwin, with runtime checks on Linux.

### Select a remote builder

The `stock-nix-distribution` fixture starts the packaged local launcher with the gateway and Perl site on one guest. The gateway uses native gRPC to reach the standalone Iets evaluator and managed Nix worker on separate guests. It uses one fixed PostgreSQL authority for the worker and controller. The test stages the evaluator's signed derivation closure in the worker's initially cold store over HTTP, submits the Perl form, and verifies the selected bytes and worker identity.

The other local stores lack that output at completion. A separate stock Nix import then rejects the worker's untrusted output signature and succeeds after explicit trust configuration. The ordinary application closures use stock Nix and omit the optional gRPC store plugin. The three-guest run passed with native binaries built incrementally using the pinned Lean toolchain, a preconfigured worker profile, and explicit store transfers.

The three-guest `jobset-distribution` run used the pinned Nix gRPC store adapter without SSH. While evaluation is gated, each of two one-slot workers receives a distinct derivation. The workers' RPC logs show store uploads and build requests. The test reads both selected outputs and their dependencies, confirms each output is absent from the other stores, and checks that the UI keeps the outputs associated with the same run when evaluation closes. The workers trust a fixture signing key.

### Recover a remote start or an unread result

In the two-guest `evaluator-start` run, an independent protobuf client reads the first report while Iets waits, then recovers the exact sealed page after a worker restart. The launch log records one child across exact retries. A changed profile is refused and a fresh attempt launches its own child.

For an attributed attempt, the client checks the token echoed by Start and the binding exposed in the sealed page. A changed or omitted token is refused, and the exact request recovers the same binding across restart. A separate native gRPC probe drops the begin result after the SQLite binding commits. The caller sees `UNAVAILABLE`, and an exact retry returns the original open attempt with an empty journal.

The three-guest `remote-jobset-gateway` check starts a configured evaluator profile from a browser trigger over native Lean gRPC. The gateway reads report pages and orders realization over the Nix gRPC store adapter. It observes `ci.job^debug` in the worker store before the evaluator closes.

After the gateway restarts, retrying the same browser trigger returns the same durable run and the launch log still contains one entry. A separate native probe kills the gateway during assigned work. The remote evaluator continues and the replacement recovers the run and successful evaluation while the guarded realizations remain pending.

An independent SQLite gateway in the same test receives the same numeric attempt for a distinct operation targeting the same worker profile. The gateway sees a binding mismatch, reports a pending evaluation with no builds, and causes no additional evaluator launch. The fixture uses selected evaluator and worker stores, fixture signing trust, and plaintext gRPC on an isolated network.

Its direct realization route can leave work pending after a lost build result. The {bpref "web-native-worker-realization"}[separate native worker route] can recover an exact retained result. General {bpref "jobset-gateway-transport-refinement"}[gateway correspondence] and replacement of the evaluator journal authority remain open.

A further run builds a distinct output and discards the successful Nix gRPC build reply. The fixture reads the artifact directly at the worker and observes that realization stays pending through evaluation seal, gateway restart, and exact trigger replay. A focused native probe separately recovers a definitive refusal when the configured pool has no eligible worker.

### Check admission across gateways and shards

The Linux {bpref "shared-gateway-evaluation"}[evaluation quota] case runs separate gateway processes, a native gRPC evaluator, and a gated report-producing fixture. One gateway holds the only slot while a second registers another run. A replacement observes the same hold, and periodic reconciliation admits the waiting operation after the first producer exits.

The launch log contains one producer per run. Opening the used registry with a different quota is refused. The same fixture loses grant and Start replies, reads a report before producer exit, and rejects a terminal observation from a different binding. A superseded attempt releases its own slot while leaving its successor charged.

The {bpref "named-capacity-evaluator-dispatch"}[named evaluator] case uses the same native evaluator and a fresh producer attempt. Independent caller processes keep both the CPU and shared charges through lost grant and Start replies. Changing only the demand in the retained descriptor prevents both launch and settlement.

The original report arrives before producer exit, and the seal keeps the charge while quiescence is unavailable. Exact release lets the waiting call acquire the shared resource and its own distinct CPU charge. The evaluator launches the original producer once.

The {bpref "headless-named-evaluation-consumer"}[headless consumer] case registers evaluations and a realization, then uses the packaged scheduler to grant them. An unavailable evaluator route occupies the first one-entry scan. Another CLI process starts the next evaluation and its journal delivers a positive report while the producer stays active.

Further passes replay the same Start and leave the realization alone. The seal retains capacity until the route supplies a trusted direct-exit policy. An injected release failure leaves logical success and the original hold intact. The next scan recovers that terminal grant and releases only its own allocation.

The PostgreSQL evaluation-pool fixture checks that compatible gateways can provision the same policy concurrently and that ordinary and pooled startup select one mode. A failed bootstrap rolls back both policies and the pool schema. Existing trigger history blocks enabling a quota. After a committed grant reply is withheld, a new adapter recovers the exact attempt, journal authority, and operation while a rival still waits for the only slot.

Changes to the journal roster, capacity, producer policy, or writer scope fail the startup comparison. A separate routed run closes the real PostgreSQL gate and verifies that the previously opened adapter can neither read the grant nor retry Start through the old writer. All four cases passed against pinned PostgreSQL 17 without starting evaluator processes.

The {bpref "shared-shard-evaluator-admission"}[shard quota] case uses two provisioned native evaluator endpoints, two retained jobsets, and a shared one-slot pool. It kills the gateway after an exact hold releases while the original child settlement has yet to commit. The replacement resumes both parents, and the gated producer log checks one launch and one charged slot at each handoff. The independent grant fixture also substitutes the successor's source bytes for the original terminal observation and checks that neither hold releases.

### Validate the producer binding and stage the input

In `ManagedEvalJobs.lean`, scripts stand in for systemd and both providers. The {bpref "detached-managed-evaluator-capture"}[detached evaluator helpers] record the reports and outcome in SQLite. For the managed `nix-eval-jobs` profile the script uses stock Nix to evaluate a derivation. The test checks the reported name and the signed cache entry for that derivation. Reopening with a different default Iets executable must recover the same admission without another launch. Changing the provider or its arguments cannot reopen the same attempt.

A fresh Iets attempt uses the same script. Its {bpref "managed-provider-arguments"}[recorded arguments] must include the extra `eval-jobs` subcommand. The journal must preserve command failure with exit code 23 and the manager's separate join observation. The test supplies that observation through the script.

In `JobsetRecovery.lean` a resolver supplies a 31-byte operation token. Registration must fail with the scope still empty. A valid registration then uses the same trigger.

The `evaluator-comparison` check also runs `TriggerRegistryGateway.py`. With execution endpoints offline, the gateway registers one managed trigger for `nix-eval-jobs`, then reopens the registry with Iets. Replaying the first token must preserve its original executable and binding.

A new token must record Iets. Another restart changes only the declared NAR size of an input. Replaying the original token must preserve the old binding. A fresh trigger must retain the new size. These are registration checks with synthetic metadata. The gateway does not verify the closure in this test.

`StagedInput.lean` uses a protected SQLite journal and both providers' direct and managed profiles. Missing, duplicate or unrelated routes and changed source identities must fail before admission. With the expected binding but missing transfer tools, the admitted attempt must seal with a generic staging diagnostic and no reports. Changing only the cache route must recover that attempt. A changed operation or input identity must conflict. The fixture calls the detached capture entry point directly and starts no systemd service.

### Keep the evaluator charged until its descendants exit

A focused Linux probe ran pinned Iets in its memory-restart mode with a collector and a separate worker. With inherited stderr open, the journal stayed open after the collector was killed, and the gateway kept its slot charged until the worker exited. A launcher with separate streams reproduced early release in the former failure path while its Iets process stayed live.

The quota fixture now runs a wrapper that exits with a known error while an owned descendant is gated on separate streams. The gateway publishes the exact failure and a later trigger still waits for the charged slot. {bpref "managed-evaluator-execution-boundary"}[Whole-attempt evaluator settlement] needs positive evidence for all charged processes.

The `managed-iets-evaluator` VM exercises {bpref "managed-local-evaluator-join"}[managed local evaluation] through the web gateway. It reads a real instantiated derivation from the daemon while Iets still holds the only evaluator slot. Killing the launcher leaves Iets blocked in the same cgroup with separate streams. The helper can record the launcher exit, but the gateway admits the waiting request only after that cgroup drains.

An injected lost manager reply after a complete delivery retains the command's logical terminal and the physical hold. Dropping one of two valid reports leaves the accepted prefix open and the hold charged, even with a recorded command exit. An ordinary gateway mode is refused by the managed registry and retains the previous binding on a fresh registry.

The same VM exercises {bpref "detached-managed-evaluator-capture"}[detached capture] across replacement of the evaluator's gRPC process. Killing it before submission leaves no begin. Killing it after a committed begin and obstructing the acknowledgement leave the original capture alive.

A later replacement reads the retained prefix while that owner and its Iets process remain active. The completed trigger replays after another replacement with one original producer launch. A standalone native Start also sends a 40 KiB argument through both protected handoffs and recovers its original joined result.

### Match the evaluator recording to the forecast

The VM provisions a journal and enables the {bpref "managed-evaluation-phase-observer"}[evaluation observer] for the gated profile. Before submission and again while the committed begin reply is withheld, the driver must find no launch marker, meter reads or recording. With one committed report and the journal still open, it replaces the evaluator API and retries the trigger. The launcher and Iets process must remain in the original command cgroup.

The driver asks Iets to compute a series of hashes and then wait. It checks one recording against the journal authority, attempt, command nonce, systemd invocation and cgroup. The 24 elapsed intervals must show positive charged memory and leave runnable demand unknown. Independent `cpu.stat` readings bound each interval's CPU time. The driver must observe at least 10 ms of additional group CPU time after the restart.

The sum of the recorded CPU times must cover that observed increase and fit the total measured across the sampling window. The recording retains the initial offset and stops at `sampleLimit` while the slot is still held. Replay after the command joins must preserve the recording byte for byte. The {bpref "managed-evaluation-phase-attachment"}[general attribution obligation] remains open. These samples cannot establish continuity across a producer restart or physical release.

While that producer still holds its slot, the driver runs `hydra-phase-forecast` on the intact recording for one proposed evaluation. It adds the delay from the proposed grid origin to the post-spawn marker and the recorded delay from that marker to the first reading.

The first reading falls one microsecond inside a slot. The driver excludes both partially covered edge slots and checks 99 full CPU slots against the highest rounded-up interval average that overlaps each one. Withholding one interior memory baseline must leave 98 memory slots, with CPU still available at the gap.

The driver checks the execution identity and both offsets. Changing only the historical occurrence, the requested workload key or the reference event must leave no usable forecast. The fixture supplies hypothetical capacity limits and zero held loads except at the memory gap. It checks that the recording stays unchanged. This projection check exercises no automatic history selection or subsequent grant. The {bpref "recording-forecast-correspondence"}[correspondence with future demand] remains open.

### Publishing a managed evaluator’s selection before the journal seals
%%%
tag := "managed-publication-checks"
%%%

Run `nix build -L --no-link .#checks.x86_64-linux.managed-iets-evaluator` for the guest case `NativeWorkerGateway.py --managed-published`. The separate `--published` regression uses a scripted report. Here managed Iets instantiates a job through the guest daemon and waits after reporting it. The driver matches the registered operation and profile to the journal and checks the reported derivation and `out` path against the direct worker’s committed result.

Withhold a worker reply after SQLite records success. Kill the gateway before publication and stop the worker. Keep the store shared by Iets and the worker available. The replacement gateway must {bpref "native-retained-publication"}[publish the closure] while evaluation is pending. The receiver trusts the worker’s public key. Its store has a separate physical root on the same guest with the same logical `/nix/store`. Compare NAR hashes, sizes and references in both stores. Read the received output and its referenced input.

Release Iets, replay the trigger after success and check the terminal record. Require one producer launch and one worker `nix build` invocation. The direct worker’s slot stays charged. Delete the source output and recheck the receiving closure and its bytes. Remove the destination GC root. A fresh gateway must report success with `retained` false and hide the output path. The bytes remain readable and the success receipt and publication reference persist.

### Recover a registration without another submission

The `remote-jobset-gateway` fixture also serves a sealed evaluator journal whose first page contains a genuine Iets derivation report and a later contradiction at the same name. The gateway realizes the earlier selected output and reports failed accounting. Reopening the gateway and replaying the trigger recovers both observations with one Nix build invocation. A gated loopback probe also displays the contradiction while the original realization is running and checks the selected output's bytes after letting the build finish.

The {bpref "remote-jobset-registration-recovery"}[periodic recovery] scenario registers a trigger beyond the first page of old runs while the evaluator is down. The gateway restarts with a changed profile for future registrations while the original evaluator is still offline. When the evaluator returns, the gateway uses the retained binding to start the same run without another trigger. Its selected output is realized while evaluation is open, and the launch log records one producer for each accepted run.

The `lean-laws` recovery check reads two scopes from SQLite. Four ongoing coordinations fill the gateway's slots, and the other scope's receipt is deferred. Once the four leave, the deferred receipt enters with its original trigger and attempt before the busy scope can refill capacity from its next page. The busy scope then resumes. An exact trigger replay still returns the original binding. With the earlier sweep, the busy scope took capacity first.

The `lean-laws` registry checks run without VMs. Separate Lean processes reopen SQLite and recover the original trigger, attempt, source binding, report, and seal. On Linux, two clients of one isolated PostgreSQL writer check exact concurrent replay, collision on a changed request, distinct allocations, scope-local inventory and latest-run selection, and replay after allocator exhaustion.

Both backends check exclusive ordered pages that stay within the requested scope, including a zero limit and an empty tail. In the SQLite case a fresh registration between pages appears later in the same order. Both backends passed focused runs with pinned SQL tools.

The {bpref "native-trigger-registry"}[native trigger registry] fixture races an exact binary trigger through two separate listener processes sharing a SQLite registry, then repeats against one PostgreSQL writer. The winning registration commits once. The fixture kills one listener after a different trigger commits and before the client observes its reply.

The surviving listener replays the original binding over a new connection, refuses a changed submission, and keeps recovery pages, latest, and inventory in their requested scope. It checks refusal of an unrelated authority, an oversized request, and an extra request frame sent to a unary method. This covers loss of a listener with the same registry still reachable.

The {bpref "web-native-trigger-registration"}[gateway trigger fixture] accepts an HTTP trigger through two native listeners while its evaluator is unavailable. It removes the first listener, replays through the second, and then removes both. The gateway cannot register a fresh run during that outage. After reopening a listener and replacing the gateway, periodic recovery runs the original evaluation without another browser trigger.

Exact retry keeps its receipt and a fresh trigger uses the next invocation. Startup refuses a listener on a copied database and a changed evaluator quota. A separate SQLite probe replaces the file at the same pathname and checks that an already attached handle refuses reads and writes against the substitute.

### Follow the same receipt through a proxy

The three-guest `native-ingress-recovery` check runs Lean listeners behind Nixpkgs HAProxy over HTTP/2, with one reachable PostgreSQL writer. The first listener's SQL client pauses after committing a trigger and before returning the receipt. The replacement listener observes the committed binding independently before the test kills the first listener.

The same client channel and ingress address then recover that exact receipt. The client also checks a changed submission, distinct bindings for the same trigger in separate scopes, and refusal of another logical authority. This passed in KVM with the listener built incrementally using the pinned Lean toolchain. The failure exercised here is loss of a listener process while the proxy and database remain available.

Run `nix build --no-link .#checks.x86_64-linux.native-ingress-recovery-container` to exercise the same scenario through the NixOS nspawn driver on a Linux builder with the `uid-range` feature. The container run passed with the incrementally built listener and distinct systemd unit names. With identical unit names, the all-member signal sent to the first unit also killed the replacement in that test environment. HAProxy returned an unavailable observation when both listeners were gone.

The four-guest `envoy-ingress-recovery` check places Envoy, the PostgreSQL authority, and both native Lean registry listeners on separate guests. Envoy uses plaintext HTTP/2 on both hops, active gRPC health checks, and a lower-priority replacement. The test crashes the initial guest after PostgreSQL commits the trigger and before its receipt reaches the client. The same client channel retries through Envoy and recovers the exact binding already observed at the replacement. Losing the remaining listener process produces `UNAVAILABLE`.

Restarting it restores health and the original binding. Stopping Envoy interrupts ingress while the replacement still reads the original binding directly. The restarted proxy exposes the same receipt. The PostgreSQL guest stays up throughout. [Envoy upstream HTTP/2](https://www.envoyproxy.io/docs/envoy/v1.40.2/api-v3/extensions/upstreams/http/v3/http_protocol_options.proto) [Envoy gRPC health checks](https://www.envoyproxy.io/docs/envoy/v1.40.2/api-v3/config/core/v3/health_check.proto)

A registration response once arrived before the preferred listener recorded its commit marker. To identify the answering listener, the fixture checks Envoy's per-request upstream log for a successful preferred lookup while both listeners are healthy. It pauses the replacement and checks the preferred listener again before submitting the registration. After the commit marker, the replacement returns and reads the original receipt directly before the preferred guest is cut.

### Replace a listener behind Kubernetes ingress

The two-guest `kubernetes-ingress-recovery` check runs pinned K3s and a NodePort Service with locally imported images. The harness waits for a named ready node, the default service account, and the imported registry and pause images before creating pods. A separate guest hosts the PostgreSQL writer and client. PostgreSQL commits the first pod's registration while its reply is held, and the replacement pod independently reads the original receipt. The pending call loses its reply after the first pod is deleted.

Once Kubernetes lists only the replacement as a ready Service endpoint, an independent gRPC call through the original NodePort must return the byte-identical receipt. The fixture also checks exact replay, changed inputs, scope isolation, and refusal of a foreign authority. The check passed using the packaged registry with a guest disk sized for both the image blobs and unpacked layers. The Kubernetes control plane and PostgreSQL writer remain reachable during pod replacement.

The opt-in `kubernetes-gateway-api` fixture installs Envoy Gateway 1.10.1 and its Gateway API resources on pinned K3s. Nix preloads the controller and Envoy images. The controller programs a `GatewayClass`, a `Gateway`, and a `GRPCRoute` to the ClusterIP service for Hydra's native SQLite registry. The independent protobuf caller reaches the controller-created Envoy service, registers and replays an exact trigger, and observes an unlisted method being refused.

A later route revision removes `Lookup`. After reconciliation, `Lookup` returns `UNIMPLEMENTED` through that endpoint and `Register` still replays the committed trigger. The two-guest test passed with the registry built incrementally using pinned Lean. [Envoy Gateway release installation](https://gateway.envoyproxy.io/docs/install/install-yaml/) [Gateway API gRPC routing](https://kubernetes.io/docs/concepts/services-networking/gateway/#grpcroute)

A separate volume probe reads a complete recovery page and inventory above 4 MiB. An inventory beyond the configured byte limit returns an error, and bounded pages over the same history remain readable. A peer sending two frames for one unary reply supplies no observation.

## Running a local scheduled jobset
%%%
tag := "local-scheduled-checks"
%%%

A focused Linux run of the {ref "local-scheduled-comparison"}[scheduled greeting example] used the inline planner, one shared daemon and two direct evaluator profiles. Distinct invocations produced the same derivation and output paths. Each selection had one retired launch claim and all holds were released. Restart and trigger replay preserved the histories. A claim does not establish that Nix rebuilt the output.

The two-service initializer provisions one journal per service. Each serves both jobsets. A focused setup check used the pinned templates and the evaluator's `--provision-journal` command. It exercised launcher configuration checks without running the bundle. The `lean-local-test.py` supervisor test substitutes processes and health probes. It checks reversed file order, mismatched authorities and routes, and loss of the first evaluator during the second health check. In that case the supervisor must shut down both children before starting the site.

A separate host probe exercised both {ref "local-planner-deployment"}[supervised planners] with the evaluator and worker unreachable. Pausing the planner before submission allowed a durable registration but no grant by the planning deadline. Resuming it allowed admission. Removing the queue’s planner endpoint after validation allowed inline admission during the pause. Keep role files private and stable while the launcher is running.

The opt-in `local-scheduled-hydra` VM runs the {ref "local-hydra-deployment"}[launcher] with the named queue, managed Iets and a managed Nix worker on one guest. The guest starts without the selected output. A mismatched planner port must fail before the registry, ledger or journal appears. With matching endpoints, the driver pauses the HiGHS planner, submits the Perl form and requires a planning timeout with one registration and no grants.

After resuming HiGHS the test requires a logged remote decision selecting one offer. The selected derivation must match the first journal report. While the evaluator waits on a pipe, the driver must read the expected output and observe the worker's join receipt and released slot. Evaluation must still hold its slot. Releasing the pipe allows evaluation to seal and return the remaining slot.

After success the driver kills the `execute-realizations` loop. The bundle must fail and its processes must stop. On restart with the reference planner, submitting the original token must preserve the single run, sealed attempt, worker receipt and released grants. Killing the planner must again stop the bundle. An inline restart must recover the original run and settlement. The switches occur after settlement.

## Placing evaluations and builds independently
%%%
tag := "named-competition-check"
%%%

The Linux {ref "evaluator-comparison-check"}[evaluator comparison] also runs `NamedQueueCompetition.py`. It submits four fresh triggers through the gateway HTTP API for each provider. Each configuration has two protected evaluator journals serving the same profile and two realization workers. Each destination has a separate one-unit limit. The test pauses between scheduler commands to hold capacity during the next decision.

The first evaluation reserves claimant 7. While that grant remains charged, the inline planner must choose 8 for the second evaluation. Both workers must win a build in the first pair. The two reports can register in either order. After settlement, replay of the second trigger must still use its original journal. The last two evaluations both use 7. Holding the third build on 19 forces the fourth onto 20.

The checks match each proposal and charge to its grant, the winning journal's operation and profile to the registration, and the selected report to its build offers. The other journal must have no attempt for that run. The latest run’s JSON response must identify the successful worker and path. Stopping worker 20 leaves the evaluator's path and success visible but removes the worker attribution and observed path, even with 19 still running. Replay must leave all eight grants and four launch records unchanged.

These are loopback services with one private store per provider. The fixture provisions the derivation and trusts successful direct returns for these closed commands. A warm result can satisfy another launch. The comparison exercises reserved capacity and attribution independently of the Perl form, sustained machine load or cross-host transfers.

# Evaluation across hosts

Choose {ref "check-jobset-commands"}[a single scheduled jobset] to inspect admission or {ref "check-comparison-commands"}[a comparison] to follow both providers through delivery.

## A scheduled web submission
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

## Competing destinations across hosts
%%%
tag := "scheduled-host-competition"
%%%

The opt-in `scheduled-jobset-competition` test submits two jobsets through the Perl forms. The controller runs the queue, gateway and a gRPC authority listener per worker claimant. Each of the other two guests runs an evaluator and a direct worker with its own Nix daemon. Both jobsets offer both journals and both builders. The preferred evaluator and builder are on opposite guests.

A FIFO holds the first evaluation open after its positive report. The driver defers execution of the first build after admission. With both preferred resources charged, the second jobset must receive the other evaluator and builder. The driver checks the offered operations, winning journals, citations, assignments and charges. Both stores must contain the same derivation and lack the output. A one-entry sweep must produce the output only on the preferred builder. Further visits must produce it on the other builder too.

After settlement, replaying both form tokens with capacity free must preserve the registrations, intents, grants, launch records, journals and results. Stopping the second build’s worker must remove its observation even though both stores contain the output. The evaluator’s reported path must remain visible. The test trusts the isolated links and successful direct returns for these closed commands. Each evaluator instantiates the derivation independently. Transfer and recovery after host loss require separate checks.

## Comparing scheduled builds from both evaluators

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

### Hold the producer open during a build

The `scheduled-evaluator-comparison-overlap` variant selects `dev` for both names before evaluation. Both jobs change across revisions. With one evaluator worker, each job imports a separate file. A Linux file lease helper allows whichever import arrives first and blocks the second. The driver checks the waiting reader's process ID, start time and membership in the evaluator's control group before and after the first build.

While the same reader waits, the first build must finish, verify its output and release its slot after joining. The web API must show that build as successful while the evaluation and run remain pending. The journal must still contain the same single report and no terminal entry. Only then does the driver release the second import. After the journal seals, it checks the original report bytes and realization intent again and builds the second report's `dev` output.

All eight builds in the overlap run passed. Both evaluators reported the two-segment job first on both revisions. Its `dev` output contained `sibling-one` or `sibling-two` followed by a newline. In all four cases the build succeeded while the import for the literal name was still blocked. In both comparisons the evaluators must agree on the system, derivation and named output paths for each job on each revision.

Both drivers retry the form after success and check that replay adds no run. Each successful selection must have one retained intent and worker claim. Counting claims does not establish the number of Nix processes. Successful direct evaluations supply no quiescence evidence, so both successful evaluation charges remain held on each guest.

The managed worker uses independent capacity and shares its guest's store with the evaluator. The overlap variant starts with both revision expressions already in each guest's store. Neither fixture transfers derivations to a separate builder or establishes general equivalence or relative performance.

## Observing continuous scheduling
%%%
tag := "scheduled-live-comparison"
%%%

The third comparison, `scheduled-evaluator-comparison-live`, gives each provider a guest with both revision expressions already installed. It adds 128 unselected jobs to the two names above and uses report pages of 32. Only the literal `early.job` selects `dev`. For all 130 jobs it checks the system and compares derivation paths and named outputs across providers by segmented name. The second revision reuses the guest store.

After initialization, separate loops reconcile the queue, execute evaluations and execute realizations, each with a 50 ms interval after a pass. From the first form submission until observation of both the seal and the join file, the driver issues no further web requests or scheduler commands. It checks the grants and output afterwards and retries the trigger after success.

Four `scheduled-evaluator-live` records use the same guest clock and polling bounds as the sealed comparison. They add windows for the intent and the appearance of the worker’s quiescence file. After seeing the pre-execution Nix marker or that file, the observer opens a fresh journal read. A true `openAfterDispatch` or `openAfterJoin` means the journal still lacked a seal at that read. A false value cannot rule out earlier overlap. Neither outcome is required. These observations establish neither simultaneous CPU use nor a provider speed ranking.

With the same driver, the observer found an open journal after the Nix wrapper marker in both Iets trials at `e83923ed`, only the first at `1aede85e` and neither at `38786519`. No trial saw an open journal after that marker for `nix-eval-jobs` or after the join file for either provider. In the second Iets trial at `1aede85e`, the marker and seal windows overlapped despite a false flag.

At `38786519`, all four seal windows ended before the marker, even allowing one clock tick on each side of its offset. On the path from submission through the selected report, intent, marker and join file, the longest interval in each trial was from intent registration to the marker.

Its bounds across the four trials spanned 1.63–1.74 seconds. This includes scheduling and startup of the managed execution helpers. The 50 ms sleep after each pass puts no upper bound on the delay. The marker precedes execution of Nix and cannot establish when a builder started.

## Transferring scheduled work between hosts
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

### Controlling the order of evaluation and dispatch

In the gated variants a file lease blocks the second import. While the same reader waits, the first report must remain the only entry in the open journal. The driver checks the first realization intent against that report and observes the evaluation charge.

* In `scheduled-jobset-comparison` and its {ref "scheduled-niks3-checks"}[niks3 variant], the first build has independent capacity. It must succeed and release its charge before the driver unblocks the second import.
* In `scheduled-jobset-comparison-shared-slot`, both kinds of work require the same slot. After reconciliation and a dispatch attempt, the first build must remain pending with no grant, launch or request for the derivation's cache metadata. The driver unblocks the import and checks that evaluation releases the slot before either build. Either build can go first.

### Observing live cross-host scheduling
%%%
tag := "scheduled-paired-live"
%%%

In `scheduled-jobset-comparison-live` the controller and evaluator have independent build and evaluation capacity. The replica is online before submission. The driver takes a builder inventory, posts the form and checks the redirect. It defers replay until the run succeeds. Three services reconcile, execute evaluations and execute realizations independently, with a 50 ms sleep after each pass.

Each job forces 500,000 SHA-256 iterations during evaluation. No lease or FIFO holds the producer. The replica stays online through the seal. After both builds settle, the driver checks both input requests, stops the replica’s HTTP service and verifies the transferred closure.

Each `HYDRA_PAIRED_LIVE` record uses the test driver’s monotonic clock from just before the POST. Times are first observations in whole milliseconds, including polling and network delays. They cannot be compared directly with the guest timestamps in the {ref "scheduled-live-comparison"}[130-report comparison].

For each newly observed build wrapper line or quiescence file the driver checks a subsequent evaluator journal snapshot. It matches the operation binding, report bytes and ordinal to the selection and checks the recorded digests against the command and join evidence.

A `prefix-open` observation means the sibling report was still absent at that read. With `both-open` both reports were present and the terminal was absent. A `sealed` read cannot order the marker and the seal. Held units and `chargedTogether` describe sampled reservations. Polling can miss simultaneous charges. The test requires successful settlement without requiring overlap, measuring CPU or memory, or ranking the providers.

### Checking the selected results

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

### Receiving the selected closures
%%%
tag := "scheduled-receiver-checks"
%%%

In every comparison, each provider’s evaluator guest shuts down before a fresh receiver starts. The receiver must lack all four selected outputs, their dependencies, the job derivations and the unselected outputs. The fixture serves the worker’s retained closures from a signed HTTP cache. The receiver has no configured substituters and disables local and remote builds. Without the signer’s key, Nix must reject verification of the shared input-addressed prerequisite.

The driver supplies the signer’s public key and each trusted worker receipt and reference. A swapped worker reference must fail before transfer. Cache trust alone cannot bind a receipt to the selected job. Each closure must receive a distinct destination reference. The driver uses the packaged worker’s `--receive-named` command except for the {ref "scheduled-niks3-checks"}[first selection in the niks3 comparison]. There, gRPC coordinates delivery and Nix fetches the bytes from the cache. The {bpref "named-receipt-recovery"}[operator directs delivery] separately from the browser workflow. The driver saves each returned JSON report on the receiving guest.

The worker then shuts down and the cache must be unreachable. Receiver garbage collection must remove an unrooted control path. After collection and before any further retry, the driver verifies each selected closure offline and compares its paths, NAR hashes, sizes and references with the worker and direct build. The job derivations and unselected outputs must stay absent.

The `--observe-received` command must reject a swapped destination reference and an altered prerequisite size. The {bpref "saved-receipt-recheck"}[saved report check] uses `--recheck-received` with the original worker evidence. It must reject a sibling’s saved report. Changing a prerequisite size in the saved report must fail even with the correct reference. Both commands must return the same receiving reference and a tag different from the original on valid input.

After the driver removes one receiving root, the bytes must still verify. Both commands must refuse active retention without restoring the link or changing the binding. This checks {bpref "named-receipt-transfer"}[receiving evidence] at the current observation. The tag alone cannot authenticate the earlier report.

### Publishing selected outputs through niks3
%%%
tag := "scheduled-niks3-checks"
%%%

The opt-in `scheduled-jobset-comparison-niks3` repeats the gated spare-capacity comparison for Iets and `nix-eval-jobs`. After worker retention and garbage collection, the driver starts niks3 on each provider’s controller with local PostgreSQL, a disposable RustFS bucket and guest-generated credentials.

For each provider, the driver requests the first retained `dev` output from the first run of `demo/main`. A newer run has already completed and the evaluator guest has shut down. The controller runs `--issue-named` with the original trigger and invocation, the segmented job name, the worker’s original retention report and its reference. The driver also supplies the local registry and ledger configuration, pinned history and scope, and intended receiver.

Both `["early.job"]` and `["early", "job"]` have positive reports. Substituting the other job while keeping the receipt must fail at a fresh path without creating an order or issuance record. Issuing twice for the correct selection must preserve both files. Changing the receiver between calls must fail and leave both files unchanged. The driver compares the issued fields with the original worker evidence and the full grant descriptor from the managed admission.

The driver copies the issued order to the separate receiver. The receiver runs `--serve-named-receiver` with its own cache route, signing public key and retention directory. The test trusts the provisioned inputs and isolated network and keeps upload rights on the controller.

The receiver probes the niks3 HTTP read proxy with `curl`. Metadata for every path in the four selected closures must initially return 404. The controller runs `--deliver-named`. A test wrapper runs `niks3 push` for the first selection and returns failure after a successful upload. Both delivery records must remain pending. The receiver must still lack every selected path, and `--check-named-delivery` must fail. Metadata for the first closure must now return 200 and the rest 404. After the driver pushes the other three outputs, every selected path must return 200 while job derivations and unselected outputs must return 404. Each positive response must name the expected `StorePath` and include a line starting with `Sig: outputs:`.

Retrying the same order must call the publisher again, install just the first closure and yield matching confirmation records on both guests. The other three outputs follow the manual route. The driver then stops the cache endpoint and restarts the receiving listener. It simulates a lost acknowledgement by restoring only the caller’s pending record after success. Delivery and a subsequent check must return fresh observations of the original destination reference without a third publisher call. Grant identifiers, slot holds and the build log must match their earlier values. The {ref "scheduled-receiver-checks"}[offline checks] include this first receiving report after the controller shuts down.

### Checking the delivery adapter in isolation

The worker fixture in `lean-tests/NamedRetention.lean` combines the SQLite grant ledger with simulated execution records. It checks that {bpref "named-delivery-worker-read"}[issuance can read an original grant after settlement] and rejects a mismatched claimant, a reference to the same output under another generation, a released binding and a replacement grant. A replacement can still justify worker retention.

`lean-tests/NamedDeliveryGrpc.lean` runs in `lean-laws` without a live listener or Nix store. It changes the selected assignment while keeping the artifact and nonce fixed. The {bpref "named-delivery-echo"}[reply decoder] must reject the old confirmation. The fixture also forces the unary handler to reject an oversized reply after a simulated installation. A new probe then succeeds without publishing, and a read pinned to the recovered reference returns a fresh observation.

To regenerate the bindings, build `protocGenLean4Grpc` from the pinned `lean-grpc` package. From the repository root, run `bash lean/Hydra/Controller/NamedDelivery/regenerate.sh` with `PROTOC` set to the Nix-provided compiler. The script adjusts the final namespace terminator for the Lean parser.

## Evaluation shards

The two-guest `evaluation-shards` fixture starts two pinned Iets chunks over native evaluator gRPC using one store-resident source. An independent protobuf client checks their exact bindings. The fixture checks each reported derivation against both daemon stores. Nix realizes the left shard's selected `debug` output on the producing evaluator while the right shard remains open.

The test kills the right evaluator and checks exact replay of its unsealed prefix after restart, then directly starts a fresh configured attempt. It compares segmented names, derivations, named outputs, systems, and the expected diagnostic with an unsplit run. Both jobs and diagnostics carry advisory Iets readings.

The test supplies chunk assignments and the source snapshot. It checks the reports and the early build for this partition. The {bpref "distributed-evaluator-refinement"}[general correspondence] covers the remaining scope and coverage conditions. Separate pinned-Iets probes reproduced disagreements from changed relative argument files, ancestor errors in another partition, and cross-shard aggregate constituents.

A second scenario uses the native Lean shard driver to generate and read exact profiles on both guests. It distinguishes equal child attempt numbers under different authorities. The source checks that explicit pure evaluation overrides an ambient impure evaluator setting. Changing the claimed origin refuses Start before an entry appears in that child's journal. The unchanged peer can still replay its report.

### Recover a partial inventory

The standalone `iets-inventory-journal` check runs the patched Iets collector with one unpartitioned walk and both slices of a split walk. It checks that opt-in output contains one inventory per observed branch and preserves ordinary job and diagnostic rows.

A Lean fixture also launches the pinned collector directly and verifies that SQLite can read each live row before the terminal append. Replay preserves bytes, ordinals, Unicode names, and partition ownership. Changing the command binding or authority conflicts, and exhausting the live row budget leaves the prefix unsealed.

Another fixture loses the configured mixed evaluator's first Start reply, retries after the leading inventory, and settles its original SQLite grant. Both physical rows remain in order. Foreign operations and managed terminal envelopes leave the original grant held.

The shard driver fixture then reopens its controller against the same journal, keeps a realization at its original positive ordinal, and refuses closure for a contradictory inventory. The check runs without a VM or a Nix daemon. See the {bpref "iets-live-inventory-capture"}[live inventory capture], {bpref "iets-mixed-inventory-journal"}[mixed inventory journal], and {bpref "iets-mixed-profile-admission"}[mixed profile admission].

The shard driver also exercises local polling cancellation with mock readers. A stop observed during an empty page prevents the idle wait. Cancelling the coordinator reports cancellation for running and queued readers, and queued readers never start. Remote producers retain their separate authority and in-flight calls have their own deadlines.

### Resume the gateway at a new listener

The `sharded-jobset-gateway` fixture runs the web gateway and two native Iets evaluator services with independent Nix daemons inside one guest. The two derivations exist in their own producer stores, and a third private store realizes the selected outputs under a shared one-slot quota.

The left artifact is usable while the right producer is gated. A replacement gateway completes the original run after the gate opens without a browser trigger replay. A second trigger uses the original worker profiles and a fresh operation identity. Launch counts distinguish recovery from a second producer for the same retained attempt.

The ordinary gateway fixture starts with a replay budget of zero. After both producers finish, HTTP still reports a pending evaluation and identifies the blocked replay. SQLite contains no parent seal. A restarted gateway closes the same run with a budget of one row per pass even though one child has two rows.

The original two producer launches and final checkpoints are observable. A three-process SQLite fixture also resumes successive one-row ranges, checks equality with whole replay, and refuses changed sources, terminal counts, policy versions, and mismatches with frozen reports. An expired or unavailable journal supplies no child witness even from a finished checkpoint.

`sharded-jobset-gateway` and `sharded-inventory-gateway` stop a listener while the parent remains open and configure a new port. An empty replacement journal with the exact configured producer profile records zero attempts while the other shard settles. The controller then reconnects at the new port to the original SQLite journal, keeps the run and early realization identities, and seals without another producer launch. The mixed mode also exercises reattachment with an existing shared evaluator grant. A fresh trigger uses the updated route.

The standalone shard registry check recovers the exact frontier across independent Lean processes and SQLite connections. It races two claims, replaces a child during certificate verification, and checks that the old settlement cannot commit.

A separate fixture pauses the real SQLite transaction immediately before commit and kills the writer. A concurrent reader and a reopened process both see the original obligation and early realization key. An exact retry installs both successor obligations and its receipt together. The fixture starts with the early intent already registered.

### Replace one producer without accepting a late report

The {bpref "numbered-iets-replacement"}[numbered replacement] case uses separate Lean processes and SQLite producer journals. An old report has already been read and verified when another assignment commits. Resuming that admission refuses the old report. A compatible successor preserves the exact first realization key and origin. Returning to the original worker selects a third distinct journal attempt. The controller can recover the final seal and first report receipt after all evaluator routes become unavailable.

The old producer journal still accepts appends after replacement. Its separate reservation stays charged through the parent seal. While it and its successor occupy the two slots, the capacity ledger refuses a third producer's reservation.

Additional SQLite cases race exact and conflicting positive reports, preserve the first citation through replacement, and reconstruct a realization registration after a lost write or lost reply. Four independent Lean processes exercise the resulting parent seal. They reject incomplete replay or uncertified diagnostics, recover exact historical receipts, and preserve missing knowledge under partial failure.

An empty sealed journal with the expected attempt and a different source leaves the requested name unknown. An empty seal at the provisioned source and attempt passes the same fixture policy. These cases use simulated evaluator events recorded in SQLite producer journals and a supplied coverage certificate. They complement the Iets and gRPC fixture above.

The same fixture exercises a finite request with no eligible result. A missing replay witness, unresolved route, or insufficient replay bound leaves the request open. With the exact report sequence within its bound, the controller retains the reason for the unmet request and its replay citation. An independent process replays that receipt with the checker unavailable. The unreported requested name remains unknown.

# Consecutive Nixpkgs revisions

The two-guest `nixpkgs-release-journal` test imports `pkgs/top-level/release.nix` from two fixed-output sources on `release-26.11`. The later Git commit is a direct first-parent successor. [Earlier revision](https://github.com/NixOS/nixpkgs/commit/cb426f0cdcffaae95cf5c64330371880c16b0243) [Later revision and first parent](https://github.com/NixOS/nixpkgs/commit/c8885d2a398f53541d10ffc942829889bb43c941)

On each revision the driver runs pinned Iets followed by pinned `nix-eval-jobs` with `--no-instantiate` and the same release arguments. Each must report exactly `hello.x86_64-linux`, `coreutils.x86_64-linux` and `tarball`, once each with no error reports. The driver checks the system and compares derivation paths and all named output paths by segmented name.

Only Iets runs again to register the derivations and journal the reports. The driver checks the same fields in the SQLite rows. A controller reads the names, derivations and output mappings over native Lean gRPC. The test checks distinct source bindings, unchanged package derivations, revision-sensitive tarball derivations and recovery of both revisions' receipts after a service restart.

After restart, a fresh reader feeds the later successful seal into the {bpref "standing-evaluation-snapshot-plan"}[standing policy] first. The two accepted rechecks are discharged, and the exact request for the earlier revision remains outstanding. Reading the earlier successful seal discharges that request. The fixture supplies the accepted requests and controls the order of report observations.

## Traverse the unfiltered release

The opt-in `nixpkgs-release-matrix` VM runs pinned Iets on the unfiltered release expression at both revisions, with the package systems argument set to x86-64 Linux. Upstream bootstrapping and cross jobs remain in that expression. The recorded run produced 79,331 derivation reports and 4,408 nonfatal diagnostics per revision, with unique attribute paths and totals matching the producer's summary. The traversal uses `--no-instantiate` and disables import from derivation.

An independent stock Nix evaluation compares the derivation path, system, and named output paths for `hello`, `coreutils`, `ivm`, and `tarball` on both revisions. It also confirms that the deliberate upstream attribute fails. The selected comparisons passed in a focused VM run. The `ivm` and tarball derivations change across the revisions while `hello` and `coreutils` remain stable. Coverage of the intended job names and general agreement with stock Nix remain open.

## Comparing the full streams
%%%
tag := "full-release-streams"
%%%

To compare both pinned revisions on x86-64 Linux, choose a new results directory and run

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-compare-releases -- --output _out/release-trial
```

For each revision the driver runs Iets, `nix-eval-jobs`, `nix-eval-jobs` and Iets in sequence with `--no-instantiate`. Use `--release earlier` or `--release later` for one revision. Each invocation uses fresh configuration and cache directories. The host store and page cache are shared.

The defaults are `--workers 4 --max-memory-size 1280 --timeout 960`. Iets uses the memory setting as a worker restart threshold. `nix-eval-jobs` also enforces a combined worker budget. Allow additional memory for evaluation and comparison and several hundred MiB of disk for the raw reports.

Eight invocations can take over two hours. GNU `timeout` applies the deadline to each invocation and allows up to ten seconds for termination. The driver kills remaining process group members when the wrapper exits. It assumes the provider joins its report writers and keeps them in that group.

Inspect `results.json` for the comparison exit code per revision. Command-line errors can exit before writing that file. Each run keeps `reports.jsonl`, `stderr` and `status.json` with the command, exit status, elapsed seconds and available GNU time measurements. Maximum resident size is not an aggregate peak across workers. Under each revision, `comparison/summary.json` covers all six pairs of runs and `comparison/differences.jsonl` points to individual discrepancies.

For each revision, comparison exit 0 requires complete streams with matching segmented names, systems, job or diagnostic status, derivation paths and named outputs including nulls. The comparison checks diagnostic severity and records wording and warning differences separately. It ignores report order for equality.

Each complete stream must include the four positive controls above and the deliberate nonfatal diagnostic. Duplicate names, invalid reports or a mismatch give exit 1. An incomplete comparison without such a failure gives exit 2. A name missing from a timed-out stream remains unobserved. Agreement alone cannot certify coverage.

The `evaluator-comparison` check exercises the driver on small expressions in `ReleaseComparison.py`. It replaces a known output path with a null value and interrupts a report stream. A surviving writer would prevent the next invocation from acquiring its file lock.

### Read the comparison results and limits

For each revision, all six serial comparisons agreed on jobs and diagnostic status. The four runs also shared the same set of 18 distinct warning lines on standard error. The two `nix-eval-jobs` runs varied in how they attached those warnings to reports. On `cb426f0cdcff` they attached 39 warnings to 29 reports and 33 to 25, with differences at five names. On `c8885d2a398f` they attached 35 warnings to 26 reports and 33 to 25, with differences at three names.

An earlier experiment ran both pinned executables directly on Linux. It used the unfiltered release matrix arguments with `--workers 4 --max-memory-size 1280`, separate cache directories and a 960 second deadline. The processes ran concurrently. Measuring relative speed requires controlled runs in both orders.

On each revision each provider returned 83,739 distinct segmented names. Only three names appeared at the same position in both streams. Matching by name gave the same system, derivation path and named output mapping for all 79,331 jobs. All 134,005 named output entries had known paths. They referred to 119,411 distinct paths. The reports included 36 jobs for platforms other than x86-64 Linux. Both providers identified six changed derivation paths and seven changed output entries between revisions.

The remaining 4,408 names on each revision had nonfatal diagnostics from both providers. All full error messages differed. For each pair, the first nonempty message following an `error:` prefix agreed after trimming whitespace. In addition, `nix-eval-jobs` attached 31 warnings to 24 reports. Iets emitted the same warning messages with the same multiplicities on standard error. That observation alone does not associate a warning with a particular job. A caller requiring this association needs a stronger provider contract.

The smaller budget gives a counterexample to treating a few successful checks as evidence of completeness. With `--workers 2 --max-memory-size 768`, both Iets runs completed. Both `nix-eval-jobs` runs hit the 480 second deadline. The earlier stream contained all four jobs checked with stock Nix but lacked 49 names present in the completed comparison. The later stream lacked 272. The positive observations can still support builds. An unreported name remains unknown.

These experiments did not independently certify discovery coverage, exercise nonempty aggregate membership, or realize the release. The paired scheduled tests separately exercise output paths first learned at build time.

# Durable completion

The `completion-history` check runs a common controller recovery scenario against the {bpref "sql-completion-adapters"}[PostgreSQL and SQLite adapters]. The test kills the controller process after commit and before reply. A fresh process reads the decision, checks identical and conflicting retries, and checks isolation between request generations. The PostgreSQL database runs on a separate guest and stays active during recovery.

The {bpref "postgres-guarded-completion"}[guarded PostgreSQL] cases use two controllers and one database guest. The test holds a request row and observes the second controller queued behind the first before releasing it. It checks exact receipts after both processes exit successfully. When both submit the same expected assignment, one grant succeeds. Replacement queued first makes the old report stale. Resolution queued first commits the decision and causes the replacement to be refused. A fresh process recovers the winning decision.

The lost-grant scenarios exercise the same {bpref "recoverable-completion-store"}[recoverable interface] through the {bpref "postgres-recoverable-grants"}[PostgreSQL] and {bpref "sqlite-recoverable-grants"}[SQLite] adapters. A controller is killed after the grant commits and before replying.

A fresh process observes the exact pending dispatch, including its work descriptor, before it retries the original grant. Both variants then contest replacement and compare the resulting dispatch, grant receipts, and resolution receipts with the Lean grant model. PostgreSQL queues two controllers against a locked row. SQLite starts competing tasks against the same local database file.

The shared scenario checks that an earlier refusal stays replayable, historical grants do not restore superseded dispatches, and stale claimant or assignment values cannot resolve the current generation. It also checks replay of the winning decision and isolation between generations.

Focused runs passed with pinned PostgreSQL and SQLite. These finite histories exercise the {bpref "assignment-grant-recovery"}[grant recovery obligation]. Relating all allowed concurrent histories and covered storage failures to the model remains part of adapter correspondence.

## Discovering work after controller loss

The {bpref "current-grant-discovery-interface"}[current-grant discovery] fixture prepares an isolated ledger on each adapter. It commits live grants for two generations of one request and a live grant under a second request. It also commits a replacement, a terminal resolution, and a reservation without a grant.

The test kills the preparing controller after commit and before reply. The fresh observer runs on a different controller guest for PostgreSQL and in a new process on the same guest for SQLite. It receives connection settings without a list of generation keys and observes the grants across the whole ledger and within the scope of one request.

The fixture checks that discovery returns each expected generation once, irrespective of order. It reads the dispatch for each returned key and compares the current assignment and work descriptor, including non-ASCII text and a NUL byte.

The terminal and unassigned generations are absent from the key sets, and the request-scoped observation excludes the other request. A historical receipt remains replayable after replacement. Repeating the scoped observation after that replay returns the same key set and current dispatches. General guarantees for dispatch progress and writer promotion remain open.

## PostgreSQL promotion after synchronous flush
%%%
tag := "check-promotion"
%%%

The `completion-failover` fixture uses a PostgreSQL 17 primary, a physical standby, and a controller on separate guests. With standby replay paused and the standby receiver stopped, the fixture issues a real evaluation journal seal and observes its commit waiting in `SyncRep` without a reply.

It resumes the receiver and observes the successful reply while replay is still paused. It powers off the writer, checks the old endpoint is unavailable and the standby has received further WAL beyond the replay position, then resumes replay and promotes the standby manually.

Fresh processes read exact live dispatches at both scopes, replay grant and terminal replies, replace a grant, and commit a guarded resolution. The seal is observable with its original source, report, count, and terminal bytes. An identical seal replays, a changed outcome conflicts, and the sealed attempt refuses new reports. A separate open attempt retains its original binding and report and accepts a second report and a seal on the promoted writer.

The three-guest scenario passed using the pinned fixture and freshly compiled Lean verifier. The prefix preservation laws assume protection of the acknowledged log prefix, and this fixture observes preservation for one configured writer failure and one tagged seal.

The old writer stays offline throughout recovery, the clients switch endpoints explicitly, and the fixture supplies trusted claimant identities. Endpoint selection, authentication, writer fencing on restart, and the general {bpref "database-failover-refinement"}[failover correspondence] remain open.

### Change the active SQL route

In the cooperative private pair, the {bpref "postgres-routed-launch-authority"}[routed launch adapter] recovers an exact trigger, realization binding, grant receipt, and consumed claim on the applied successor. The successor commits success for the same generation while the claim still holds the only slot. A previously opened route still reaches the old database, where the fixture's independent SQL query reads pending.

The old epoch's guarded completion observation and detached claim read both fail at the gate. Before promotion, the bound pool rejects a fixed-writer opener and a different routing scope. A fixed detached reader cannot confirm the routed claim. The focused run also checks the serialized launch route and large SQL input under conflicting ambient libpq settings. The fixture supplies the execution identity and leaves the hold charged.

The same pair disconnects the coordinator's old SQL path before the close and again with the cutoff received while replay is paused. Both attempts leave the route pending. Recovery targeted at the cutoff then makes the close visible while withholding the transaction that records the cutoff.

That standby still refuses physical promotion. After replay the candidate refuses markers from a different operation, scope, writer, or epoch, and rejects a mismatched source timeline. The test interrupts the coordinator twice, first after physical promotion before staging and then after staging before route publication.

Each time it restarts the promoted database and retries from the retained cutoff while the original management path stays unavailable. The candidate remains closed until the published receipt is released and refuses a changed cutoff. The separate path to the live old database checks that a guarded transaction still fails there after the successor commits and across old-writer restart. This fixture covers a cooperative fence that has already taken effect for a dedicated pair.

## Independent fencing after SQL endpoint loss
%%%
tag := "partition-fence-fixture"
%%%

The Linux `lean-laws` case uses a private PostgreSQL primary and direct standby. It discards the reply to one write and protects the later read that reveals it. A separate SQLite register authorizes the read after the standby flushes the required WAL. Moving the old SQL socket makes the coordinator's endpoint unavailable while an existing transaction remains live. The coordinator closes acknowledgement admission and withholds the route while exclusion is unknown.

The fixture supervisor commits an exact restart hold, stops the designated old process, and denies restart from a fresh supervisor invocation. The cached commit fails. The coordinator still refuses the receive-only standby. When replay reaches the protected cutoff, it rejects a mismatched pinned source timeline, then accepts the verified direct successor. The candidate preserves the authorized read, and an independent Lean process recovers the original receipt after a lost publication reply.

The focused run passed with pinned PostgreSQL, SQLite and Lean. The old process and both registries belong to the same private test harness. The {bpref "partition-promotion-provider-refinement"}[deployment obligation] covers independent availability of the witnesses and resource fencing in the configured failure model.

## Integrated Kubernetes failure checks
%%%
tag := "kubernetes-failure-checks"
%%%

Choose {ref "check-loss-commands"}[a failure scenario]. Follow the same receipt from submission to recovery. The {ref "check-failure-evidence"}[evidence table] separates observations available at each boundary from the checks needed to relate them.

### Check the chart, builders and database separately

Run `nix build -L --no-link .#checks.x86_64-linux.helm-chart` to lint and package the {ref "kubernetes-helm-deployment"}[Hydra chart] and render its examples without a cluster. The check covers the backend with and without an evaluator, a primary web frontend with a stopped replacement, and two active frontends. It rejects an empty release, duplicate builder names and a shared hostname for both frontends.

The offline K3s driver installs `hydra-backend` from the local chart. The integrated browser scenarios then supply the assigned Service addresses to `hydra-web`. For each release the driver requires Helm status `deployed` in namespace `hydra` and checks Helm ownership on the expected live resources. Routing, worker responses and committed receipts need separate probes. The managed builder test installs only the backend with builder endpoints.

The `kubernetes-managed-builders` fixture exercises two {bpref "kubernetes-managed-builder-endpoints"}[managed worker endpoints] on different K3s guests. Each has its own SQLite authority and a preassigned grant. A Pod probes both Services. A native client tries each grant through the wrong Service and checks refusal before sending it through the intended Service.

In the focused run, both host workers staged signed derivation closures from a third guest. Each invoked `nix build` once and produced its output only in the intended store. The charge stayed intact after Nix exited while a gated descendant remained in the build cgroup. The test checked the join record and release of the exact slot after the cgroup drained. This run used matching binaries built in the pinned development environment with the production worker wrapper.

The three-guest `kubernetes-postgres-component` check follows an acknowledged SQL receipt through a writer crash. The focused KVM run observed synchronous replication with one required acknowledgement and two streaming replicas. The Lease, writer Service and SQL peer agreed on the primary.

After its guest stopped, a different member returned the original receipt and committed a second one. The former host rejoined as a standby, replayed both rows and rejected a direct write with SQLSTATE `25006`. This checks two receipts across one power loss. A partition requires separate exclusion evidence.

### Lose the writer while a descendant holds capacity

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

### Lose the evaluator or active builder

In `kubernetes-hydra-evaluator-loss` a `curl` client submits the Perl form from one surviving server through another server that has no local Envoy replica when the route is selected. The driver then crashes the evaluator guest with one completed and one open journal. After a new boot the test compares every report and binding on the retained disk and replaces the gateways.

The completed evaluation must remain closed. The outstanding build can still settle, but the interrupted producer's journal must stay open. The driver distinguishes this observation from an unreachable evaluator. This case preserves the journal disk and does not start a replacement producer.

`kubernetes-hydra-builder-loss` powers off the active builder on a guest separate from the database writer. Nix has verified the output but a descendant is still live and there is no whole-execution join. The driver syncs the disk before the crash.

The builder also hosts a standby, so the driver allows a temporary gap in writer readiness. Once the current and target primary, Lease holder and sole ready writer endpoint agree, the first such observation must match the original primary pod name and node. This check cannot establish continuous availability.

While the worker is unreachable, the driver polls the other jobset and must recover its earlier success by the test deadline. A fresh gateway can report the run as pending while it checks retained reports, even when evaluation and build have both succeeded. The affected evaluation must seal and its run must stay pending without a reported output path. More generally, the endpoint shows only the latest run. After a new admission, replaying an old trigger can recover its run ID without showing that run's overall status.

The driver checks a new boot ID, restores the PostgreSQL connection settings and restarts the worker on the retained disk. It replaces the frontend and retries the original trigger. The worker's `OBSERVE` call must report the same dispatch as `ACTIVE` without a result.

That answer means execution could be outstanding. It cannot prove a process survived the reboot. The test requires the original receipt, citation, claimed occurrence and held slot, one recorded launch and no join. It does not demonstrate resumption, reclamation of the charge or recovery after disk loss.

### Retry through concurrent gateways
%%%
tag := "check-concurrent-gateways"
%%%

Both concurrent gateway tests start their four guests in sequence. Each node must be ready and list its required images before the next starts. This avoids overlapping cold imports within the test. The two frontends still serve concurrently. The driver allows separate 150-second waits for the initial pair of pod names and for those pods to reach Running.

Each deployment must still pass its 120-second rollout check. The route checks and deadlines after the cut are unchanged. In a driver simulation, pods reached Running at 118 seconds and became ready at 128 and 130 seconds. Only the revised sequence accepted that schedule. It still rejected a stalled cold start or either stalled rollout.

The opt-in `kubernetes-concurrent-gateways` case uses one jobset and one PostgreSQL writer. It places two frontend pods on different K3s nodes behind the same Envoy route. Before submitting work, the test checks the ready endpoints and requires each pod's proxy log to show a request through the shared route.

The form client leaves the first reply unread. An independent SQL query confirms the committed trigger and the proxy log identifies the pod that returned the redirect. With a build descendant still running, the driver scales that deployment to zero. The route and writer must stay unchanged. A replay through the surviving pod must display the original run ID.

After the original evaluation seals, a new trigger must produce a distinct registration while the original build still holds the only slot. Replaying the first token again must name the original run without displacing the latest one. The driver checks the original receipt, grant, execution and slot and a single build invocation. This case ends before the second build. It does not test writer or host loss.

At `38786519` the initial rollout in `kubernetes-concurrent-gateways` timed out before any trigger. The replacement pod took about 118 seconds to reach Running. Both pods then showed only one of two containers ready. The log does not establish why readiness lagged.

### Lose both the replying frontend and the writer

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

### What does each observation establish?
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

## Scaling and reusing realization workers
%%%
tag := "warm-worker-checks"
%%%

`WarmPool.lean` exercises the {bpref "warm-worker-launch-gate"}[SQLite gate] with a controlled clock and replica provider. Grant and release between idle reads. The count must invalidate the old interval. Hold a superseded grant by itself and require continued demand. Lose the reply to a request for zero, then reactivate at one. The delayed old write must fail its version check.

`WarmPool.lean` replaces a scaler on an open idle gate without changing the grant count. The old scaler's close must fail and leave the gate open. The new scaler closes it and loses the reply to a simulated replica change. A third enrollment with a queued grant rejects the previous scaler's read and reopen. A fresh launch still fails while the gate is closed.

The replacement activates against a new provider version and the late write fails. The original grant must still match its charged assignment. Another claimant remains under its own prior scaler. A failed enrollment spanning a new, already charged claimant must leave the active scaler in control. The test uses real SQLite and scheduled calls to a simulated replica provider. It assumes a protected history and does not exercise a live cluster.

The test delays a serialized claim across a closed gate and a scaler restart. In the in-process gRPC handler the old worker cannot consume the held grant after a different instance is admitted. A replacement with the same desired count requires a conditional write and a fresh observation. Drop a successful reply before decoding it.

After another replacement, the prior instance gets a refusal and the current instance sees the existing claim. The superseded charge survives takeover and settlement of the successor. The test rejects bare, local and managed bypasses, malformed or missing gates and startup with the legacy `enabled` column.

### Exercise independent scaler lanes with a simulated provider

`WarmPool.py` drives the scheduler against simulated `kubectl` replies. A replacement UID, mismatched pins, a changed claimant, a missing revision or stale rollout status must leave the initially closed gate closed. A fresh ready observation permits activation. These checks use real SQLite and start no worker Pods.

While B’s first provider read blocks its lane, run `--inspect` on the same ledger. An unenrolled claimant must fail before any provider reads. A complete pass must distinguish Ready standbys from A’s matching admission. In a later pass, reject C’s mismatched Deployment UID but preserve its ledger fields, report A’s replacement with a mismatch and exit unsuccessfully.

Distinguish B’s missing pressure sample from a qualifying reading. Check the recorded provider calls and SQLite’s `PRAGMA data_version` for intervening writes. Once B resumes, require the same scaler to contract both standbys under the original epoch.

The same fixture checks {bpref "warm-pool-lanes"}[polling lanes]. Zero and JSON null for `parallelism` must fail before enrollment. With a limit of 99, `--once` still visits B then C in sequence. Start continuous polling with workers B, C, A and a limit of two. Block B’s first Deployment read. C must make no call, but charged A must activate from zero and report `running` twice before B resumes.

A barrier after the first pass would prevent both later reports. Release B and require B then C to report `waiting`, then both to report `scaledDown` in that order. Reject overlapping calls within a lane and require one enrollment epoch, A’s admitted instance, the original grant and charge and no launches.

### Watch the worker wake and bind to a Pod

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

### Replace a Pod with and without an active build

Delete the standby Pod. Require the Ready replacement as the Service’s sole ready endpoint while the gate still names its predecessor. Inspect again with the scaler stopped. Require B charged with the new serving UID, the old admitted UID and a false match. The replacement must report `UNKNOWN` for that handle. Bind it and require `START` to return `UNAVAILABLE` in a successful RPC, followed by a pending observation. Neither a disconnect nor a gRPC status of `UNAVAILABLE` can satisfy this check. The reply alone does not identify the cause.

Restart the scaler and wait for the replacement UID at the gate. Have the harness present the deleted Pod’s UID in a fresh `CLAIM_AT` call. Require refusal. At each checkpoint require the same current assignment with its charge held and no launch record. Let the ordinary scheduler dispatch it. Observe `ACTIVE` while the builder waits, release it and verify settlement and output.

Require a fifth grant to reuse that replacement while the baseline is still occupied. Let the baseline finish independently. For each completed build, verify the bytes in the intended store and absence at the other.

Stop the scaler with the fifth build claimed and delete its Pod. Require a new Ready Pod while the launch gate still names its predecessor. Start a replacement scaler. The Deployment must keep the second activation label while its scale revision changes and the gate moves to the replacement UID. The original charge must remain pending. Try dispatch again and require the replacement to refuse recovery of the direct binding. Beyond the grace interval check the same claim and charge, with no duplicate launch. The final build remains unresolved.

These are separate observations of a trusted cluster and ledger. A UID does not authenticate a worker or distinguish container restarts within a Pod. The test checks the container ID separately and presents the old UID from the trusted driver. It preinstalls the derivations and injects neither a cache failure nor a delayed physical deletion. Rebinding does not prove that the earlier daemon build stopped.

## Warming a standby before the next grant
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

### Check the baseline relay with scripted samples

`lean-tests/BaselineRelay.lean` supplies synthetic CPU counter pairs to the producer and calls its unary handler in process. Repeated reads with fresh challenges preserve the same pair. A reply for another challenge fails decoding. A wrong population or boot, missing or reset counter, future time, stale endpoint, or overlong interval leaves the file absent. The relay preserves the original pair in a real file.

The fixture rejects reserved names even in mixed case and accepts shorter or nonhexadecimal lookalikes. With the same charged source, start time and input watermark, it reads 500 milli-threads before replacement and consumes the later zero without a signal. After a zero replaces a high reading, neither replay with a newer UTC stamp nor regression of the stamp with a newer elapsed endpoint can replace the zero.

The scaler reads that file against real named SQLite grants. A high sample consumed while the source is uncharged cannot warm a standby after the source gains a charge. Fresh pressure requests a replica while its launch gate remains closed. A lost reply and a subsequent sampling failure leave the file unchanged. Another accepted reading and simulated readiness open the standby before its own grant.

After both grants, another meter failure leaves both charges held. The source gate stays closed throughout. The sample concerns a population and provides no evidence of execution or quiescence. The test exercises production file and reconciliation operations with explicit writer turns and simulated replica responses. Network service, independent scheduling of the writer and host measurement require separate evidence.

### Interrupt and resume a live pressure source

The opt-in `kubernetes-warm-pressure` check of the {ref "warm-pressure-deployment"}[pressure rule] shares the three guests and grant path of `kubernetes-warm-pool`. The first Nix build waits and then runs a bounded CPU loop in the primary host’s dedicated `nix-daemon.service`. The fixture disables separate build cgroups there and checks that the labelled builder belongs to the service cgroup.

It checks the one-shot `--baseline` reading before starting `hydra-phase-collect --serve-baseline` on the primary host. A separate `--relay-baseline` process on the queue host polls it over gRPC and is the only writer of the sample file. The test provisions the expected boot, unit invocation and population independently. The readings include the daemon and its descendants. Attribution to one job would require additional evidence.

The relay starts before the source. Missing and low readings must leave the standby cold. The driver freezes the scaler while a busy reading arrives, stops the source and waits for expiry. On thaw the scaler must leave the standby cold with that same file.

The continuous scaler has two lanes. After the expiry check, a test client on the ledger guest delays the next Deployment read for primary A before invoking the real K3s client. Standby B must complete at least two cold turns while A waits. Restart the source. Before releasing A’s read, require B to activate and its gate to admit the Ready Pod’s UID. Only A may have an intent, grant and launch. The same process must still be waiting with no competing A read or successful A turn. After release A must report `running`.

The controller’s activation reason must match both the elapsed end time and the rounded rate of a fresh relay publication before a second registration exists. The rate must reach 100 milli-threads. The `Dedicated daemon milli-threads` marker records the rate in `activated` and the endpoint in `clockUsec`. An earlier turn may have started the rollout. The same ready pod and container must then accept the second grant.

The driver stops the source again during this build. Failed polls leave the last reading unchanged. Allow for one turn already in progress. The next turn can still use the exact final high reading once. Require at least two more running turns with no pressure while the grant remains held. The charge must survive the idle grace and the standby must contract after release while the primary remains charged.

With the source still down, a third grant must reactivate the standby in a new pod with no pressure signal and produce its selected output. Check that only B reports pressure, always from A, with strictly advancing endpoints. Require exactly two B activations. The test assumes a trusted route, compatible clocks and an isolated daemon. It does not measure a latency improvement.

Run `nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-pressure.x86_64-linux`. As with the grant-only check, allow 8 GiB guest RAM plus host overhead and three 20 GiB virtual disks.

## From jobset forms to a second worker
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

## Comparing worker placement and cache traffic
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

### Reading the comparison

`thirdLocalityMinusReference` reports signed differences for job three. A negative `archiveBytes` means the cache wrote fewer successful archive body bytes in the locality run. Check `metadataBytes`, `failedBytes` and `totalBytes` too. Extra probes or retries can outweigh an avoided archive. The test requires no particular sign for these differences.

In one opt-in pair using the runtime from `2f038c46` and test drivers matching `d2c0d2ea`, locality moved job three from A to B. Archive bodies fell from 632 bytes across two responses to 496 bytes in one. Metadata rose from 1,140 to 1,765 bytes. Total response bodies grew by 489 bytes, from 1,772 to 2,261. These are body bytes only. This single-job comparison did not use grouped probes. One pair cannot establish a consistent saving.

Each arm’s `http` section gives response counts and bytes by worker in A, B order.

* `initial` covers the first two jobs, including the deliberate 404 and retry.
* `planning` covers the third grant and a second reconciliation without advice, before dispatch.
* `execution` covers dispatch through the third result. `third` sums planning and execution across both workers.

A server can log 200 before a write fails. The fixture pairs each request with a flushed response of the expected length. It counts 200 responses for archives and metadata separately, 404 error bodies as failures and every retry separately. HEAD responses count with zero body bytes.

An unfinished write invalidates the measurement. These checks require a complete server log, dedicated Pod or agent addresses and no competing clients. They omit headers, transport overhead, other services and verification costs. They cannot establish client receipt, speed or general network savings.

### Matching the work

One managed Iets evaluator on the K3s server publishes to a signed file cache. The scheduler checks eligibility from that directory and workers use its HTTP view. Both agent daemons start with Bash. Check the worker image’s `NIX_SSL_CERT_FILE` against the pinned certificate bundle before import. The test uses HTTP without a TLS handshake.

1. Each form offers realization to A then B. The first job seals and occupies A. Switch the evaluator’s publication profile on the same journal. A sibling blocks the second seal. B must wake for the second grant. Hide its new text archive. Require successful derivation metadata, a 404 on the text and a charge without a launch. Restore the archive and retry the same grant. Partial imports are possible. Both builds must settle before releasing the sibling.
2. Leave the scaler running. Switch profiles again. The third job produces a fresh derivation and output using the second job’s exact text input. Check the original Pod and container identities, launch gates and free capacity. Against the published closure A lacks the derivation and text. B lacks only the derivation. Sum advertised `NarSize` over each gap.
3. The reference must choose A with no worker cache requests during planning. With locality, both workers must read derivation metadata and the proposal must select B with `phaseAdvice` set to `changed`. Neither arm permits archive requests or changed registrations before dispatch. Check the actual grant and charge, then require another sweep without advice to preserve the grant.
4. Only the winner may contact the cache during execution. A must fetch both missing archives in the reference run. B must fetch just the derivation in the locality run. Neither needs a Bash archive. Verify the received paths and the same output bytes. The other worker must still lack the third derivation and output.
5. Observe live results. Compare the interval from just before B’s last release to observing contraction with the 95-second grace. Replay all three forms after B contracts. Require unchanged receipts and no new cache requests. A’s jobs still expose live output paths. B’s jobs retain success and only the evaluator-reported paths.

Each guest signs the preinstalled Bash closure locally and discards its private key. Check the publisher’s separate signature on each derivation and text input by removing content-address assertions from private metadata copies. Nix must reject these copies without a trusted key and accept them with the publisher’s key alone.

The served entries retain their content addresses, which can suffice without a signature. The {bpref "named-staged-start"}[staging check] assumes stable stores, truthful metadata and trusted routes. The fixture trusts synchronous build completion. It compares only while both workers can answer. The {ref "worker-locality-checks"}[two-store check] also distinguishes equal path counts with different sizes.

## Timing a fresh Pod per request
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

# Bounded dispatch reconciliation

For a placement decision follow {ref "check-load"}[the measurements], {ref "check-planner"}[the proposal] and {ref "worker-locality-checks"}[the choice of store]. A worker still needs {ref "check-grant-retry"}[an admitted grant]. If a controller disappears, check {ref "check-worker-recovery"}[the launch and settlement evidence].

The {bpref "bounded-dispatch-reconciliation"}[bounded reconciliation] `#eval` in `lean-tests/denotation.lean` runs one pass with injected discovery, an in-memory grant model, and caller-supplied work and evidence checks. A duplicate generation receives one dispatch lookup, and results preserve first occurrence order. Two workers overlap under a bound of two. A third starts when one slot opens while the first worker is still gated.

The first worker fails. The second observes a grant whose replacement during work causes its attempted resolution to return stale. Both generations remain pending. The third reads a replacement grant and commits with its accepted evidence. The fourth has become terminal before its dispatch lookup, so the pass skips its work. The fixture also checks rejection of zero concurrency, propagation of a discovery error, and lack of dispatch lookups after failed or empty discovery. A focused run with the pinned Lean toolchain passed.

The {bpref "dispatch-reconciliation-observations"}[runtime trace bridge] observes the same fixture calls. The test requires distinct typed paths for stale resolution, a committed decision, an absent dispatch, and a successful empty inventory. A separate pinned SQLite probe exercises the bridge at the callable adapter boundary, including a lost reply after a real commit.

## Atomic reservation and grant
%%%
tag := "check-grant-retry"
%%%

In `lean-laws`, `PostgresLaunchRecovery.lean` opens two controller handles against one PostgreSQL authority with two of three slots held. An exclusive lock on the pool lets the driver observe both fresh requests blocked without receipts or assignments. Releasing the lock must yield one grant and one capacity refusal.

After reopening, the losing operation must remain refused until the winner's unused grant retires and releases its slot. The same losing operation then takes that slot. After both retire and PostgreSQL restarts, both grant receipts must remain and neither dispatch may revive. This exercises concurrent clients of one store. A race through separate live frontends needs its own check.

The SQLite adapter requires a failed command batch to leave earlier writes in the same transaction uncommitted. The `lean-laws` check runs `lean-tests/SQLiteTransactions.py` against the pinned client. It verifies a successful control transaction, then induces a uniqueness error after writing a second row and printing a tentative result. A fresh process must see only the control row. The check uses both a command argument and a single line on standard input.

Two Nix-provided shells returned an error for this probe. The tested 3.54.1 build rolled back both batches. The tested 3.53.1 build retained the second row in both cases. Splitting the statements over several input lines hid the problem. Run `python3 lean-tests/SQLiteTransactions.py /absolute/path/to/sqlite3` in the pinned development environment before substituting a different client. The runtime accepts an explicit executable without running this probe.

The {bpref "worker-ledger-continuity"}[ledger checks] give two SQLite files identical grants. `SQLiteLineage.lean` replaces the file behind open handles for unit slots, named capacity, scoped reservations and reservations with evidence. Reads, decisions, releases and retirement through the old handles must fail.

In a second case the controller has already read one evaluator's seal when the quiescence callback switches ledgers. The other ledger has the same key, assignment and claimant but a different operation and journal. Its request must remain pending and charged. Restoring the first file permits the original settlement.

### Recover the original grant or withdrawal

The `reserved-grants` fixture exercises the same {bpref "unit-reserved-completion-store"}[unit-slot interface] with SQLite and PostgreSQL. Two calls for different requests contend for the last slot. The fixture settles the winning hold, retries the earlier capacity refusal, and kills that caller after the grant commit and before its reply.

A fresh caller recovers the exact receipt and current hold. A separate case checks that a settled pending assignment keeps its stamp available to a fresh planner. An old grant replay creates no new hold, while a new proposal using that stamp can install a successor.

The {bpref "postgres-managed-worker-launches"}[PostgreSQL launch fixture] races two independent database clients for one held grant and loses an acquired permission's reply before immediately restarting the writer. A cold Lean worker recovers the exact occurrence and settles it after retaining checked quiescence. The fixture also checks that a delayed claim cannot reopen an unused retirement, another grant cannot reuse the occurrence, and an unrelated hold remains charged. Promoted-writer correspondence remains open.

The configured deployment fixture drives the compiled worker through native gRPC against a SCRAM PostgreSQL endpoint. The supervisor and detached executable read the same authenticated service and exact launch claim despite incompatible ambient PostgreSQL settings. The detached reader rejects a different pool. Injected systemd and Nix commands check that the ambient password is absent, supply a checked output, and let the worker complete and settle its held grant. The separate managed Nix VM supplies the real systemd and Nix process boundary.

The three-guest run passed against both pinned SQL engines with the packaged Lean verifier. An independent Lean probe also ran two sweeps against the same held assignment and observed both work callbacks starting. The accounting tests bound recorded holds. Worker execution admission needs its own correspondence to account for each physical start against a hold.

The receipt lookup cases passed on both engines. An operation refused for capacity leaves no receipt. A recorded rejection or grant remains readable through settlement and replacement. In the PostgreSQL case, an independent controller reads while both contenders wait on the pool lock, observes no receipts, and later reads the winner's exact committed receipt. This distinguishes observation of a committed snapshot from a fence on a later grant.

`SQLiteProposalRetirement.lean` exercises the {bpref "reserved-grant-runtime-trace"}[grant retry]. It drops a reply after commit and checks that the hold exists. The retry must send the identical proposal to the same store and recover assignment zero. The confirmed result must offer no further retry.

The executable admission fixture starts with a prepared proposal, omits its scope temporarily, and admits an independent ready request. An explicit matching fresh withdrawal prevents preparation, and a mismatched retained payload leaves the pending call live. The exact withdrawal fences the original operation and allows a distinct alternative alongside the competing hold. Restart with an empty policy recovers the same fence and dispatch. Malformed policy and omission of the initialized mode both cause the scheduler to refuse startup.

The `lean-laws` {bpref "sqlite-reserved-evidence"}[joint authority] fixture reopens one SQLite ledger in three processes. A committed success retains its exact reference when its reply is lost, a stale assignment cannot replace it, and completion leaves the physical hold charged. The test separately releases a superseded assignment and races contenders for the last slot.

Status-only, scoped evaluation, and unreserved evidence remain separate authorities. A private Nix store supplies a verified closure to the {bpref "shared-evidenced-realization-lease"}[evidenced shared lease]. After commit and before release, reopening recovers the same prepared reference and settles the hold without a new launch permission.

### Bind the grant to a worker and ledger

The `NamedRealization.py` regression runs a real Nix build across scheduler restarts. A changed scope and a missing charge must prevent a fresh worker claim. Under the default direct worker policy a completed job can still hold its capacity. An explicit whole-attempt success assumption permits a second full-demand assignment. In the managed case, the join observation must include descendants.

`WorkerStartup.py` rejects a remote authority mixed with a ledger or managed execution, a malformed route and a misplaced trust setting. `NamedAuthorityGrpc.lean` checks the {bpref "named-authority-receipt"}[reply decoder] against all 21 result tags. Changing the invocation, scope or history invalidates the reply. An injected claim that consumes permission and then throws must return `UNAVAILABLE` without a receipt. A retry must report `alreadyClaimed`.

The gRPC driver repeats all three claim outcomes for a bound request. Keeping the invocation and dispatch fixed but changing only `Pod-A` to `pod-A` invalidates the echoed receipt. Missing, invalid or repeated instance fields and an instance on a different operation must fail before the authority is called. The lost response case covers both claim forms.

`NamedAuthority.lean` binds two workers to the same assignment. Only the current instance runs the test action. After another rebinding the worker that started it can still commit the outcome, attest quiescence under the explicit test trust policy and settle once. Its local result remains visible.

`BaselineRelay.lean` checks the standby instance on pressure activation. These tests assume truthful worker identity. They simulate routing and replacement, start no actual builder, and do not establish network authentication, remote result recovery or migration correctness.

The offline Helm test checks the exact Pod field reference, both rendered worker configs and disabled token automount. It rejects missing, false and string warm flags and a static instance field. `WorkerStartup.py` exercises malformed identities, contradictory configuration and ordinary direct compatibility by stopping at an invalid listen address after worker configuration. These checks do not establish runtime environment injection or actual SQL permission behavior. Pair them with the gate tests and the K3s fixture.

The chart check also renders a cache on just one worker. It checks HTTP and HTTPS URLs and per-worker trust settings. It rejects credentials, query options, fragments, malformed public keys, duplicate key names and attempts to add settings through a key.

For the worker probe the chart test accepts a 256-byte store identifier. It rejects a 258-byte multibyte identifier, empty or malformed values and a worker with an uncached second scope.

### Stage the derivation before execution

`lean-tests/DerivationReplica.lean` stages from a file cache and takes its archive directory offline while leaving the metadata available. An already complete worker succeeds. A cold worker and a worker with corrupted local input fail. `lean-tests/WorkerStartup.py` checks the direct mode and invalid routes before binding a port. These checks exercise isolated stores and startup parsing, with no claim about a live Kubernetes route.

`DerivationReplica.lean` also drives the named realization consumer with a SQLite cursor and fresh worker handlers in process. An ungranted request needs no worker. With a grant held and archives unavailable, require a {bpref "named-staged-start"}[preflight] failure, an unchanged assignment, an unrecorded permission and no action or output.

Restore the archives and change the admitted instance. Repeat the sweep on the same store. Require one call to the replacement’s realization action, the expected output bytes and settlement of the original grant under the same operation.

For a second grant, consume the permission directly at the authority without starting the action. Change the instance again. Require the fresh direct worker to refuse Bind and the sweep to fail with the claim and charge intact, even with the first output available. The test sets the gate explicitly and trusts return from the synchronous action. It exercises neither network loss nor Kubernetes replacement.

The Linux `NamedRealization.py` check repeats its build with direct workers configured only with gRPC routes for reservation operations. A relay substitutes an independent authority with the same grant, claimant and descriptor. Both reservations must stay charged with no launch. In another ledger the relay cuts the authority reply after a committed claim.

Retrying at the live worker and then a fresh worker must leave that grant pending and charged with zero Nix build calls. Cutting the worker’s Start reply instead must allow a fresh scheduler to observe the gated builder and complete the original grant after one Nix build call. The processes use loopback and a shared filesystem. This checks operation without a worker database setting. Host isolation and transport authentication remain deployment obligations.

The {bpref "managed-nix-joined-failure"}[managed failure policy] regression supplies retained command records to the file-backed worker and uses real SQLite. It checks that uncertain or unrelated observations cannot decide a current request. With the policy enabled, a lost resolution reply permits recovery of the same failed decision.

Even then, releasing the charge requires separate quiescence evidence. The test exercises a prior revocation and the default policy as controls. The fixture supplies the command records, so it leaves correspondence with the operating system open.

In `NamedFailure.lean`, a second ledger records the same grant and launch claim. Its worker must refuse the first ledger's execution directory. The detached reader must reject the foreign claim, and the running worker must refuse a join after the directory loses its ledger binding. The other request stays pending with its charge intact.

### Retain the selected closure across collection

`NamedRetention.lean` checks {bpref "named-worker-retention"}[retention after settlement] with a named SQLite grant, a managed journal and two private Nix stores. It supplies a synthetic joined result for `dev`. No worker launches a builder. Retention must fail before success, retirement or recorded quiescence. The superseded grant must fail even though it has the same work descriptor as the winner. A changed demand, missing checked result, different store or mismatched reference must leave no binding.

After settlement the adapter roots only `dev`, whose closure includes a prerequisite. Garbage collection must preserve both paths and remove an unrelated control. Reopening the execution boundary and root registry must recover the exact reference. A separate check simulates a missing provisional link. A retry without that link needs an active registry binding. A wrong key or a released binding must block the cleanup callback.

To test {bpref "nix-publication-recovery"}[publication recovery], the fixture copies the closure to the receiving store and reserves a registry key there. Collection before root installation must remove both paths. It copies again, discards the reply to `ensure` and reopens the receiving registry in the same process. A read-only check must recover the prepared reference, root and closure metadata before the fixture releases the source. Collection in both stores must now leave only the receiving copy.

`checkRecovery` must accept the receiving observation both before source release and after source collection. A different key, the source reference, an observation with the wrong tag or the source receipt in place of the receiving history must each fail.

Deleting just the receiving root must yield a pending observation even while both paths still verify. Another collection must remove both paths. Observation must still report pending without reinstalling the root. Explicit release leaves a distinct tombstone. The source must reject reuse of the released reference and key while retaining success with no held capacity. This tests reply loss in one process. It leaves cross-host crash recovery open.

### Recover delivery after a partial publication

`NamedDelivery.py` and `NamedDelivery.lean` count archive response bytes from a loopback binary cache during {bpref "named-receipt-recovery"}[named receipt delivery]. A cold receiver downloads the selected output and a prerequisite once each. The next output shares that prerequisite and needs only its own archive.

A different registry using the same store needs no archive bytes even after the prerequisite archive disappears. A cold store must fail then. The check rejects changed dependency metadata and corrupt local contents before retention. After cache shutdown, an active registration recovers the original reference with a fresh tag. These counts exclude metadata, headers and retries outside the fixture.

`NativePublication.lean` checks {bpref "native-retained-publication"}[historical publication] with an unsigned two-path closure created by `builtins.toFile` in a private Nix store. The fixture supplies the build report and launches no worker. After losing a completion reply it recovers the original receipt.

A pending copy of the ledger and a different ledger with identical terminal bytes must both fail before creating the receiving store or any roots. A SQLite trigger then aborts the publication commit after retention. A fresh process completes the prepared publication without the source and discards the reply.

The next process must verify the root and its dependency at the destination. Adding a leading space to the recorded reference must invalidate both current observation and replay. After restoring the reference, the test removes the root. This leaves the artifact bytes in place but withdraws the current retention observation.

Replay must reject a changed destination, authority, store selector, namespace or root directory, a missing or altered binding, and a malformed reference. Exact replay recovers the historical publication without reinstalling the root. Lean also checks that a current observation for one completion and destination cannot serve another pair. The deployment must protect the ledger and root registry and preserve the origin dependencies through transfer.

The one-slot fixture requires explicit settlement before a second grant can reuse the slot. The separate unmanaged HTTP case observes both charges still held.

## Measurements behind a placement decision
%%%
tag := "check-load"
%%%

The `lean-laws` placement fixture offers two forecasts with quiet intervals preceding a resource burst. Overlapping both bursts exceeds CPU and memory limits. A staggered placement satisfies the supplied limits and passes the exact validator. The example concerns the given forecasts and capacity snapshot.

The {bpref "phase-forecast-feed"}[phase feed] fixture loads committed profiles in the Tribuchet archive schema with explicit measurement assumptions and checks that the generated JSON changes the durable queue's placement under CPU and memory estimates. Missing quantities and mismatched workers or work kinds preserve the baseline placement.

Archived builds and legacy charges without a work kind can inform realization only. An explicit null kind is invalid. An independent native profile file exercises exact execution attribution, measured zero memory, and time grids that extend past a recorded profile. Missing clock and population declarations decode and leave advice unavailable. A running archive profile is incompatible with an elapsed grid.

The mixed case in `PhaseTelemetry.lean` supplies synthetic native profiles for an evaluation on A and a realization eligible on A or B. The CPU and memory estimates move the realization to B. The in-memory comparison and the queue's local planner reading the serialized forecast must agree. Changing the evaluation request to a realization leaves the original placement in force. Forecast accuracy on live workloads remains open.

### Attribute a sample to a managed build

The {bpref "managed-realization-cgroup-telemetry"}[realization collector] fixture uses the file-backed managed admission gate and a deterministic systemd view. Wrong grants cannot attach. Zero readings, an unavailable gauge, and a resetting cumulative CPU counter retain distinct interpretations. A new invocation at the same unit path ends the old observation. The whole action still returns its original result and the boundary retains its own quiescence observation.

A separate check of the {bpref "linux-phase-meter"}[shared Linux meter] uses simulated `systemctl` responses and fixture files. Attachment must reject a mismatched invocation or ambiguous properties. Changing the cgroup path or replacing the invocation between the checks around a reading must invalidate that reading. Even a larger CPU counter at the same path cannot connect two invocations.

In `RealizationTelemetry.lean`, `hydra-phase-collect` must still return a profile array by default. With `--recording`, a missing, zero, future or duplicate service start timestamp or a different invocation must fail without output. The fixture checks the admitted occurrence, unit and `launch` reference to the service's main process. Monotonic clock readings taken around the command must bracket the recorded interval.

The fixture passes that recording to `hydra-phase-forecast` with a hypothetical idle baseline. Placing the one observed interval exactly on a slot must preserve its measured zero CPU charge. Moving the proposed launch one microsecond later leaves no fully covered slot and must remove the offer.

The `managed-nix-worker` VM collects one interval from the build service while its sandboxed builder waits on a pipe. Independent clock and cgroup readings must bracket the interval and its CPU use. The driver checks the service invocation, admitted occurrence, positive charged memory and unavailable runnable demand. A wrong descriptor before settlement and a new collection after the join must both fail.

After settlement the driver projects the saved recording with a hypothetical idle baseline. Exact alignment must reproduce the rounded-up CPU average and sampled memory. A one-microsecond shift must leave no usable slot. The recording covers one service interval and cannot establish the cost of work outside the service.

### Project a partial recording onto the planning window

Fake owned-process providers exercise the {bpref "phase-measurement-source"}[common sampler] without platform services. They retain execution identity, memory basis, clock, zero readings, and unavailable quantities. The prefix ends when a provider reports a replacement. Different providers on the same measurement basis produce matching forecasts. The fixture distinguishes footprint from charged measurements, whole owned-process from single-process measurements, and running from elapsed intervals. A macOS runtime check remains open.

`PhaseSampler.lean` checks the {bpref "elapsed-phase-recording"}[elapsed sampler] with a seven-microsecond offset. A running-time clock or an initial reading before the reference event yields no recording. A measured zero and a missing CPU reading remain distinct.

`RecordingForecast.lean` feeds two partial recordings through the forecast executable and the queue reader. A missing reading on one worker and a missing baseline on the other leave one common CPU slot. At the start of the validity interval the reference planner moves the evaluation to the worker that fits. At expiry the queue keeps the original plan.

The same fixture tests the {bpref "queue-recording-forecast"}[recording configuration] against two captured grant calls. With matching inputs the planner runs twice and the queue proposes B. Changing B’s descriptor leaves the planner snapshot identical but suppresses the advisory call.

An omitted alternative, a different ledger or claimant, an expired window or a missing recording also keeps the original proposal for A. These checks use synthetic histories and stop before submission. The operator must justify the recordings and baseline for the current workload.

A separate projection in that test checks {bpref "recorded-cpu-slots"}[CPU rates] in two 100-microsecond slots. A single interval containing 100 microseconds of CPU over 200 microseconds gives 500 milli-threads in each slot. Splitting the interval at the boundary and recording all the CPU in the first half gives 1,000 then zero. Spreading the same CPU over a single 300-microsecond interval gives 334 in both slots after rounding up. An interval average cannot bound a shorter burst.

### Compare process readings with charged load

On Linux with readable procfs, `ProcessRecording.lean` runs the same Iets expression in two local worker roles and compares their two MiB results. Bash reports readiness before the first reading and waits for the sampler before handing off to Iets. The second reading follows the first result byte. Both must identify the same PID and start tick.

The process CPU counter covers the launcher during the interval and all Iets threads, excluding child processes. A short evaluation can report zero CPU ticks even when elapsed time exceeds a tick. The fixture hashes a shared four KiB input 32,767 times after the first known digest to give the counter time to advance. It still requires a positive tick increment and a pipe small enough to keep the writer present.

Two Bash processes take turns running a bounded loop. The fixture measures both processes during each loop. It sets each worker’s advisory limit to its historical CPU rate plus its measured busy rate minus one milli-thread. Three SQLite trials reuse those limits and the same two Iets histories with a {bpref "metered-recording-cut"}[metered baseline].

With A busy the grant moves to B. Withholding B’s final CPU counter gives `unavailable` and keeps A. Reversing the load preserves A. Each trial checks the reported planning effect, operation, descriptor and single hard hold. Both processes remain alive during planning. Their measured rates need not persist. The trials establish neither relative speed nor safe physical capacity.

`HeldLoad.lean` exercises the {bpref "held-load-projection"}[competing load estimate] with two simulated meters on separate clocks. A worker already using 334 milli-threads would exceed an advisory limit of 1,000 with another 667. The reference planner chooses the other worker when it has a free slot. A missing observation, a prediction ending one microsecond too soon or an occupied hard slot prevents that change. This test supplies the readings directly.

`MeasuredAdmission.lean` checks {bpref "scoped-load-observation"}[observation scope] with two handles to the same SQLite ledger and identical planner snapshots. The local policy supplies synthetic histories and meter readings. A fresh observation moves the proposal from A to B. Replaying the first reply through the second handle leaves A selected with `unavailable`. A new reply can select B again. Idle readings preserve A.

Changing only B's operation, claimant, expected assignment or descriptor source leaves the planner snapshot unchanged. The fixture's local policy checks each bound call and withholds advice in all four cases. A mismatched domain, ledger or pool, a missing meter and a failed read also leave A selected. Rolling the clock back, reaching expiry or moving the SQLite file during comparison must discard the change. The test checks the planner calls, the reported effect and the exact proposal. It submits no grant.

### Replan while an assignment remains charged

`MeasuredQueue.lean` drives the durable queue against SQLite with synthetic histories, a controlled clock and simulated meter readings. The inline reference planner initially places an evaluation on A and an unrelated realization on B by first fit. The measured comparison swaps their destinations.

The fixture compares each grant for the queued work with the selected offer and checks the charges. Changing the evaluation source invalidates the history match before any meter read. Reaching the expiry time after the read also preserves the original placements.

With only one shared slot, the comparison moves just the evaluation to B and the realization receives no grant. In a separate race a rival takes B during the meter read. The comparison still proposes the swap, but initially only the realization on A and the rival on B receive grants.

On Linux the managed worker on A builds the granted derivation in a private Nix store. The fixture checks that `out` was absent before admission, a different output cannot resolve and the returned path contains `realized`. On other platforms the fixture supplies a simulated realization. Repeating Start must launch no second build. The charge must survive completion until the fixture reveals the execution boundary's join receipt.

Even with A free, the next queue pass must preserve the exact pending proposal for B. Once the rival releases B, the original evaluation must receive its grant. The fixture invokes Iets with `--no-instantiate` and checks a single successful report in SQLite. The seal alone must leave the grant charged. A test callback supplies join evidence. Repeated settlement must leave all charges clear and no pending proposals. These controlled observations establish neither operating-system quiescence nor improved execution speed.

## Standalone gRPC placement
%%%
tag := "check-planner"
%%%

The `scheduler-grpc` check probes the {bpref "grpc-snapshot-planner"}[reference listener] from a second guest and the HiGHS listener locally. The latter probe must fail after stopping the listener. In a separate native control, a missing solver still allowed a serving health reply while a valid `Plan` returned `UNAVAILABLE`.

The fixture uses the compiled reference planner and an independently generated protobuf client on separate NixOS guests. It submits mixed evaluation and realization requests, exercises cumulative CPU and memory charges, and changes the available work and held load. It verifies typed errors for invalid snapshots and exact placement identities for accepted ones.

Two independent channels send different snapshots using the same work identifiers, and each observes its own correlated plan. A fresh planner process returns the same result for identical input. The test observes planning replies. The reservation and worker fixtures exercise those subsequent effects separately.

The {bpref "direct-gateway-placement"}[direct gateway placement] fixture drives the same pool used by the process-local gateway. A native loopback planner selects a different worker from the built-in policy. An unavailable planner, an empty selection, and an unoffered worker produce no charge or worker call. When a competing call fills the worker while another plan is outstanding, the dispatcher observes a new snapshot and uses another eligible worker. Each call returns its own live charge on completion.

### Check large replies and receive limits

A focused native RPC check sent 192 requests with 1,536 offers in a 129,980-byte payload and recovered the expected 48 placements. It also verified the size error for a payload one byte above the application limit. A separate native Lean client check exercised reply reconstruction and validation. The selected case gives a wire and planner smoke test.

The `lean-laws` receive-budget fixture sends an oversized unary length prefix before the caller finishes the request. The server refuses it before invoking the method. Later body frames on that stream continue through HTTP/2 flow accounting without being retained. The same connection then accepts an exact-limit request and a normal two-message streaming response.

The pinned HTTP/2 unary client could report a timeout after 200 receive attempts even with time and bytes left. Hydra's bounded unary calls derive the attempt limit from the wire byte budget and keep the absolute deadline. In `GrpcReceiveBudget.lean`, a loopback client reads at most 16 bytes at a time. It must recover an uncompressed 4 KiB reply byte for byte after more than 200 reads within an 8 KiB wire budget. A separate call with a 1 KiB budget must fail at the receive limit.

`JobsetRegistryGrpc.lean` receives an uncompressed inventory of 256 entries. It checks the entry count, the final invocation and the 15 MiB total binding size. A separate page of 80 entries exceeds 4 MiB. An oversized inventory and a two-message unary reply must both fail.

### Compare the reference planner and HiGHS

The `scheduler-highs` check uses the pinned HiGHS executable with CPU and memory limits and existing holds. First-fit takes one large request. HiGHS selects two smaller requests, including an evaluator and a realizer, whose full offers pass exact validation. A saturated model produces a checked empty plan. Fixtures also exercise a time-limit report with and without an incumbent, malformed columns, and a solver-declared feasible result that exceeds the snapshot capacity.

A separate two-stage test in `SchedulerHighs.lean` passed with HiGHS 1.16.0. The solver first chooses an evaluation and a build under scratch space and machine slot limits. The fixture then calls HiGHS again with only these requests and synthetic CPU forecasts.

Swapping the available early and late intervals on A and B reverses the placements. Both complete plans must pass validation against the original offers. When only the build fits the forecast, the scheduler keeps the entire first plan. Run `nix build -L --no-link .#checks.x86_64-linux.scheduler-highs` to check both stages directly.

The same `scheduler-highs` check also runs the durable queue against a loopback gRPC planner using the pinned solver. The first solve can choose either worker for a single evaluation. Before returning that answer, the fixture supplies CPU estimates that make only the other worker fit. This forces the comparison to change the placement regardless of how HiGHS breaks ties. SQLite must record the second worker's original operation, claimant and descriptor with one hard slot held. The test uses synthetic charges and stops at the grant.

The durable queue fixture launches `hydra-scheduler reconcile` with {bpref "remote-queue-placement"}[an external planner]. A successful reply selects a different realization worker from the inline policy. An invalid worker in a batch, an extra unary response message, a refused connection, and a peer that stalls during the HTTP/2 handshake all leave the new work ungranted.

The queue recovers the original receipt despite the unavailable plan and charges the same retained hold. A wire fixture varies the actual HTTP/2 headers and trailers around the same protobuf plan. It rejects a wrong media type, missing or duplicate HTTP status, and duplicate content type or success trailers. A non-success gRPC status remains observable, and a parameterized gRPC media type is accepted.

The {bpref "queue-locality-forecast"}[locality check] in `lean-tests/Locality.lean` runs the named SQLite queue with inline planning and with an in-process adapter to pinned HiGHS. Synthetic transfer estimates make the first solver choice more expensive regardless of ties.

A change must preserve the selected worker’s exact grant inputs and hard CPU demand. Missing, duplicate, stale or mismatched estimates, excess CPU demand and a failed second solve must keep the original placement. Competing forecast files must be refused without a grant. This check stops at admission.

### Bound queue reads and recover the next page

The `lean-laws` fixture in `DurableQueue.lean` runs `hydra-scheduler reconcile queue.json --once` against SQLite and a scripted loopback planner. The planner selects one evaluation on B from two requests competing for one slot. A second RPC carries only that evaluation's offers, preserves their slot charges and adds CPU estimates. In the case that moves work to C, the forecast marks seven of eight CPU units as held. Only C fits. A separate case leaves room for B and retains that offer.

The peer receives no second planning request if the forecast is disabled, missing or malformed, an evaluation offer lacks the correct work kind or the comparison request exceeds the configured 1 KiB limit. A missing response message on the second call yields `unavailable`. A valid reply selecting no work yields `declined`. All these cases retain B. If a rival takes the slot during comparison, only the rival receives a grant. Separate local checks retain a valid first plan when comparison throws and reject a first plan for a different snapshot.

The bounded-window case registers a backlog larger than the protobuf payload limit with one request that exceeds that limit by itself. The queue reports and skips that request. It rejects a batch containing an otherwise eligible generation outside the current window and leaves the stored cursor unchanged. Independent `--once` processes advance through different windows after valid empty replies.

A stale cursor write is refused after a full wrap, and changing the configured set of evaluation scopes has its own anchor. A later running queue offers both alternatives for the next generation and retries with the remaining alternative after an exact policy veto. It wraps and admits work from the original window. A delayed-response case spends most of the sweep budget on the first exchange and verifies that a later fallback reply cannot renew the deadline or record a grant.

The same queue fixture increases its window and independently varies the client and server payload limits. A smaller server request limit, a smaller server reply limit, and a smaller client reply limit all refuse the oversized generation without a grant. With a 400,000-byte window and payload limits at both endpoints, the generation obtains its exact original grant.

The {bpref "bounded-registration-pages"}[registration paging] fixture reopens the scheduler in independent processes. It demonstrates rotation through two evaluation scopes and the realization registry, recovery of a pending proposal outside the current page, and observation of later registrations. The fixture's SQLite wrapper rejects the old unbounded read. Under continuous appends, the scheduler previously granted a newer operation after capacity returned.

With an upper bound fixed per pass, it revisits the older deferred operation. This requires append-only histories, successful cursor advances and writers that preserve the bound. The remote case uses a byte budget that can fit only one of two registered offers. It verifies that the numeric prefix is considered first and that a later process resumes at the unsent offer.

A separate instrumented SQLite probe changed the registration file timestamp during an empty scan. The optional {bpref "registration-wake"}[change hint] skipped one delay. With no hint the timed scan still found the work. An unrelated change authorized no grant. The probe controlled the modification time and stopped after three passes.

### Upload and validate a placement snapshot

`PlacementBoundary.lean` imports the placement authority model and the generic request and reply session. The concrete scheduler’s snapshot, plan, validator and placement caller must remain unavailable under those imports. A string-length example accepts the requested string paired with its length and rules out a different string of the same length or an incorrect reply.

In `PlacementUpload.lean` both the {bpref "native-placement-upload"}[uploaded snapshot] and the result exceed the default message size. Over loopback gRPC the driver checks the exact snapshot and complete returned plan, the session limit, a two-message unary request and release. Gaps, changed page replays and a premature or incorrect close must never invoke the planner. Repeating the correct close must recover the result without another planner call.

The fixture also models a lost `Finish` reply using the handler's transitions and explicit times. Receiving and completed sessions expire at the idle limit. A running solve survives that limit, refuses release and returns `UNAVAILABLE` on a repeated `Finish`. Completion starts a new interval. Replaying the retained solver failure refreshes it and a second completion must fail. This check simulates reply loss without disconnecting a client.

Separate checks feed decoded pages to the {bpref "placement-upload-reader"}[result reader]. It must preserve the returned order even when that reverses the reference plan. It must reject changed identifiers, incorrect or noncanonical positions and totals, empty or overflowing pages, a prefix shorter than the declared count, repeated requests and two individually feasible choices that together exceed capacity.

A peer can still declare zero selections when the reference planner chose two. The empty plan validates against the same snapshot. Feasibility alone cannot confirm that the peer returned the planner's complete result. The {bpref "placement-upload-finish"}[Finish check] relates the count to the retained result given delivery of the matching response and faithful decoding. A Release acknowledgement can also encode zero.

To check {bpref "snapshot-validation-equivalence"}[validation] independently of planning, the fixture supplies 2,048 selections in reverse request order. The validator must accept them, then reject an extra held unit, a repeated request under a different offer and changes to the selected kind, machine or charge.

A second loopback server takes 2,048 alternating evaluation and realization requests and one final request with zero charges. Given the held load, {bpref "snapshot-planner-equivalence"}[first fit] must choose the first offer 2,046 times, take one fallback, skip the next request and include the last. A duplicate identifier must produce the same error locally and at the upload client without another planner call.

An independent client generated from the protobuf schema exercised the opt-in scheduler CLI with a 4,722,955-byte logical snapshot. Each message used the default 256 KiB envelope. The service returned 96 exact placements across bounded result pages.

### Admit a proposal against current capacity

A composition scenario obtains two valid proposals over independent native gRPC channels against the same last slot. It durably prepares both, then submits them concurrently to one SQLite reservation authority. One caller reads the exact winning receipt from its settled local journal. The capacity refusal leaves the other call pending with its original arguments, and a lookup at the authority finds no receipt for that call.

The `lean-denotation` fixture also runs a scoped admission loop against SQLite. It seeds an authoritative commit while the caller journal remains pending, then recovers the receipt from a reopened journal. A failed pending inventory read blocks new submissions. After a wake releases capacity, the loop retries the original proposal and preserves its identity and arguments. It also checks that a policy-deferred pending proposal retains its exact arguments and reaches no grant.

The {bpref "durable-queue-admission"}[headless queue] fixture aborts a proposal preparation and then aborts receipt retention both after granting and on recovery. A single pass reports each unavailable observation and exits unsuccessfully. A known committed grant remains visible in the ledger and in the pass output even when receipt retention fails. The next successful pass recovers the original dispatch.

The {bpref "headless-named-capacity-admission"}[named capacity] case runs separate queue processes with different worker placements and one shared I/O limit. Both remote planners observe free capacity before replying. The ledger records one grant and holds its charges while a settlement failure is repaired on restart. The losing process retains the original proposal and can acquire capacity after exact release. The storage fixture also exercises takeover with outstanding predecessor charges and the maximum signed integer quantity.

The {bpref "scheduler-admission-reporting"}[structured report] fixture checks decimal strings for unsigned identities above the signed range. It aborts receipt retention after a grant and verifies that recovery from another scheduler session preserves the exact operation and assignment. An empty proposal is valid. A first plan that reaches local validation and fails gives `invalidPlan`.

A planner that returns an error gives `plannerError`, while an exception from the call gives `plannerUnavailable`. A remote adapter can reject malformed input before it returns a plan. The fixture checks that reports omit protected input and raw failure text. The observer returns after a simulated diagnostic output failure.

### Compare planned costs with live measurements
%%%
tag := "check-measurement"
%%%

Use {ref "check-placement-commands"}[the measurement command] for the guest runs and the saved decision records.

The `PhaseAdvice.lean` cases distinguish four {bpref "phase-advice-effect"}[comparison outcomes] for a batch. If no usable comparison plan reaches the checker, the effect is `unavailable`. A reply that drops or reorders selected work is `declined` even when it passes validation against the forecast.

Restoring the original hard charges can yield the same plan (`preserved`) or a different plan (`changed`). One check changes only the alternative on the same machine with an all-zero forecast. A change alone cannot show why the planner chose a different offer, whether it received a grant or how it performed.

The inline and loopback queue tests check the optional `phaseAdvice` field on the `planning` event against the final selection and the original hard charges. Inline runs with and without reporting must agree on the grant and assignment.

Proposals with comparison disabled, empty proposals, failed planning events and admission events must omit the field. In one remote case the proposal changes but a rival wins the slot. In another, policy blocks the changed proposal before preparation. The next batch in the same sweep must report `plannerError` without inheriting the earlier effect.

The opt-in `scheduler-measurement` VM runs first without and then with a forecast, then repeats the pair in reverse order. The reference gRPC planner must select A without a forecast and B with synthetic advice, reporting `changed` in the latter case. Both evaluators run on one guest. Each trial uses fresh processes and SQLite state.

The driver checks one grant, one Iets launch with `--no-instantiate`, the selected journal's exact binding and a successful settlement that survives replay. The other journal must stay empty. With `trustDirectSuccess` enabled, settlement relies on the successful direct reply covering this entire evaluation-only workload. There is no independent cgroup join. All four reports must agree on the hash-derived name, system, attribute, derivation and outputs.

Planning time includes validation, reconciliation includes CLI startup and the interval from observing the grant to observing the seal includes dispatch and polling. The wrapper measures Iets wall time and reports child CPU time and Linux maximum RSS including waited descendants. Maximum RSS does not sum concurrent memory use. The trials share operating system caches and measure no contention. The worker changes with the advice, so the timings cannot isolate comparison overhead or establish a speedup.

Three further `MeasuredQueue.lean` trials use live CPU readings on the same guest. Each worker's background load comes from one systemd service that spins or sleeps. The fixture pins the boot, unit, invocation and cgroup. It measures average usage over a monotonic interval for each service before requesting advice.

The readings cover only those services. Both evaluation offers use a synthetic history of 1900 milliCPU against a budget of 2000. With stable invocations, one of up to five samples must show the busy service above 100 and at most 2000 milliCPU and the idle service at or below 100.

With A busy the evaluation must move to B. With B busy the planner must keep A. Restarting A during observation must invalidate its reading, leaving the original A placement with `unavailable` advice. Each trial checks the exact evaluation grant, the worker and shared slot charges and the initial absence of a build grant.

A and B are logical destinations on one guest. Starting with the other authority name must fail. The selected endpoint runs Iets with `--no-instantiate` and records one successful report. A queue pass after the seal must leave the independent build waiting. The fixture accepts completion of this local capture as join evidence after matching the call, descriptor, assignment and terminal result.

Once evaluation releases the slot, first fit without further CPU advice must grant the waiting build to A. The managed worker runs Nix in a private store and must retain the charge until the fixture reveals the join receipt. The driver checks the exact `realized` bytes and zero final charges. Both actions run outside the metered services. These checks assume the local Nix client waits for the fixed builder and do not establish general descendant quiescence or a speedup.

`SQLiteProposalRetirement.lean` exercises the {bpref "reserved-grant-runtime-trace"}[grant retry]. It drops a reply after commit and checks that the hold exists. The retry must send the identical proposal to the same store and recover assignment zero. The confirmed result must offer no further retry.

The executable admission fixture starts with a prepared proposal, omits its scope temporarily, and admits an independent ready request. An explicit matching fresh withdrawal prevents preparation, and a mismatched retained payload leaves the pending call live. The exact withdrawal fences the original operation and allows a distinct alternative alongside the competing hold. Restart with an empty policy recovers the same fence and dispatch. Malformed policy and omission of the initialized mode both cause the scheduler to refuse startup.

The `lean-laws` {bpref "sqlite-reserved-evidence"}[joint authority] fixture reopens one SQLite ledger in three processes. A committed success retains its exact reference when its reply is lost, a stale assignment cannot replace it, and completion leaves the physical hold charged. The test separately releases a superseded assignment and races contenders for the last slot.

Status-only, scoped evaluation, and unreserved evidence remain separate authorities. A private Nix store supplies a verified closure to the {bpref "shared-evidenced-realization-lease"}[evidenced shared lease]. After commit and before release, reopening recovers the same prepared reference and settles the hold without a new launch permission.

## Comparing worker stores
%%%
tag := "worker-locality-checks"
%%%

Run `nix build -L --no-link .#checks.x86_64-linux.lean-laws` for the {ref "worker-locality-deployment"}[worker locality] checks. `WorkerFootprint.lean` must reject both an omitted byte count and a valid zero replayed for another invocation of the same proposal. To regenerate the protobuf bindings with the pinned `protoc` and a built `protocGenLean4Grpc` plugin, run `bash lean/Hydra/Agent/Grpc/Footprint/regenerate.sh`.

`PhaseAdvice.lean` gives two requests the same four synthetic scores under two different patterns of input sharing. In both cases require the {bpref "placement-transfer-estimate"}[comparison] to move only the second request from A to B. Count each missing path once per destination. The distinct byte total must rise by 896 for a shared input and fall by 128 for separate inputs. This check uses neither Nix nor HTTP.

`WorkerFootprint.lean` runs the worker’s unary handler with its provisioned observer and `WorkerFootprintNix.py` as a scripted `path-info` client. For both a direct daemon and a managed local target, two cache queries discover a derivation and its input before one destination query. Complete destination replies give 128 missing bytes for an empty store, 37 when only the derivation is missing and zero for both registrations.

A missing source input, an omitted target row, a registered derivation without its reference or a size disagreement must give no estimate. Changing only the origin or target in the descriptor must cause no query. The script checks the exact commands. This tests the metadata path without making a claim about live store contents or traffic.

The {bpref "worker-footprint-group"}[group check] gives two derivations of 37 and 41 bytes one shared 91-byte input. Expect 169 bytes when all are absent, 78 when only the derivations are missing and zero with all three registered. Two proposals for the first derivation alone give 128 on an empty target. Mixed profiles must fail before any metadata query. Dispatch must reject a second message or a duplicate key before calling the observer. Reversing the order must invalidate the original reply.

On Linux `WorkerStartup.py` checks footprint configuration before the listener opens. A single daemon destination requires a direct cache on every dynamic scope. Mixed stores, missing claimant, invalid identity and daemon routes under managed execution must fail.

### Test a cold store and shared prerequisites

`WorkerLocality.py` starts from a registered realization intent. It uses two direct named workers with `trustDirectSuccess` on loopback, a signed origin and separate private stores. Both workers lack the derivation. The first also lacks a static builder and the second a small data file. The path counts tie. The live comparison must move the inline planner’s choice to the second worker. Reverse the cached inputs and the first worker must win. With mismatched store identity the comparison must report `unavailable` and retain the first placement.

Before submitting the intent, the inline test probes the first worker with two derivations sharing the missing builder. The two individual estimates must each include the builder. The group must count it once, reject a different store scope and leave the receiving inventory unchanged. The queue decision in this trial concerns one job.

The fixture checks the planning event against the exact grant and resource charge. Restart the scheduler without advice and require the same grant. Both target inventories must match their initial registrations immediately after planning. Verify settlement, output bytes and received paths at the winning worker and check that the other store stays unchanged. The test counts uncompressed NAR bytes of newly registered inputs, excluding the build output. It bypasses browser submission and evaluation.

In the two-job trials the private stores A and B lack either one common input or separate inputs of equal size. Compute missing paths from the origin closures and initial registrations. Require identical per-offer scores across cases. In one run those scores were 2000 and 4160 bytes for job one on A and B, and 2120 and 2000 for job two.

The additive comparison moves job two to B in both cases. The split costs 4000 bytes. Keeping both on A costs 2984 with the shared input missing and 4120 with separate inputs. The test checks the inequalities because path sizes can vary.

With {bpref "worker-locality-accounting"}[`perStore`], require both jobs on A in the shared case and the split in the other. Check four single-root reads and one joint read for the original pair on A. Failing that joint read alone must keep both grants on A even in the separate-input case. A valid veto and a failed observation both give `unavailable`. Check selected operations, descriptors, charges and unchanged target inventories. These trials stop before launch.

### Interpret source and destination verification

In a separate metadata probe with Nix 2.35.6, a two-path closure gave 262736, 480 and 0 missing NAR bytes on empty, partially populated and warm stores. A file in place of the store directory gave no estimate. The HTTP server recorded one cache information request and two path metadata requests. It hosted no archives. These observations concern the probe alone. Measuring network savings requires following the actual imports and verification through dispatch.

A second Nix 2.35.6 probe used a file cache containing only metadata for a 472-byte derivation and a 120-byte input. An empty private store scored 592 even after copying in the input without registering it. A warm store scored zero. A copy with the input file removed but its registration intact still scored zero. Omitting the input metadata at the source gave no estimate.

## Worker admission after controller replacement
%%%
tag := "check-worker-recovery"
%%%

The `lean-laws` fixture `WorkerImports.lean` checks the combined import closure of the worker session, cache, observation and completion proofs, supervised execution, named consumer and generic observation projection. It rejects dependencies on selected Nix, Iets, database, gRPC and protobuf adapters, including private imports. This guard cannot establish physical quiescence. Code that opens SQLite histories imports `Hydra.Agent.Recovery` or `Hydra.Agent.ReservationScope` explicitly.

The `worker-admission` fixture uses a native Lean gRPC worker and SQLite holds. After the first controller dies before receiving its admission reply, a fresh controller uses the same grant and recovers the exact handle. A second fault blocks the start reply after an external child acknowledges launch and writes its PID.

The replacement controller replays the start, and the launch log records one child. While the child waits at its exit gate after stop, join and retirement report busy and a competing allocation is refused. The hold remains after the worker joins the exited child. Retirement releases it.

A separate permission is retired before it starts. Two controllers submit start requests for the same successor in the reused slot and observe one new start and one already-started reply. The fixture checks one successor PID and rejects the old delayed start while the successor is alive. All three scenarios passed in the targeted three-guest run. Admission and retirement records live in one worker process throughout. Worker restart and accounting for builds that outlive a client of an external build service require additional correspondence.

The `worker-recovery` fixture kills a worker supervisor while the original Nix daemon build remains live. A new native gRPC worker on the same SQLite pool refuses binding or starting the consumed permit, and its slot remains charged. It recovers and releases a separate durably retired unused permission. The original output becomes available after the gate opens. Its hold stays charged pending quiescence evidence. A run with the previous worker reproduced premature settlement while the original build still lived.

### Recover a launch or retirement after restart

The `lean-laws` check uses four Lean processes to test {bpref "managed-worker-recovery"}[managed worker recovery] through SQLite. It consumes a permit in one process, requires exact boundary evidence after reopening, and replays the retained confirmation and release. A conflicting identity cannot consume a second grant, evidence for another occurrence cannot release the original hold, and recovering a superseded assignment preserves the replacement's hold.

Three fresh processes exercise the {bpref "scoped-worker-recovery-sweep"}[recovery sweep] without retained handles. The recovery process finds retired and resolved work in its own scope, leaves a current unretired claim untouched, and continues when observing a superseded execution fails. The next process settles that exact execution and does not rediscover released claims. Ordinary, unused, and out-of-scope claims remain outside the managed inventory.

The bounded SQLite fixture advances past a failed boundary observation, settles later entries, then wraps and retries the original entry. Two workers race that retry. Exactly one releases the original hold, and the unretired current grant stays charged.

The launch-journal fixture also gives the status-only pool and the evidence-retaining pool identical grant records in one SQLite file. Activation, consumption, resolution, and release in one pool leave the other pool's authority and hold intact.

### Match worker scope and reject stale replies

`WorkerStartup.py` runs the worker executable with two SQLite ledgers, only one of which has durable launch tracking enabled. A wrapper redirects just one startup operation to the other file. The cases cover scope setup, activation, discovery of the launch authority and reading its enabled flag.

Each mismatch must stop the worker before it serves requests and leave both database dumps unchanged. The test then starts both workers with their own settings. This checks startup against independently initialized histories. It does not establish safe activation alongside untracked launchers or distinguish writable copies of one database.

`NamedRealizationScope.lean` supplies two identical dispatches in different histories and resolves one of them. Pairing a store with the other launch journal, changing the assignment or switching the ledger path immediately after reading the scope must prevent dispatch. The matching control records the same scope on Bind and Observe. Changing it after Bind must block Observe and local retirement. With the original binding, the controller can retire the unused permission in the terminal history alone. This fixture supplies a controlled transport.

The {bpref "controller-worker-dispatch"}[native controller fixture] uses distinct loopback gRPC channels and reopens a SQLite grant ledger and caller journal. It discards validated replies after start, logical completion, and settlement. Reopening recovers the original grant and replays completion and settlement while the worker launches once. A completed local report with no quiescence evidence produces no settlement command and leaves the hold charged. The fixture supplies a controlled local result and a separate trusted quiescence observation.

A second `WorkerDispatch.lean` case revokes an unused permission in one ledger while an identical dispatch runs in another. It swaps the database path during release. The worker must refuse commands under both scopes and withhold its cached observation. Restoring the original ledger must allow exactly one release. The second dispatch must remain active and charged.

The overlap cases use three local workers with separate caches but the same SQLite ledger, scope and launch journal. The controller reaches A and B over loopback gRPC. B and C bind the grant before A starts. After the controller discards A’s successful Start reply, it recovers the exact grant and retries through B. B reports pending and refuses to start the consumed grant.

A commits success through the {bpref "worker-guarded-completion"}[completion authority] and the ledger confirms it. B’s {bpref "worker-cache-observation"}[Observe] still returns pending. The fixture checks one execution and a consumed permission. B's retirement attempt leaves release unconfirmed. A direct settlement attempt returns busy and the charge stays held. Sharing the launch journal prevents a duplicate start in these cases. It does not keep the workers’ cached phases in sync.

In the {bpref "worker-pending-retirement"}[managed case] B still reports pending after revocation even though the launch journal records `retiredClaimed`. The fixture supplies a join observation for the exact occurrence. B must record that evidence without dropping the charge, then release the hold on settlement.

C still sees pending but cannot start the retired work. With the callback now returning no evidence, C must recover the retained evidence and settle without a second release. The check uses a synthetic action and join observation. It does not measure operating-system quiescence.

`WorkerCompletionEcho.lean` injects protobuf replies for each completion status, with and without a reservation scope. The client must require the exact submitted derivation, output name and path in the reply. Changing the claimant or scope, omitting the evidence or overflowing the status encoding must leave the result unconfirmed.

A 32768-byte request must fit and one extra byte must fail. This checks the client codec. A worker and controller that disagree about the evidence echo can lose confirmation even after a decision commits. Deploy matching versions and reconcile the original command.

### Observe a worker through the web gateway

The {bpref "web-native-worker-realization"}[native web dispatch fixture] submits an HTTP trigger, journals a fixed evaluator report, and holds the native worker handshake open without replying. The gateway keeps one reservation charged with no launch claim and rejects a direct-mode replica on the same registry. A worker with the same profile alias and a different prepared derivation refuses the exact descriptor before claiming or building it.

The fixture then exercises the {bpref "movable-native-worker-endpoint"}[address-independent route]. The address-bound registry refuses a port change on its own. A migration with a changed worker name keeps the old policy. A migration against an empty registry creates no scope, and explicit fresh startup can initialize that same empty registry. An exact migration activates the same original grant. A separately initialized ledger with identical grant fields and a distinct scope refuses the gateway's Bind and makes no launch claim.

Replaying the migration preserves both the scope and grant. A proxy discards the Start reply, and a fresh gateway at the worker's actual address recovers the original attempt. The fixture observes one Nix build invocation, the selected bytes, and the historical result on a later gateway. The worker supplies no positive whole-attempt evidence in this scenario, so the slot stays charged. The fixture passed with pinned Lean, SQLite, and Nix.

The {bpref "web-dynamic-worker-realization"}[dynamic native worker fixture] submits successive unrelated derivations through one configured worker scope. Both reports leave the selected output path unknown. It uses actual HTTP, native gRPC, SQLite, and a private Nix store. A proxy cuts the completion response after the guarded result is durable.

The fixture kills the gateway, stops the worker, and deletes the first output. A fresh gateway still reports the exact historical path. The next generation builds different work under the same scope, and the fixture checks the two original grants, learned paths, NAR hashes, and sizes. The worker starts exactly one Nix build per grant.

The {bpref "native-web-retirement-authority"}[native retirement fixture] replaces an assignment in SQLite as the worker transport delivers the original successful output. The earlier gateway submitted that stale proposal. The new gateway rechecks the exact grant and sends only retirement commands when reopening the superseded hold. The injected worker confirms quiescence separately. Settlement then releases the old slot while its successor remains pending and charged. A terminal decision by the successor supplies no original output path.

### Wait for a managed build to settle
%%%
tag := "check-managed-settlement"
%%%

The Linux execution-boundary fixture kills a controller after an independent executor starts a gated action and a second delegated process. Through the {bpref "supervised-executor-settlement"}[executor adapter], the replacement keeps the hold while its manager reply is unavailable and after only the primary action has joined.

It refuses a foreign fence, a join for different work under the same occurrence name, and a join citing another fence. After both processes join, the replacement recovers the checked result, commits logical completion, and separately confirms quiescence before settling the exact hold. The fixture's executor owns both processes directly.

Copying a terminal record with or without a result to a different admitted occurrence yields neither result nor quiescence. A new admission requires a record bound to its exact grant and boundary. The fixture also reopens exact admissions from the earlier record format and recovers their original evidence. A failed executor supplies no evidence to confirm quiescence.

Two `ExecutionBoundary.lean` cases test {bpref "managed-nix-retirement"}[managed retirement] with two pending worker caches and one SQLite journal. One launch claim succeeds. The second worker records prevention and both confirm quiescence while the hold remains. The driver then resumes a callback at the original boundary as if delayed after its permission check.

With two names for one directory, prevention blocks the callback. With separate copies of `boundary.json` and `ledger.json`, the callback enters and joins in the original directory while the journal still reports prevention. The action sets a flag. These cases require neither Nix nor systemd.

The `managed-nix-worker` fixture exercises {bpref "managed-local-nix-execution"}[managed local realization] with a sandboxed build on one Linux guest. It gates the builder through a FIFO in its sandbox, records retirement, and kills the supervisor after the detached executor starts the build service. The replacement refuses a duplicate start and keeps the hold while the builder lives. An independent descendant closes the inherited service pipes and remains in the cgroup after Nix exits with the output available.

The fixture gates the inventory client through the final descendant's exit. The hold stays charged while those reads fail. Restoring the route lets the same worker record the exact quiescence evidence and release capacity without a controller settlement call. The logical request remains pending and an exact settlement retry is inert. This case passed with a warm native worker built using pinned Lean. A daemon-selected profile is refused.

A second case in that guest drives the packaged web gateway and an evaluator serving one fixture report. The gateway acquires the only slot in a fresh pool and dispatches the exact prepared output to the managed worker over native gRPC. The slot stays charged after the output exists while the descendant remains in the build cgroup. Once the descendant joins, the fixture verifies whole-attempt evidence and capacity release in the exact ledger row and reads the successful output through HTTP.

For the two-worker case with separate stores and Service routing, see the {ref "kubernetes-failure-checks"}[Kubernetes checks].

In `managed-nix-evidence` the worker sees the output before the build cgroup closes. The test checks that completion waits for the descendant and that the exact evidenced decision survives loss of the committing supervisor.

A separate {bpref "managed-nix-result-recovery"}[cold result recovery] case kills the worker supervisor before the gateway observes a result. The detached execution retains its original cgroup and runs the builder once. The exact reservation remains charged after the artifact becomes readable.

After the final descendant exits, a replacement worker recovers the checked result, and the gateway records the corresponding success and recovers the released slot. With the earlier worker, the physical join was recorded but no result could be recovered for guarded completion.

The {bpref "managed-nix-joined-failure"}[joined failure] case runs a sandboxed builder that exits with an error. The remaining cgroup descendant keeps the exact slot charged after the Nix command returns and through worker replacement. Once the descendant joins, the worker retires the original grant and releases its capacity. The original generation stays pending, its launch replay is refused, and another request can acquire the slot. An injected manager launch error supplies no terminal evidence and keeps its hold through replacement.

### Pause and resume competing builds
%%%
tag := "check-cpu-arbitration"
%%%

The {ref "cpu-arbitration-deployment"}[CPU arbitration package] runs Tribuchet’s policy traces. `packaging/lean-cpu-policy-tests.rs` uses synthetic thread and cgroup files. The younger build should first qualify at five seconds despite reversed identifier order. A drop in leader demand or host memory must clear the hold recommendation. A gap, changed invocation, moved thread, pre-existing freeze or missing frozen-time counter must discard the comparison.

`packaging/lean-cpu-arbitration-test.py` uses ordinary files, pipes and a simulated service manager. It tests deadline expiry, lost acknowledgements and ambiguous writes. Replacing the path after the freeze must leave its replacement untouched while the original file receives the thaw. A stale sample, missing owner lock or pre-existing freeze must permit no write. A proposal already 500 ms old before the first manager query or reaching that age at the second query must leave the registration unspent.

The mock delays readiness by four ticks. Earlier decisions get discarded, a clear tick sends nothing, and only the subsequent fresh choice reaches the ready helper. A changed or missing pair, an expired sample, malformed frames and a closed control pipe cannot authorize a new hold. These checks leave timely activation under host contention open.

Run `nix build -L --no-link .#hydraJobs.nixosTests.managed-nix-cpu.x86_64-linux` for the isolated two-CPU guest. Three local managed builds share numeric request and assignment identifiers but have distinct execution scopes and SQLite ledgers. Only two opt in.

Load from the ordinary build and the older participant must leave the idle younger build alone. After sustained demand from both participants, the test requires a pause of the younger one. Its memory and slot must remain charged. Over at least 50 ms its CPU counter must stay flat while both peers advance.

After observing a pause, the guest kills the arbiter through a pinned process descriptor. Within five seconds of that cut the driver must observe thaw. It checks renewed CPU use, unchanged invocations, original holds and no premature join. All three builds must then return the expected bytes and settle their original grants. The watchdog remains independent. The observation cannot distinguish release on pipe closure from timer expiry. The five-second test deadline applies only to this guest. General kernel and scheduling bounds remain open.

The second scenario repeats the workload with three fresh execution boundaries and outputs. It stalls only the decision process, leaving its pipe open and the independent watchdog running. Require the younger unit to be frozen after the stall, then observe thaw and increasing CPU time while the decision process remains stopped. For the two-second lease the test accepts at least 1.5 and less than 5 seconds of cumulative frozen time. It requires exactly one requested pause for the invocation with `reason=deadline` and `release=cleared`.

Resume the same decision process. In each of two four-second windows, require CPU progress on all three builds and no further frozen time. More controller writes show activity but can include empty samples. Keep the younger registration spent and all slots charged until releasing the builders. Verify the three outputs and final settlements. In the guest log, `HYDRA_CPU_PAUSE` identifies the loss case and `HYDRA_CPU_EXPIRY` the stall case. The latter’s `proposalAgeMs` measures sample age on entry to the hold, independently of suspension time.

An earlier run of the loss case with two virtual CPUs recorded 61,994 microseconds of suspension. During the check the older build and the unrestricted control used 44,030 and 45,958 microseconds of CPU respectively. The paused build used zero. The guest observed thaw about 9 milliseconds after interrupting the decision service and verified all three outputs. Two earlier samples failed the combined identity and freshness check. These observations give no upper bound on physical response time.

### Reconnect through PostgreSQL after a route change

The `postgres-native-worker-gateway` fixture uses two native gateways, one Iets evaluator, one managed Nix worker, and a fixed PostgreSQL writer. It interrupts the original gateway after the client sends a trigger without reading its reply and PostgreSQL commits the registration. While a real sandboxed build waits at a FIFO, the peer and reopened gateway recover the same receipt.

The fixture requires both gateways to report the same terminal result, one evaluator launch, one Nix build invocation, one grant and launch claim, and release after whole-attempt evidence. The single-guest VM passed with native binaries built incrementally using the pinned Lean toolchain.

The `postgres-routed-worker-gateway` fixture places the primary, its direct standby, and the Hydra processes on three guests. It starts the same native worker action, withholds the route while the standby has received the protected WAL but has yet to apply it, and requires rejection of stale admission on the former writer. After replay and promotion, both gateways recover the original trigger receipt, and the worker completes the original builder with its retained local execution state.

The successor records the terminal result and releases capacity while the former writer still holds its original claim. The fixture also rejects mixed routing configurations and refuses to reopen the routed launch pool through a fixed connection. Both writer scenarios passed with native binaries built incrementally using the pinned Lean toolchain. See {ref "routed-realization-deployment"}[routed gateway and worker configuration].

The routed gateway scenario also ran with a {bpref "postgres-gateway-evaluation"}[shared evaluator quota]. It observed one settled evaluation grant before promotion, recovered that exact grant on the successor, and refused a gateway configured without the bound quota. Both gateways returned the original trigger receipt. The producer log contained one Iets launch.

The `postgres-routed-worker-first-read` VM exercises {bpref "routed-worker-pre-entry-retry"}[recovery before local admission] with binaries built incrementally using the pinned Lean toolchain. The fixture releases the executor while promotion withholds the route and keeps the route pending through its one-minute observation budget.

Systemd restarts the same unit with a new main PID and no second unit submission. While the route is pending, the exact claim stays held and there is no local admission. After publication, the restarted executor reads the original claim and enters a single sandboxed build. The successor settles that occurrence after whole-attempt evidence.

### Check eligibility before submission

In `lean-laws`, `LaunchScope.lean` checks preflight against a private Nix store. Input-addressed work stays in standard mode even if its expected path is missing. A {bpref "managed-nix-floating-selection"}[floating declaration] selects floating mode and preserves `^dev` without inventing a path. An undeclared output fails preflight.

The fixture also offers a derivation to two workers with different system lists. With {bpref "named-realization-eligibility"}[system checks], the compatible second worker gets the exact grant. Losing the metadata observation between planning and submission leaves no fresh proposal or charge. A pending preparation stays pending under incompatible policy. After the authority commits the original grant, recovery retains that charge without asking the resolver again.

In `lean-laws`, `lean-tests/EligibilityReads.py` exercises {bpref "batch-derivation-reads"}[metadata reuse] with sixteen SQLite registrations, two eligible placements each and one free slot. A scripted Nix executable counts one derivation read for the batch and one fresh read for the sole submitted grant. Controls vary the metadata source, store directory, derivation, selected output, declared path and required system. Missing or malformed replies are retried.

A system change before submission defers the first proposal and grants the other worker after replanning. Losing the observation at that boundary leaves no proposal journal entry or grant. A later sweep in the same scheduler observes a changed system. These counts measure calls with small scripted documents. They establish no speedup or worker execution.

### Recover a floating result and its retention root

`ManagedNixResult.lean` replays synthetic terminal records without launching a builder. A floating selection recovers only the realized `dev` path. The result interpreter accepts a matching prior path and rejects a contradictory one or an evaluator report that omits `dev`.

Replay rejects a backfilled expected path, a changed selection, a missing declaration, a sibling alone, a null result path or an invented output. Protected replay requires `protectedOutput` set to true. Legacy replay requires the field to be absent. An explicit false value satisfies neither mode and leaves quiescence observable.

`ManagedNixHandover.lean` runs the build helper against a private Nix store. A test launcher replaces the guest's store and isolation options while preserving the link arguments. Collection removes the unprotected floating `dev` result. Rebuilding with a provisional root must preserve it through collection before the first root check.

A different execution boundary, output name or target cannot substitute for the original. After installing a registry root and retiring the provisional link twice, collection must leave the same two-path closure. Releasing the registry root makes the result collectible again.

A local comparison held the `38786519` executor fixed and alternated the full worker and the companion helper under a scripted manager with a substitute Nix command. After two warmup pairs, the companion reached the command marker sooner in 34 of 40 pairs. The median paired difference was about 38 ms. The interval includes executor startup. It cannot explain the earlier guest dispatch delay or predict real build times. In a separate failure control, a missing helper produced no join evidence and retry could not launch again.

The `lean-laws` replay case checks the production adapter against a retained terminal record. A changed origin store, a report for another derivation or output, and a malformed result each block logical success while preserving the exact whole-action observation. A result mixing success and failure fields supplies neither classification. A malformed terminal record or a record copied from another authority supplies neither the result nor the whole-action observation.

### Start a remote worker with a fresh permission

The two-guest `realization-worker-grpc` fixture runs the packaged worker and a separate Nix gRPC origin. The caller drives native worker control against a held SQLite dispatch. The worker downloads the signed derivation closure, builds the named output through its local daemon, and checks the artifact and dependency bytes.

A replay returns the recorded decision. The fixture checks that the output stays absent at the origin and that the slot remains charged without a whole-attempt quiescence observation. Generated output lookup and recovery of an already-launched build after worker restart require separate checks.

The standalone dynamic-worker fixture grants two fresh derivations through one provisioned scope using native gRPC, a pinned private Nix store, and durable SQLite claims. The second derivation is instantiated after the first build and the worker configuration is unchanged. Its grant carries no expected path, and the fixture reads the exact path and bytes returned by realization. An ineligible system leaves its launch permission unused. A replacement that commits during preflight also prevents the older dispatch from consuming its permit.

# Completion over native gRPC

One `lean-denotation` scenario runs a native Lean server and an independent protobuf client on separate guests. The server uses the {bpref "worker-completion-session"}[local session type] for issued assignments and accepted reports. The client reconnects to the same running server and checks that an identical retry returns its recorded result and that a conflicting retry leaves that decision intact. This variant stores its history in memory.

The durable scenario uses the {bpref "postgres-recoverable-grants"}[PostgreSQL grant adapter] on a third guest. The test kills the server after a grant commits and before the client receives its reply. A replacement process on the same port recovers the dispatch descriptor from the same writer. An exact retry retrieves the original receipt. Changes to the supplied arguments or asserted claimant are rejected.

The test also checks replacement, replay of a historical receipt or refusal, rejection of a superseded report, and replay of the winning terminal decision after reconnect. The fixture supplies trusted claimant identities. Authentication, eventual dispatch, and the {bpref "completion-session-refinement"}[general asynchronous correspondence] remain open.

# Local checks with injected dependencies
%%%
tag := "local-injected-checks"
%%%

Use {ref "check-registry-fork"}[interrupted page delivery] to test what survives a retry and {ref "check-notification-inbox"}[the inbox tests] to trace an acknowledgement. Check the setup for each case. Some substitute one dependency while running real stores, servers or guests.

A focused Lean run of the {bpref "controller-with-evaluator"}[backend-driven controller] uses an alternate typed evaluator. It starts work from an accepted report before allowing the invocation to finish. The run checks suppression of duplicate dispatch, retention of diagnostics and accepted reports across late failure, and separate evaluation and work outcomes.

`lean-tests/DurableEvaluator.lean` registers a trigger in SQLite and attaches a typed provider through the {bpref "durable-jobset-evaluator-adapter"}[ordinary jobset evaluator session]. The fixture withholds its seal until a realization has been registered.

It checks that equal logical reports and unselected reports add no registrations, and that the evaluation's late failure leaves the first request visible. A reopened trigger registry and session recover the exact key without restarting the producer. A journal with a different source binding cannot supply the run's status.

A focused Lean run of the {bpref "recoverable-generation-runner"}[recoverable runner] uses an in-memory instance of the grant model, including a structured work descriptor. It exercises missing or rejected evidence, worker and checker errors, replacement during execution, and a lost reply after a simulated commit. This checks the control path with the supplied evidence policy. The SQL scenarios above exercise persistence directly through the store interface.

## Replay a missing answer against competing registry histories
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

## Recover evidence and publication across processes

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

## Change retention authorities and routes

The {bpref "sqlite-retention-authority"}[managed retention] fixture tries to retire work before and after grant replacement, races hold admission against retirement, and reopens a durable hold. It checks that a delayed completion, confirmation, or hold cannot cross its fence.

The {bpref "managed-nix-publication"}[private Nix store scenario] loses a staging reply before any root is installed, then replays the same preparation. Collection respects the active hold and a separate root. The fixture recovers a lost release reply, releases the separate root, and observes collection. Historical success still cites the original reference.

The same route fixture runs against the {bpref "sqlite-promotion-route"}[SQLite] and {bpref "postgres-route-authority"}[PostgreSQL] authorities. It compares every reply and a separate reader's snapshot with the Lean ledger through 18 generated histories of 20 commands each. It varies epoch size, watermark size, and reuse of the writer address across epochs.

It checks long scope and operation identities and a receipt whose transaction exceeds the command argument limit. It also restarts Lean processes with a pending and a published operation, races competing reservations, and races two installations of the same request with different valid evidence. The general refinements remain open. See the {bpref "sqlite-promotion-route-refinement"}[SQLite] and {bpref "postgres-route-provider-refinement"}[PostgreSQL] obligations.

### Recover a route after writer loss

The independent route composition fixture starts three private PostgreSQL processes. It provisions through the promotion CLI and configures the same external provider used by gateway and worker code. It rejects a route service aliased to the data cluster, wrong cluster or database identity, conflicting provider options, and a launch pool opened under another authority. After fencing the old writer a fresh client still observes the pending route while the old endpoint is down.

A coordinator publishes from the candidate's applied cutoff while the fixture drops the reply. Fresh CLI invocations recover the first receipt and release the staged writer. A separate process decodes the prepared executor descriptor and recovers its exact consumed launch on the successor. Restarting the old data writer exposes its stale snapshot to the test's independent SQL query while the epoch gate refuses that observation through the adapter. The focused run covers process and endpoint loss.

The four-guest `postgres-external-route-gateway` case passed with application binaries built by pinned Lake and installed in a Nix wrapper. The route authority ran on a separate guest from both data writers. The two gateways and managed worker shared the fourth guest. The test crashed the old data guest after the exact close and cutoff had applied.

The gateways recovered the original trigger, and the managed worker finished the original build while that guest stayed down. The restarted old writer still held the stale claim and rejected access through its closed epoch. This case covers loss of a data-writer guest after the cooperative close. Failover of the route authority, ingress redundancy, and loss of the writer before closure require separate cases.

In a private PostgreSQL primary and standby, the {bpref "promotion-coordinator-guard"}[Lean coordinator] waits for replay through the fenced final watermark, recovers lost activation and route-install replies, and rejects stale application reads and writes even after the old primary restarts. The fixture controls the physical replication pair and fences one application role with persistent access rules.

## Reconcile a missed notification
%%%
tag := "check-notification-inbox"
%%%

The notification check reconciles a complete injected inventory with duplicate and missing hints and lost delivery and acknowledgement replies. The capability workflow check rejects incomplete generated selections and preserves a checked selection across a failed destination observation. The publication proof fixtures reject incompatible provenance and observations from separate destination snapshots.

In `NotificationInbox.lean`, two {bpref "notification-subscriber-recovery"}[subscribers] receive equal payloads for one event. Every sweep runs without hints. The first inbox commits a deposit before its reply is lost. The sender commits the second acknowledgement before losing that reply too. Both calls report errors. After reopening SQLite, only the first subscriber should receive a retry. The inbox must replay its receipt without undoing a downstream acknowledgement. Each inbox must have one admission and the sender must retain both receipts.

## Verify inputs and resume a gated evaluation

In a focused pinned Nix probe the verified transfer accepts a signed closure copied into an empty store. A second destination already has the same selected path and root NAR but a dependency with different bytes. Nix copy can leave the destination's existing dependency in place. The checker rejects that receiving closure when the request requires the exact origin identities.

The Linux `lean-laws` {bpref "nix-verified-derivation-replica"}[replica fixture] records an attributed job from stock Nix evaluation and verifies its signed derivation closure while the primary store is available. It moves the primary directory away and prevents its selector from reopening before staging begins. The report replays with its original attempt, binding, ordinal, and name.

A replica with an unchanged registration table and corrupted dependency bytes is rejected before copy. The destination check also rejects a worker with corrupted bytes already registered there. The clean worker verifies the closure from a healthy replica and realizes the selected output while the original selector remains unavailable.

The same fixture uses distinct `hydra-run` processes to exercise the {bpref "nix-durable-derivation-origin"}[SQLite origin witness]. The first process stores the checked closure from the primary with an attributed admission. After losing the primary, later processes refuse a missing witness, a different invocation with the same derivation and output, and reassignment of the protected registry to a replica.

An exact recording retry leaves the original witness intact. A cold worker rejects a corrupt candidate and realizes the selected output through a healthy replica. The stored metadata and admission are byte-for-byte unchanged. The stores have isolated roots on one host. The deployment supplies storage durability and protection against collection.

A gated evaluation in `nixos-tests/lean-denotation.lean` makes its first committed report readable while the producer waits. An open retry starts no second producer. After its SQLite seal commits and the test drops the receipt, a reopened reader recovers the exact seal.

The injected completion authority rejects a proposal from the superseded assignment, and the replacement resolves with a fresh attempt. In the failure cases, the caller can abstain, a stale assignment cannot commit its classified failure, and a current failure can commit while the runner reports an uncertain receipt. The fixture observes the journal seal and the guarded completion decision separately.

## Check which adapters the portable modules import

`PortableImports.lean` examines the transitive imports of selected queue, evaluation and forecast modules, including private dependencies. It rejects five named adapters for Linux cgroups, systemd telemetry, managed Iets execution and sampling, and Nix execution. This checks a specific dependency boundary. It does not establish portability of the entire runtime.

`EvaluatorProfileConfig.lean` checks the combined import closure of evaluation prelaunch and recovery against six named modules for concrete profiles, producers, input staging and Nix. It decodes a retained UTF-8 grant, checks the attributed source and passes the expected rejection bytes to a substitute journal. A changed profile or a 31-byte operation token must fail validation. This checks example bytes and imports without exercising durable storage.
