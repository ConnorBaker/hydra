import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Verification" =>
%%%
tag := "verification"
%%%

Lean checks the definitions and theorems attached to each Blueprint card. The standalone `lean-laws` check elaborates examples of availability, evidence demands, and completion choreography, and runs finite scenarios for reconciliation and placement. The NixOS fixtures exercise particular executions of the runtime with real stores, databases, or gRPC peers. Correspondence between those executions and the abstract models remains an obligation wherever Blueprint leaves the adapter proof open.

# Evaluation, realization, and transfer

The `iets-evaluator` check runs the {bpref "single-job-controller"}[one-shot controller] with native `iets`. A report for `ci.job` starts a worker that realizes `out` in the daemon store. The worker compares the report with the recursive derivation document and checks the output's closure, including its requested `dev` dependency, before releasing the pipe that holds the next evaluation report. A separate comparison checks that `hydra-run controller` preserves the supplied source and selection and returns the same derivation and named output as a direct request in that store.

In the {bpref "nix-derivation-handoff"}[separate-store handoff], `iets` reports an admitted derivation registered in the evaluation store. At admission, the isolated build store has neither the derivation nor its selected output, and the evaluation store has not realized that output. The worker stages the derivation and realizes `out` only in the build store. Before releasing evaluation, the fixture compares the staged derivation's bytes and reported requisite paths, checks the output's reference to `dev`, and reads the contents of both output objects. The fixture uses two local stores in the same namespace with substitutions and remote builders disabled.

For the handoff, the guest signs the fixture builder's closure and passes the public key only to the test invocation. The earlier signed VM run exercised this configured trust with Nix signature validation enabled.

A controlled producer tests delivery before exit and cleanup after an invalid report or a callback failure. The {bpref "iets-report-stream"}[stream adapter] drains stderr concurrently. Its failure report retains the last 64 KiB before decoding and marks truncated diagnostics. The {bpref "iets-discovery-refinement"}[evaluator correspondence] still needs an account of source identity and which scopes a terminal observation covers.

Another gated report declares `out` with an unresolved path. The worker follows the producer's realized output to the generated derivation, then compares the composed lookup with the nested Nix build. It checks that a distinct destination lacks the final artifact, copies the artifact, and checks the exact three-path closure, the two reference edges, and file contents in both stores before releasing the gate. This exercises the {bpref "job-output-to-store"}[job-to-store obligation] with one selection, one generated hop, and one transfer. The general argument still needs coherent observations and any retention promise specified by the destination contract.

The `lean-denotation` VM exercises {bpref "nix-store-queries"}[store queries] through the daemon on a three-object chain, a leaf, and an unregistered path. The `lean-laws` check verifies acceptance of the complete closure and rejection of a shallow view using an abstract three-object chain.

Focused checks with pinned Iets and an isolated cache root observed a cold compiled IR write and a warm IR load, with the same unordered set of reports. The packaged `hydra-run controller` created an IR entry with default cache settings and respected `IETS_CACHE=false`. Another process read a NAR-pinned tarball from the fetched-input store after the original archive was removed, while the evaluation caches were disabled. In an isolated daemon, the default evaluation registered the reported derivation without realizing its outputs. The `--no-instantiate` run reported the same identity without registering it. These checks distinguish input availability, compilation reuse, and store registration from journal replay.

A private-daemon check registered a source path that the Iets process could not read at its logical store location. Selecting that daemon as the evaluation store left the raw-file evaluation unable to open its input. With the same source bytes supplied at a locally readable path and the same daemon selected, Iets emitted a report and registered the resulting derivation.

# Remote evaluation and report replay

The `evaluator-journal` check runs a {bpref "grpc-evaluation-journal-page"}[native Lean server and client] on separate NixOS guests with a {bpref "sqlite-evaluation-journal"}[SQLite report journal]. A controlled producer commits an Iets-format report and remains open behind a gate. A controller reads it and commits a realization grant. The test kills that controller before it saves the read position. A fresh process rereads the page, verifies the exact prior dispatch and grant receipt, and distinguishes an empty running page from termination. The fixture checks one selected output and records a grant without running a build.

The producer later records a failed exit. The server restarts, and the consumer resumes from the position saved by the replacement controller. It recovers the terminal outcome and the earlier positive work descriptor. A separate scenario captures reports from pinned Iets and consumes the typed job and diagnostic through the same native endpoint. Both scenarios passed in the two-guest VM test.

Focused checks with pinned SQLite kill a writer after commit and recover the exact report in a new process. Independent Lean and standard protobuf peer probes exercise attempt and position mismatches, report gaps, and failed or missing status. Correspondence for durable registration and report retention depends on the deployment's guarantees.

# Durable registration and split-store realization

The `evaluator-registration` fixture runs a native Iets evaluator, a replaceable controller, and a worker in separate guests. After the first two reports, the third job's expression imports a FIFO, which blocks the evaluator itself. The controller commits two SQLite registrations and is killed before the second receipt or cursor advance. A new process enumerates the ungranted intents, recovers the exact keys through replay, and grants work. The test driver relays assignments and results as JSON. The worker stages each derivation from a signed HTTP cache into its separate local store and builds `ci.first^out` and `ci.second^debug`. The fixture checks the selected bytes and reference closure, confirms neither output exists in the evaluator's store, and commits both guarded decisions before writing to the FIFO. Releasing the evaluator produces a late per-job diagnostic, and the test recovers the original registrations and receipts.

The integrated three-guest NixOS fixture passed. An earlier two-guest VM probe independently exercised the signed-cache handoff while evaluation remained open. These executions cover the registration fault and worker handoff at the configured authority and store boundaries.

# Jobset triggers and remote execution

The packaged `jobset-gateway` VM passes a browser trigger through the Perl UI to the {bpref "jobset-web-gateway"}[Lean gateway]. With native Iets held at an evaluation gate, the UI reports the named output's successful local build. The same run ID remains visible after evaluation closes. A second configured jobset gets its own run and artifact. The guest uses a local Nix daemon and neither a legacy evaluator nor PostgreSQL.

The three-guest `jobset-distribution` run used the pinned Nix gRPC store adapter without SSH. While evaluation is gated, each of two one-slot workers receives a distinct derivation. The workers' RPC logs show store uploads and build requests. The test reads both selected outputs and their dependencies, confirms each output is absent from the other stores, and checks that the UI keeps the outputs associated with the same run when evaluation closes. The workers trust a fixture signing key.

In the two-guest `evaluator-start` run, an independent protobuf client reads the first report while Iets waits, then recovers the exact sealed page after a worker restart. The launch log records one child across exact retries. A changed profile is refused and a fresh attempt launches its own child. A separate native gRPC probe drops the begin result after the SQLite binding commits. The caller sees `UNAVAILABLE`, and an exact retry returns the original open attempt with an empty journal.

The three-guest `remote-jobset-gateway` check starts a configured evaluator profile from a browser trigger over native Lean gRPC. The gateway reads report pages and orders realization over the Nix gRPC store adapter. It observes `ci.job^debug` in the worker store before the evaluator closes. After the gateway restarts, retrying the same browser trigger returns the same durable run and the launch log still contains one entry. A separate native probe kills the gateway during assigned work. The remote evaluator continues and the replacement recovers the run and successful evaluation while the guarded realizations remain pending.

The cross-guest test uses one SQLite registry, selected evaluator and worker stores, fixture signing trust, and plaintext gRPC on an isolated network. The {bpref "jobset-gateway-transport-refinement"}[gateway correspondence], authority replacement, authentication, and automatic recovery of interrupted work remain open.

The `lean-laws` registry checks run without VMs. Separate Lean processes reopen SQLite and recover the original trigger, attempt, source binding, report, and seal. On Linux, two clients of one isolated PostgreSQL writer check exact concurrent replay, collision on a changed request, distinct allocations, scope-local inventory and latest-run selection, and replay after allocator exhaustion. Both backends passed focused runs with pinned SQL tools.

# Consecutive Nixpkgs revisions

The two-guest `nixpkgs-release-journal` test passed with the packaged Lean runtime. It imports the real `pkgs/top-level/release.nix` from two fixed-output sources on `release-26.11`. The later Git commit is a direct first-parent successor. Pinned Iets evaluates and registers the selected `hello.x86_64-linux`, `coreutils.x86_64-linux`, and `tarball` jobs. A controller reads their reports across native Lean gRPC and checks the distinct source bindings, unchanged package derivations, revision-sensitive tarball derivations, and recovery of both journals after a service restart. [Earlier revision](https://github.com/NixOS/nixpkgs/commit/cb426f0cdcffaae95cf5c64330371880c16b0243) [Later revision and first parent](https://github.com/NixOS/nixpkgs/commit/c8885d2a398f53541d10ffc942829889bb43c941)

After restart, a fresh reader feeds the later successful seal into the {bpref "standing-evaluation-snapshot-plan"}[standing policy] first. The two accepted rechecks are discharged, and the exact request for the earlier revision remains outstanding. Reading the earlier successful seal discharges that request. The fixture supplies the accepted requests and controls the order of report observations.

The opt-in `nixpkgs-release-matrix` VM runs pinned Iets on the unfiltered release expression at both revisions, with the package systems argument set to x86-64 Linux. Upstream bootstrapping and cross jobs remain in that expression. The recorded run produced 79,331 derivation reports and 4,408 nonfatal diagnostics per revision, with unique attribute paths and totals matching the producer's summary. The traversal uses `--no-instantiate` and disables import from derivation.

An independent stock Nix evaluation compares the derivation path, system, and named output paths for `hello`, `coreutils`, `ivm`, and `tarball` on both revisions. It also confirms that the deliberate upstream attribute fails. The selected comparisons passed in a focused VM run. The `ivm` and tarball derivations change across the revisions while `hello` and `coreutils` remain stable. Coverage of the intended job names and general agreement with stock Nix remain open.

# Durable completion

The `completion-history` check runs a common controller recovery scenario against the {bpref "sql-completion-adapters"}[PostgreSQL and SQLite adapters]. The test kills the controller process after commit and before reply. A fresh process reads the decision, checks identical and conflicting retries, and checks isolation between request generations. The PostgreSQL database runs on a separate guest and stays active during recovery.

The {bpref "postgres-guarded-completion"}[guarded PostgreSQL] cases use two controllers and one database guest. The test holds a request row and observes the second controller queued behind the first before releasing it. It checks exact receipts after both processes exit successfully. When both submit the same expected assignment, one grant succeeds. Replacement queued first makes the old report stale. Resolution queued first commits the decision and causes the replacement to be refused. A fresh process recovers the winning decision.

The lost-grant scenarios exercise the same {bpref "recoverable-completion-store"}[recoverable interface] through the {bpref "postgres-recoverable-grants"}[PostgreSQL] and {bpref "sqlite-recoverable-grants"}[SQLite] adapters. A controller is killed after the grant commits and before replying. A fresh process observes the exact pending dispatch, including its work descriptor, before it retries the original grant. Both variants then contest replacement and compare the resulting dispatch, grant receipts, and resolution receipts with the Lean grant model. PostgreSQL queues two controllers against a locked row. SQLite starts competing tasks against the same local database file.

The shared scenario checks that an earlier refusal stays replayable, historical grants do not restore superseded dispatches, and stale claimant or assignment values cannot resolve the current generation. It also checks replay of the winning decision and isolation between generations. Focused runs passed with pinned PostgreSQL and SQLite. These finite histories exercise the {bpref "assignment-grant-recovery"}[grant recovery obligation]. Relating all allowed concurrent histories and covered storage failures to the model remains part of adapter correspondence.

## Discovering work after controller loss

The {bpref "current-grant-discovery-interface"}[current-grant discovery] fixture prepares an isolated ledger on each adapter. It commits live grants for two generations of one request and a live grant under a second request. It also commits a replacement, a terminal resolution, and a reservation without a grant. The test kills the preparing controller after commit and before reply. The fresh observer runs on a different controller guest for PostgreSQL and in a new process on the same guest for SQLite. It receives connection settings without a list of generation keys and observes the grants across the whole ledger and within the scope of one request.

The fixture checks that discovery returns each expected generation once, irrespective of order. It reads the dispatch for each returned key and compares the current assignment and work descriptor, including non-ASCII text and a NUL byte. The terminal and unassigned generations are absent from the key sets, and the request-scoped observation excludes the other request. A historical receipt remains replayable after replacement. Repeating the scoped observation after that replay returns the same key set and current dispatches. General guarantees for dispatch progress and writer promotion remain open.

## PostgreSQL promotion after synchronous flush

The `completion-failover` fixture uses a PostgreSQL 17 primary, a physical standby, and a controller on separate guests. With standby replay paused and the standby receiver stopped, the fixture issues a real evaluation journal seal and observes its commit waiting in `SyncRep` without a reply. It resumes the receiver and observes the successful reply while replay is still paused. It powers off the writer, checks the old endpoint is unavailable and the standby has received further WAL beyond the replay position, then resumes replay and promotes the standby manually.

Fresh processes read exact live dispatches at both scopes, replay grant and terminal replies, replace a grant, and commit a guarded resolution. The seal is observable with its original source, report, count, and terminal bytes. An identical seal replays, a changed outcome conflicts, and the sealed attempt refuses new reports. A separate open attempt retains its original binding and report and accepts a second report and a seal on the promoted writer.

The three-guest scenario passed using the pinned fixture and freshly compiled Lean verifier. The prefix preservation laws assume protection of the acknowledged log prefix, and this fixture observes preservation for one configured writer failure and one tagged seal. The old writer stays offline throughout recovery, the clients switch endpoints explicitly, and the fixture supplies trusted claimant identities. Endpoint selection, authentication, writer fencing on restart, and the general {bpref "database-failover-refinement"}[failover correspondence] remain open.

# Bounded dispatch reconciliation

The {bpref "bounded-dispatch-reconciliation"}[bounded reconciliation] `#eval` in `lean-tests/denotation.lean` runs one pass with injected discovery, an in-memory grant model, and caller-supplied work and evidence checks. A duplicate generation receives one dispatch lookup, and results preserve first occurrence order. Two workers overlap under a bound of two. A third starts when one slot opens while the first worker is still gated.

The first worker fails. The second observes a grant whose replacement during work causes its attempted resolution to return stale. Both generations remain pending. The third reads a replacement grant and commits with its accepted evidence. The fourth has become terminal before its dispatch lookup, so the pass skips its work. The fixture also checks rejection of zero concurrency, propagation of a discovery error, and lack of dispatch lookups after failed or empty discovery. A focused run with the pinned Lean toolchain passed.

The {bpref "dispatch-reconciliation-observations"}[runtime trace bridge] observes the same fixture calls. The test requires distinct typed paths for stale resolution, a committed decision, an absent dispatch, and a successful empty inventory. A separate pinned SQLite probe exercises the bridge at the callable adapter boundary, including a lost reply after a real commit.

## Atomic reservation and grant

The `reserved-grants` fixture exercises the same {bpref "unit-reserved-completion-store"}[unit-slot interface] with SQLite and PostgreSQL. Two calls for different requests contend for the last slot. The fixture settles the winning hold, retries the earlier capacity refusal, and kills that caller after the grant commit and before its reply. A fresh caller recovers the exact receipt and current hold. A separate case checks that a settled pending assignment keeps its stamp available to a fresh planner. An old grant replay creates no new hold, while a new proposal using that stamp can install a successor.

The three-guest run passed against both pinned SQL engines with the packaged Lean verifier. An independent Lean probe also ran two sweeps against the same held assignment and observed both work callbacks starting. The accounting tests bound recorded holds. Worker execution admission needs its own correspondence to account for each physical start against a hold.

The receipt lookup cases passed on both engines. An operation refused for capacity leaves no receipt. A recorded rejection or grant remains readable through settlement and replacement. In the PostgreSQL case, an independent controller reads while both contenders wait on the pool lock, observes no receipts, and later reads the winner's exact committed receipt. This distinguishes observation of a committed snapshot from a fence on a later grant.

The `lean-laws` placement fixture offers two forecasts with quiet intervals preceding a resource burst. Overlapping both bursts exceeds CPU and memory limits. A staggered placement satisfies the supplied limits and passes the exact validator. The example concerns the given forecasts and capacity snapshot.

## Standalone gRPC placement

The `scheduler-grpc` check passed with the compiled Lean planner and an independently generated protobuf client on separate NixOS guests. It submits mixed evaluation and realization requests, exercises cumulative CPU and memory charges, and changes the available work and held load. It verifies typed errors for invalid snapshots and exact placement identities for accepted ones. Two independent channels send different snapshots using the same work identifiers, and each observes its own correlated plan. A fresh planner process returns the same result for identical input. The test observes planning replies. The reservation and worker fixtures exercise those subsequent effects separately.

A focused native RPC check sent 192 requests with 1,536 offers in a 129,980-byte payload and recovered the expected 48 placements. It also verified the size error for a payload one byte above the application limit. A separate native Lean client check exercised reply reconstruction and validation. The selected case gives a wire and planner smoke test.

A composition scenario obtains two valid proposals over independent native gRPC channels against the same last slot. It durably prepares both, then submits them concurrently to one SQLite reservation authority. One caller reads the exact winning receipt from its settled local journal. The capacity refusal leaves the other call pending with its original arguments, and a lookup at the authority finds no receipt for that call.

The `lean-denotation` fixture also runs a scoped admission loop against SQLite. It seeds an authoritative commit while the caller journal remains pending, then recovers the receipt from a reopened journal. A failed pending inventory read blocks new submissions. After a wake releases capacity, the loop retries the original proposal and preserves its identity and arguments. It also checks that a policy-deferred pending proposal retains its exact arguments and reaches no grant.

## Worker admission after controller replacement

The `worker-admission` fixture uses a native Lean gRPC worker and SQLite holds. After the first controller dies before receiving its admission reply, a fresh controller uses the same grant and recovers the exact handle. A second fault blocks the start reply after an external child acknowledges launch and writes its PID. The replacement controller replays the start, and the launch log records one child. While the child waits at its exit gate after stop, join and retirement report busy and a competing allocation is refused. The hold remains after the worker joins the exited child. Retirement releases it.

A separate permission is retired before it starts. Two controllers submit start requests for the same successor in the reused slot and observe one new start and one already-started reply. The fixture checks one successor PID and rejects the old delayed start while the successor is alive. All three scenarios passed in the targeted three-guest run. Admission and retirement records live in one worker process throughout. Worker restart and accounting for builds that outlive a client of an external build service require additional correspondence.

The two-guest `realization-worker-grpc` fixture runs the packaged worker and a separate Nix gRPC origin. The caller drives native worker control against a held SQLite dispatch. The worker downloads the signed derivation closure, builds the named output through its local daemon, and checks the artifact and dependency bytes. A replay returns the recorded decision. The fixture checks that the output stays absent at the origin and that the slot remains charged without a whole-attempt quiescence observation. Generated output lookup and recovery of an already-launched build after worker restart require separate checks.

# Completion over native gRPC

One `lean-denotation` scenario runs a native Lean server and an independent protobuf client on separate guests. The server uses the {bpref "worker-completion-session"}[local session type] for issued assignments and accepted reports. The client reconnects to the same running server and checks that an identical retry returns its recorded result and that a conflicting retry leaves that decision intact. This variant stores its history in memory.

The durable scenario uses the {bpref "postgres-recoverable-grants"}[PostgreSQL grant adapter] on a third guest. The test kills the server after a grant commits and before the client receives its reply. A replacement process on the same port recovers the dispatch descriptor from the same writer. An exact retry retrieves the original receipt. Changes to the supplied arguments or asserted claimant are rejected. The test also checks replacement, replay of a historical receipt or refusal, rejection of a superseded report, and replay of the winning terminal decision after reconnect. The fixture supplies trusted claimant identities. Authentication, eventual dispatch, and the {bpref "completion-session-refinement"}[general asynchronous correspondence] remain open.

# Local checks with injected dependencies

A focused Lean run of the {bpref "controller-with-evaluator"}[backend-driven controller] uses an alternate typed evaluator. It starts work from an accepted report before allowing the invocation to finish. The run checks suppression of duplicate dispatch, retention of diagnostics and accepted reports across late failure, and separate evaluation and work outcomes.

A focused Lean run of the {bpref "recoverable-generation-runner"}[recoverable runner] uses an in-memory instance of the grant model, including a structured work descriptor. It exercises missing or rejected evidence, worker and checker errors, replacement during execution, and a lost reply after a simulated commit. This checks the control path with the supplied evidence policy. The SQL scenarios above exercise persistence directly through the store interface.

The `lean-laws` check runs the {bpref "realization-registration-recovery"}[registration reference test] in `lean-tests/RealizationHandoff.lean`. It loses a wakeup and a registration reply, then recovers the same citation and generation. Model-backed realization succeeds while the evaluator remains open and stays recorded after the evaluator fails. `lean-tests/ReportMaterialization.lean` checks that rereading a page after a lost registration reply recovers the same keys, advances the cursor once, and preserves the accepted reports through a late failure.

A gated evaluation in `nixos-tests/lean-denotation.lean` makes its first committed report readable while the producer waits. An open retry starts no second producer. After its SQLite seal commits and the test drops the receipt, a reopened reader recovers the exact seal. The injected completion authority rejects a proposal from the superseded assignment, and the replacement resolves with a fresh attempt. In the failure cases, the caller can abstain, a stale assignment cannot commit its classified failure, and a current failure can commit while the runner reports an uncertain receipt. The fixture observes the journal seal and the guarded completion decision separately.

# Reproduce the checks

The Linux test workflow selects the standalone `lean-laws` check and fifteen Lean NixOS fixtures. The VM job requires accessible KVM. Run the same x86-64 Linux checks together to reuse the pinned runtime build. The standalone check lives in `lean-tests/` and the VM definitions live in `nixos-tests/`. Runtime programs build separately from the manual. Checks that execute Lean source use the compiler and modules in `hydra-lean-runtime.lean`.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build -L --no-link --keep-going --max-jobs 1 \
  .#checks.x86_64-linux.lean-laws \
  .#checks.x86_64-linux.lean-denotation \
  .#checks.x86_64-linux.iets-evaluator \
  .#checks.x86_64-linux.evaluator-journal \
  .#checks.x86_64-linux.evaluator-registration \
  .#checks.x86_64-linux.evaluator-start \
  .#checks.x86_64-linux.nixpkgs-release-journal \
  .#checks.x86_64-linux.jobset-gateway \
  .#checks.x86_64-linux.jobset-distribution \
  .#checks.x86_64-linux.remote-jobset-gateway \
  .#checks.x86_64-linux.realization-worker-grpc \
  .#checks.x86_64-linux.completion-history \
  .#checks.x86_64-linux.completion-failover \
  .#checks.x86_64-linux.reserved-grants \
  .#checks.x86_64-linux.scheduler-grpc \
  .#checks.x86_64-linux.worker-admission
```

The unfiltered release traversal is opt-in. Its result includes `summary.json` with both revisions' report counts, runtimes, and selected derivations.

```
nix build -L .#hydraJobs.nixosTests.nixpkgs-release-matrix.x86_64-linux
```
