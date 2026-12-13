import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

#doc (Manual) "Bounded dispatch reconciliation" =>

For a placement decision follow {ref "check-load"}[the measurements], {ref "check-planner"}[the proposal] and {ref "worker-locality-checks"}[the choice of store]. A worker still needs {ref "check-grant-retry"}[an admitted grant]. If a controller disappears, check {ref "check-worker-recovery"}[the launch and settlement evidence].

The {bpref "bounded-dispatch-reconciliation"}[bounded reconciliation] `#eval` in `lean-tests/denotation.lean` runs one pass with injected discovery, an in-memory grant model, and caller-supplied work and evidence checks. A duplicate generation receives one dispatch lookup, and results preserve first occurrence order. Two workers overlap under a bound of two. A third starts when one slot opens while the first worker is still gated.

The first worker fails. The second observes a grant whose replacement during work causes its attempted resolution to return stale. Both generations remain pending. The third reads a replacement grant and commits with its accepted evidence. The fourth has become terminal before its dispatch lookup, so the pass skips its work. The fixture also checks rejection of zero concurrency, propagation of a discovery error, and lack of dispatch lookups after failed or empty discovery. A focused run with the pinned Lean toolchain passed.

The {bpref "dispatch-reconciliation-observations"}[runtime trace bridge] observes the same fixture calls. The test requires distinct typed paths for stale resolution, a committed decision, an absent dispatch, and a successful empty inventory. A separate pinned SQLite probe exercises the bridge at the callable adapter boundary, including a lost reply after a real commit.

# Atomic reservation and grant
%%%
tag := "check-grant-retry"
%%%

In `lean-laws`, `PostgresLaunchRecovery.lean` opens two controller handles against one PostgreSQL authority with two of three slots held. An exclusive lock on the pool lets the driver observe both fresh requests blocked without receipts or assignments. Releasing the lock must yield one grant and one capacity refusal.

After reopening, the losing operation must remain refused until the winner's unused grant retires and releases its slot. The same losing operation then takes that slot. After both retire and PostgreSQL restarts, both grant receipts must remain and neither dispatch may revive. This exercises concurrent clients of one store. A race through separate live frontends needs its own check.

The SQLite adapter requires a failed command batch to leave earlier writes in the same transaction uncommitted. The `lean-laws` check runs `lean-tests/SQLiteTransactions.py` against the pinned client. It verifies a successful control transaction, then induces a uniqueness error after writing a second row and printing a tentative result. A fresh process must see only the control row. The check uses both a command argument and a single line on standard input.

Two Nix-provided shells returned an error for this probe. The tested 3.54.1 build rolled back both batches. The tested 3.53.1 build retained the second row in both cases. Splitting the statements over several input lines hid the problem. Run `python3 lean-tests/SQLiteTransactions.py /absolute/path/to/sqlite3` in the pinned development environment before substituting a different client. The runtime accepts an explicit executable without running this probe.

The {bpref "worker-ledger-continuity"}[ledger checks] give two SQLite files identical grants. `SQLiteLineage.lean` replaces the file behind open handles for unit slots, named capacity, scoped reservations and reservations with evidence. Reads, decisions, releases and retirement through the old handles must fail.

In a second case the controller has already read one evaluator's seal when the quiescence callback switches ledgers. The other ledger has the same key, assignment and claimant but a different operation and journal. Its request must remain pending and charged. Restoring the first file permits the original settlement.

## Recover the original grant or withdrawal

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

## Bind the grant to a worker and ledger

The `NamedRealization.py` regression runs a real Nix build across scheduler restarts. A changed scope and a missing charge must prevent a fresh worker claim. Under the default direct worker policy a completed job can still hold its capacity. An explicit whole-attempt success assumption permits a second full-demand assignment. In the managed case, the join observation must include descendants.

`WorkerStartup.py` rejects a remote authority mixed with a ledger or managed execution, a malformed route and a misplaced trust setting. `NamedAuthorityGrpc.lean` checks the {bpref "named-authority-receipt"}[reply decoder] against all 21 result tags. Changing the invocation, scope or history invalidates the reply. An injected claim that consumes permission and then throws must return `UNAVAILABLE` without a receipt. A retry must report `alreadyClaimed`.

The gRPC driver repeats all three claim outcomes for a bound request. Keeping the invocation and dispatch fixed but changing only `Pod-A` to `pod-A` invalidates the echoed receipt. Missing, invalid or repeated instance fields and an instance on a different operation must fail before the authority is called. The lost response case covers both claim forms.

`NamedAuthority.lean` binds two workers to the same assignment. Only the current instance runs the test action. After another rebinding the worker that started it can still commit the outcome, attest quiescence under the explicit test trust policy and settle once. Its local result remains visible.

`BaselineRelay.lean` checks the standby instance on pressure activation. These tests assume truthful worker identity. They simulate routing and replacement, start no actual builder, and do not establish network authentication, remote result recovery or migration correctness.

The offline Helm test checks the exact Pod field reference, both rendered worker configs and disabled token automount. It rejects missing, false and string warm flags and a static instance field. `WorkerStartup.py` exercises malformed identities, contradictory configuration and ordinary direct compatibility by stopping at an invalid listen address after worker configuration. These checks do not establish runtime environment injection or actual SQL permission behavior. Pair them with the gate tests and the K3s fixture.

The chart check also renders a cache on just one worker. It checks HTTP and HTTPS URLs and per-worker trust settings. It rejects credentials, query options, fragments, malformed public keys, duplicate key names and attempts to add settings through a key.

For the worker probe the chart test accepts a 256-byte store identifier. It rejects a 258-byte multibyte identifier, empty or malformed values and a worker with an uncached second scope.

## Stage the derivation before execution

`lean-tests/DerivationReplica.lean` stages from a file cache and takes its archive directory offline while leaving the metadata available. An already complete worker succeeds. A cold worker and a worker with corrupted local input fail. `lean-tests/WorkerStartup.py` checks the direct mode and invalid routes before binding a port. These checks exercise isolated stores and startup parsing, with no claim about a live Kubernetes route.

`DerivationReplica.lean` also drives the named realization consumer with a SQLite cursor and fresh worker handlers in process. An ungranted request needs no worker. With a grant held and archives unavailable, require a {bpref "named-staged-start"}[preflight] failure, an unchanged assignment, an unrecorded permission and no action or output.

Restore the archives and change the admitted instance. Repeat the sweep on the same store. Require one call to the replacement’s realization action, the expected output bytes and settlement of the original grant under the same operation.

For a second grant, consume the permission directly at the authority without starting the action. Change the instance again. Require the fresh direct worker to refuse Bind and the sweep to fail with the claim and charge intact, even with the first output available. The test sets the gate explicitly and trusts return from the synchronous action. It exercises neither network loss nor Kubernetes replacement.

The Linux `NamedRealization.py` check repeats its build with direct workers configured only with gRPC routes for reservation operations. A relay substitutes an independent authority with the same grant, claimant and descriptor. Both reservations must stay charged with no launch. In another ledger the relay cuts the authority reply after a committed claim.

Retrying at the live worker and then a fresh worker must leave that grant pending and charged with zero Nix build calls. Cutting the worker’s Start reply instead must allow a fresh scheduler to observe the gated builder and complete the original grant after one Nix build call. The processes use loopback and a shared filesystem. This checks operation without a worker database setting. Host isolation and transport authentication remain deployment obligations.

The {bpref "managed-nix-joined-failure"}[managed failure policy] regression supplies retained command records to the file-backed worker and uses real SQLite. It checks that uncertain or unrelated observations cannot decide a current request. With the policy enabled, a lost resolution reply permits recovery of the same failed decision.

Even then, releasing the charge requires separate quiescence evidence. The test exercises a prior revocation and the default policy as controls. The fixture supplies the command records, so it leaves correspondence with the operating system open.

In `NamedFailure.lean`, a second ledger records the same grant and launch claim. Its worker must refuse the first ledger's execution directory. The detached reader must reject the foreign claim, and the running worker must refuse a join after the directory loses its ledger binding. The other request stays pending with its charge intact.

## Retain the selected closure across collection

`NamedRetention.lean` checks {bpref "named-worker-retention"}[retention after settlement] with a named SQLite grant, a managed journal and two private Nix stores. It supplies a synthetic joined result for `dev`. No worker launches a builder. Retention must fail before success, retirement or recorded quiescence. The superseded grant must fail even though it has the same work descriptor as the winner. A changed demand, missing checked result, different store or mismatched reference must leave no binding.

After settlement the adapter roots only `dev`, whose closure includes a prerequisite. Garbage collection must preserve both paths and remove an unrelated control. Reopening the execution boundary and root registry must recover the exact reference. A separate check simulates a missing provisional link. A retry without that link needs an active registry binding. A wrong key or a released binding must block the cleanup callback.

To test {bpref "nix-publication-recovery"}[publication recovery], the fixture copies the closure to the receiving store and reserves a registry key there. Collection before root installation must remove both paths. It copies again, discards the reply to `ensure` and reopens the receiving registry in the same process. A read-only check must recover the prepared reference, root and closure metadata before the fixture releases the source. Collection in both stores must now leave only the receiving copy.

`checkRecovery` must accept the receiving observation both before source release and after source collection. A different key, the source reference, an observation with the wrong tag or the source receipt in place of the receiving history must each fail.

Deleting just the receiving root must yield a pending observation even while both paths still verify. Another collection must remove both paths. Observation must still report pending without reinstalling the root. Explicit release leaves a distinct tombstone. The source must reject reuse of the released reference and key while retaining success with no held capacity. This tests reply loss in one process. It leaves cross-host crash recovery open.

## Recover delivery after a partial publication

`NamedDelivery.py` and `NamedDelivery.lean` count archive response bytes from a loopback binary cache during {bpref "named-receipt-recovery"}[named receipt delivery]. A cold receiver downloads the selected output and a prerequisite once each. The next output shares that prerequisite and needs only its own archive.

A different registry using the same store needs no archive bytes even after the prerequisite archive disappears. A cold store must fail then. The check rejects changed dependency metadata and corrupt local contents before retention. After cache shutdown, an active registration recovers the original reference with a fresh tag. These counts exclude metadata, headers and retries outside the fixture.

`NativePublication.lean` checks {bpref "native-retained-publication"}[historical publication] with an unsigned two-path closure created by `builtins.toFile` in a private Nix store. The fixture supplies the build report and launches no worker. After losing a completion reply it recovers the original receipt.

A pending copy of the ledger and a different ledger with identical terminal bytes must both fail before creating the receiving store or any roots. A SQLite trigger then aborts the publication commit after retention. A fresh process completes the prepared publication without the source and discards the reply.

The next process must verify the root and its dependency at the destination. Adding a leading space to the recorded reference must invalidate both current observation and replay. After restoring the reference, the test removes the root. This leaves the artifact bytes in place but withdraws the current retention observation.

Replay must reject a changed destination, authority, store selector, namespace or root directory, a missing or altered binding, and a malformed reference. Exact replay recovers the historical publication without reinstalling the root. Lean also checks that a current observation for one completion and destination cannot serve another pair. The deployment must protect the ledger and root registry and preserve the origin dependencies through transfer.

The one-slot fixture requires explicit settlement before a second grant can reuse the slot. The separate unmanaged HTTP case observes both charges still held.

# Measurements behind a placement decision
%%%
tag := "check-load"
%%%

The `lean-laws` placement fixture offers two forecasts with quiet intervals preceding a resource burst. Overlapping both bursts exceeds CPU and memory limits. A staggered placement satisfies the supplied limits and passes the exact validator. The example concerns the given forecasts and capacity snapshot.

The {bpref "phase-forecast-feed"}[phase feed] fixture loads committed profiles in the Tribuchet archive schema with explicit measurement assumptions and checks that the generated JSON changes the durable queue's placement under CPU and memory estimates. Missing quantities and mismatched workers or work kinds preserve the baseline placement.

Archived builds and legacy charges without a work kind can inform realization only. An explicit null kind is invalid. An independent native profile file exercises exact execution attribution, measured zero memory, and time grids that extend past a recorded profile. Missing clock and population declarations decode and leave advice unavailable. A running archive profile is incompatible with an elapsed grid.

The mixed case in `PhaseTelemetry.lean` supplies synthetic native profiles for an evaluation on A and a realization eligible on A or B. The CPU and memory estimates move the realization to B. The in-memory comparison and the queue's local planner reading the serialized forecast must agree. Changing the evaluation request to a realization leaves the original placement in force. Forecast accuracy on live workloads remains open.

## Attribute a sample to a managed build

The {bpref "managed-realization-cgroup-telemetry"}[realization collector] fixture uses the file-backed managed admission gate and a deterministic systemd view. Wrong grants cannot attach. Zero readings, an unavailable gauge, and a resetting cumulative CPU counter retain distinct interpretations. A new invocation at the same unit path ends the old observation. The whole action still returns its original result and the boundary retains its own quiescence observation.

A separate check of the {bpref "linux-phase-meter"}[shared Linux meter] uses simulated `systemctl` responses and fixture files. Attachment must reject a mismatched invocation or ambiguous properties. Changing the cgroup path or replacing the invocation between the checks around a reading must invalidate that reading. Even a larger CPU counter at the same path cannot connect two invocations.

In `RealizationTelemetry.lean`, `hydra-phase-collect` must still return a profile array by default. With `--recording`, a missing, zero, future or duplicate service start timestamp or a different invocation must fail without output. The fixture checks the admitted occurrence, unit and `launch` reference to the service's main process. Monotonic clock readings taken around the command must bracket the recorded interval.

The fixture passes that recording to `hydra-phase-forecast` with a hypothetical idle baseline. Placing the one observed interval exactly on a slot must preserve its measured zero CPU charge. Moving the proposed launch one microsecond later leaves no fully covered slot and must remove the offer.

The `managed-nix-worker` VM collects one interval from the build service while its sandboxed builder waits on a pipe. Independent clock and cgroup readings must bracket the interval and its CPU use. The driver checks the service invocation, admitted occurrence, positive charged memory and unavailable runnable demand. A wrong descriptor before settlement and a new collection after the join must both fail.

After settlement the driver projects the saved recording with a hypothetical idle baseline. Exact alignment must reproduce the rounded-up CPU average and sampled memory. A one-microsecond shift must leave no usable slot. The recording covers one service interval and cannot establish the cost of work outside the service.

## Project a partial recording onto the planning window

Fake owned-process providers exercise the {bpref "phase-measurement-source"}[common sampler] without platform services. They retain execution identity, memory basis, clock, zero readings, and unavailable quantities. The prefix ends when a provider reports a replacement. Different providers on the same measurement basis produce matching forecasts. The fixture distinguishes footprint from charged measurements, whole owned-process from single-process measurements, and running from elapsed intervals. A macOS runtime check remains open.

`PhaseSampler.lean` checks the {bpref "elapsed-phase-recording"}[elapsed sampler] with a seven-microsecond offset. A running-time clock or an initial reading before the reference event yields no recording. A measured zero and a missing CPU reading remain distinct.

`RecordingForecast.lean` feeds two partial recordings through the forecast executable and the queue reader. A missing reading on one worker and a missing baseline on the other leave one common CPU slot. At the start of the validity interval the reference planner moves the evaluation to the worker that fits. At expiry the queue keeps the original plan.

The same fixture tests the {bpref "queue-recording-forecast"}[recording configuration] against two captured grant calls. With matching inputs the planner runs twice and the queue proposes B. Changing B’s descriptor leaves the planner snapshot identical but suppresses the advisory call.

An omitted alternative, a different ledger or claimant, an expired window or a missing recording also keeps the original proposal for A. These checks use synthetic histories and stop before submission. The operator must justify the recordings and baseline for the current workload.

A separate projection in that test checks {bpref "recorded-cpu-slots"}[CPU rates] in two 100-microsecond slots. A single interval containing 100 microseconds of CPU over 200 microseconds gives 500 milli-threads in each slot. Splitting the interval at the boundary and recording all the CPU in the first half gives 1,000 then zero. Spreading the same CPU over a single 300-microsecond interval gives 334 in both slots after rounding up. An interval average cannot bound a shorter burst.

## Compare process readings with charged load

On Linux with readable procfs, `ProcessRecording.lean` runs the same Iets expression in two local worker roles and compares their two MiB results. Bash reports readiness before the first reading and waits for the sampler before handing off to Iets. The second reading follows the first result byte. Both must identify the same PID and start tick.

The process CPU counter covers the launcher during the interval and all Iets threads, excluding child processes. A short evaluation can report zero CPU ticks even when elapsed time exceeds a tick. The fixture hashes a shared four KiB input 32,767 times after the first known digest to give the counter time to advance. It still requires a positive tick increment and a pipe small enough to keep the writer present.

Two Bash processes take turns running a bounded loop. The fixture measures both processes during each loop. It sets each worker’s advisory limit to its historical CPU rate plus its measured busy rate minus one milli-thread. Three SQLite trials reuse those limits and the same two Iets histories with a {bpref "metered-recording-cut"}[metered baseline].

With A busy the grant moves to B. Withholding B’s final CPU counter gives `unavailable` and keeps A. Reversing the load preserves A. Each trial checks the reported planning effect, operation, descriptor and single hard hold. Both processes remain alive during planning. Their measured rates need not persist. The trials establish neither relative speed nor safe physical capacity.

`HeldLoad.lean` exercises the {bpref "held-load-projection"}[competing load estimate] with two simulated meters on separate clocks. A worker already using 334 milli-threads would exceed an advisory limit of 1,000 with another 667. The reference planner chooses the other worker when it has a free slot. A missing observation, a prediction ending one microsecond too soon or an occupied hard slot prevents that change. This test supplies the readings directly.

`MeasuredAdmission.lean` checks {bpref "scoped-load-observation"}[observation scope] with two handles to the same SQLite ledger and identical planner snapshots. The local policy supplies synthetic histories and meter readings. A fresh observation moves the proposal from A to B. Replaying the first reply through the second handle leaves A selected with `unavailable`. A new reply can select B again. Idle readings preserve A.

Changing only B's operation, claimant, expected assignment or descriptor source leaves the planner snapshot unchanged. The fixture's local policy checks each bound call and withholds advice in all four cases. A mismatched domain, ledger or pool, a missing meter and a failed read also leave A selected. Rolling the clock back, reaching expiry or moving the SQLite file during comparison must discard the change. The test checks the planner calls, the reported effect and the exact proposal. It submits no grant.

## Replan while an assignment remains charged

`MeasuredQueue.lean` drives the durable queue against SQLite with synthetic histories, a controlled clock and simulated meter readings. The inline reference planner initially places an evaluation on A and an unrelated realization on B by first fit. The measured comparison swaps their destinations.

The fixture compares each grant for the queued work with the selected offer and checks the charges. Changing the evaluation source invalidates the history match before any meter read. Reaching the expiry time after the read also preserves the original placements.

With only one shared slot, the comparison moves just the evaluation to B and the realization receives no grant. In a separate race a rival takes B during the meter read. The comparison still proposes the swap, but initially only the realization on A and the rival on B receive grants.

On Linux the managed worker on A builds the granted derivation in a private Nix store. The fixture checks that `out` was absent before admission, a different output cannot resolve and the returned path contains `realized`. On other platforms the fixture supplies a simulated realization. Repeating Start must launch no second build. The charge must survive completion until the fixture reveals the execution boundary's join receipt.

Even with A free, the next queue pass must preserve the exact pending proposal for B. Once the rival releases B, the original evaluation must receive its grant. The fixture invokes Iets with `--no-instantiate` and checks a single successful report in SQLite. The seal alone must leave the grant charged. A test callback supplies join evidence. Repeated settlement must leave all charges clear and no pending proposals. These controlled observations establish neither operating-system quiescence nor improved execution speed.

# Standalone gRPC placement
%%%
tag := "check-planner"
%%%

The `scheduler-grpc` check probes the {bpref "grpc-snapshot-planner"}[reference listener] from a second guest and the HiGHS listener locally. The latter probe must fail after stopping the listener. In a separate native control, a missing solver still allowed a serving health reply while a valid `Plan` returned `UNAVAILABLE`.

The fixture uses the compiled reference planner and an independently generated protobuf client on separate NixOS guests. It submits mixed evaluation and realization requests, exercises cumulative CPU and memory charges, and changes the available work and held load. It verifies typed errors for invalid snapshots and exact placement identities for accepted ones.

Two independent channels send different snapshots using the same work identifiers, and each observes its own correlated plan. A fresh planner process returns the same result for identical input. The test observes planning replies. The reservation and worker fixtures exercise those subsequent effects separately.

The {bpref "direct-gateway-placement"}[direct gateway placement] fixture drives the same pool used by the process-local gateway. A native loopback planner selects a different worker from the built-in policy. An unavailable planner, an empty selection, and an unoffered worker produce no charge or worker call. When a competing call fills the worker while another plan is outstanding, the dispatcher observes a new snapshot and uses another eligible worker. Each call returns its own live charge on completion.

## Check large replies and receive limits

A focused native RPC check sent 192 requests with 1,536 offers in a 129,980-byte payload and recovered the expected 48 placements. It also verified the size error for a payload one byte above the application limit. A separate native Lean client check exercised reply reconstruction and validation. The selected case gives a wire and planner smoke test.

The `lean-laws` receive-budget fixture sends an oversized unary length prefix before the caller finishes the request. The server refuses it before invoking the method. Later body frames on that stream continue through HTTP/2 flow accounting without being retained. The same connection then accepts an exact-limit request and a normal two-message streaming response.

The pinned HTTP/2 unary client could report a timeout after 200 receive attempts even with time and bytes left. Hydra's bounded unary calls derive the attempt limit from the wire byte budget and keep the absolute deadline. In `GrpcReceiveBudget.lean`, a loopback client reads at most 16 bytes at a time. It must recover an uncompressed 4 KiB reply byte for byte after more than 200 reads within an 8 KiB wire budget. A separate call with a 1 KiB budget must fail at the receive limit.

`JobsetRegistryGrpc.lean` receives an uncompressed inventory of 256 entries. It checks the entry count, the final invocation and the 15 MiB total binding size. A separate page of 80 entries exceeds 4 MiB. An oversized inventory and a two-message unary reply must both fail.

## Compare the reference planner and HiGHS

The `scheduler-highs` check uses the pinned HiGHS executable with CPU and memory limits and existing holds. First-fit takes one large request. HiGHS selects two smaller requests, including an evaluator and a realizer, whose full offers pass exact validation. A saturated model produces a checked empty plan. Fixtures also exercise a time-limit report with and without an incumbent, malformed columns, and a solver-declared feasible result that exceeds the snapshot capacity.

A separate two-stage test in `SchedulerHighs.lean` passed with HiGHS 1.16.0. The solver first chooses an evaluation and a build under scratch space and machine slot limits. The fixture then calls HiGHS again with only these requests and synthetic CPU forecasts.

Swapping the available early and late intervals on A and B reverses the placements. Both complete plans must pass validation against the original offers. When only the build fits the forecast, the scheduler keeps the entire first plan. Run `nix build -L --no-link .#checks.x86_64-linux.scheduler-highs` to check both stages directly.

The same `scheduler-highs` check also runs the durable queue against a loopback gRPC planner using the pinned solver. The first solve can choose either worker for a single evaluation. Before returning that answer, the fixture supplies CPU estimates that make only the other worker fit. This forces the comparison to change the placement regardless of how HiGHS breaks ties. SQLite must record the second worker's original operation, claimant and descriptor with one hard slot held. The test uses synthetic charges and stops at the grant.

The durable queue fixture launches `hydra-scheduler reconcile` with {bpref "remote-queue-placement"}[an external planner]. A successful reply selects a different realization worker from the inline policy. An invalid worker in a batch, an extra unary response message, a refused connection, and a peer that stalls during the HTTP/2 handshake all leave the new work ungranted.

The queue recovers the original receipt despite the unavailable plan and charges the same retained hold. A wire fixture varies the actual HTTP/2 headers and trailers around the same protobuf plan. It rejects a wrong media type, missing or duplicate HTTP status, and duplicate content type or success trailers. A non-success gRPC status remains observable, and a parameterized gRPC media type is accepted.

The {bpref "queue-locality-forecast"}[locality check] in `lean-tests/Locality.lean` runs the named SQLite queue with inline planning and with an in-process adapter to pinned HiGHS. Synthetic transfer estimates make the first solver choice more expensive regardless of ties.

A change must preserve the selected worker’s exact grant inputs and hard CPU demand. Missing, duplicate, stale or mismatched estimates, excess CPU demand and a failed second solve must keep the original placement. Competing forecast files must be refused without a grant. This check stops at admission.

## Bound queue reads and recover the next page

The `lean-laws` fixture in `DurableQueue.lean` runs `hydra-scheduler reconcile queue.json --once` against SQLite and a scripted loopback planner. The planner selects one evaluation on B from two requests competing for one slot. A second RPC carries only that evaluation's offers, preserves their slot charges and adds CPU estimates. In the case that moves work to C, the forecast marks seven of eight CPU units as held. Only C fits. A separate case leaves room for B and retains that offer.

The peer receives no second planning request if the forecast is disabled, missing or malformed, an evaluation offer lacks the correct work kind or the comparison request exceeds the configured 1 KiB limit. A missing response message on the second call yields `unavailable`. A valid reply selecting no work yields `declined`. All these cases retain B. If a rival takes the slot during comparison, only the rival receives a grant. Separate local checks retain a valid first plan when comparison throws and reject a first plan for a different snapshot.

The bounded-window case registers a backlog larger than the protobuf payload limit with one request that exceeds that limit by itself. The queue reports and skips that request. It rejects a batch containing an otherwise eligible generation outside the current window and leaves the stored cursor unchanged. Independent `--once` processes advance through different windows after valid empty replies.

A stale cursor write is refused after a full wrap, and changing the configured set of evaluation scopes has its own anchor. A later running queue offers both alternatives for the next generation and retries with the remaining alternative after an exact policy veto. It wraps and admits work from the original window. A delayed-response case spends most of the sweep budget on the first exchange and verifies that a later fallback reply cannot renew the deadline or record a grant.

The same queue fixture increases its window and independently varies the client and server payload limits. A smaller server request limit, a smaller server reply limit, and a smaller client reply limit all refuse the oversized generation without a grant. With a 400,000-byte window and payload limits at both endpoints, the generation obtains its exact original grant.

The {bpref "bounded-registration-pages"}[registration paging] fixture reopens the scheduler in independent processes. It demonstrates rotation through two evaluation scopes and the realization registry, recovery of a pending proposal outside the current page, and observation of later registrations. The fixture's SQLite wrapper rejects the old unbounded read. Under continuous appends, the scheduler previously granted a newer operation after capacity returned.

With an upper bound fixed per pass, it revisits the older deferred operation. This requires append-only histories, successful cursor advances and writers that preserve the bound. The remote case uses a byte budget that can fit only one of two registered offers. It verifies that the numeric prefix is considered first and that a later process resumes at the unsent offer.

A separate instrumented SQLite probe changed the registration file timestamp during an empty scan. The optional {bpref "registration-wake"}[change hint] skipped one delay. With no hint the timed scan still found the work. An unrelated change authorized no grant. The probe controlled the modification time and stopped after three passes.

## Upload and validate a placement snapshot

`PlacementBoundary.lean` imports the placement authority model and the generic request and reply session. The concrete scheduler’s snapshot, plan, validator and placement caller must remain unavailable under those imports. A string-length example accepts the requested string paired with its length and rules out a different string of the same length or an incorrect reply.

In `PlacementUpload.lean` both the {bpref "native-placement-upload"}[uploaded snapshot] and the result exceed the default message size. Over loopback gRPC the driver checks the exact snapshot and complete returned plan, the session limit, a two-message unary request and release. Gaps, changed page replays and a premature or incorrect close must never invoke the planner. Repeating the correct close must recover the result without another planner call.

The fixture also models a lost `Finish` reply using the handler's transitions and explicit times. Receiving and completed sessions expire at the idle limit. A running solve survives that limit, refuses release and returns `UNAVAILABLE` on a repeated `Finish`. Completion starts a new interval. Replaying the retained solver failure refreshes it and a second completion must fail. This check simulates reply loss without disconnecting a client.

Separate checks feed decoded pages to the {bpref "placement-upload-reader"}[result reader]. It must preserve the returned order even when that reverses the reference plan. It must reject changed identifiers, incorrect or noncanonical positions and totals, empty or overflowing pages, a prefix shorter than the declared count, repeated requests and two individually feasible choices that together exceed capacity.

A peer can still declare zero selections when the reference planner chose two. The empty plan validates against the same snapshot. Feasibility alone cannot confirm that the peer returned the planner's complete result. The {bpref "placement-upload-finish"}[Finish check] relates the count to the retained result given delivery of the matching response and faithful decoding. A Release acknowledgement can also encode zero.

To check {bpref "snapshot-validation-equivalence"}[validation] independently of planning, the fixture supplies 2,048 selections in reverse request order. The validator must accept them, then reject an extra held unit, a repeated request under a different offer and changes to the selected kind, machine or charge.

A second loopback server takes 2,048 alternating evaluation and realization requests and one final request with zero charges. Given the held load, {bpref "snapshot-planner-equivalence"}[first fit] must choose the first offer 2,046 times, take one fallback, skip the next request and include the last. A duplicate identifier must produce the same error locally and at the upload client without another planner call.

An independent client generated from the protobuf schema exercised the opt-in scheduler CLI with a 4,722,955-byte logical snapshot. Each message used the default 256 KiB envelope. The service returned 96 exact placements across bounded result pages.

## Admit a proposal against current capacity

A composition scenario obtains two valid proposals over independent native gRPC channels against the same last slot. It durably prepares both, then submits them concurrently to one SQLite reservation authority. One caller reads the exact winning receipt from its settled local journal. The capacity refusal leaves the other call pending with its original arguments, and a lookup at the authority finds no receipt for that call.

The `lean-denotation` fixture also runs a scoped admission loop against SQLite. It seeds an authoritative commit while the caller journal remains pending, then recovers the receipt from a reopened journal. A failed pending inventory read blocks new submissions. After a wake releases capacity, the loop retries the original proposal and preserves its identity and arguments. It also checks that a policy-deferred pending proposal retains its exact arguments and reaches no grant.

The {bpref "durable-queue-admission"}[headless queue] fixture aborts a proposal preparation and then aborts receipt retention both after granting and on recovery. A single pass reports each unavailable observation and exits unsuccessfully. A known committed grant remains visible in the ledger and in the pass output even when receipt retention fails. The next successful pass recovers the original dispatch.

The {bpref "headless-named-capacity-admission"}[named capacity] case runs separate queue processes with different worker placements and one shared I/O limit. Both remote planners observe free capacity before replying. The ledger records one grant and holds its charges while a settlement failure is repaired on restart. The losing process retains the original proposal and can acquire capacity after exact release. The storage fixture also exercises takeover with outstanding predecessor charges and the maximum signed integer quantity.

The {bpref "scheduler-admission-reporting"}[structured report] fixture checks decimal strings for unsigned identities above the signed range. It aborts receipt retention after a grant and verifies that recovery from another scheduler session preserves the exact operation and assignment. An empty proposal is valid. A first plan that reaches local validation and fails gives `invalidPlan`.

A planner that returns an error gives `plannerError`, while an exception from the call gives `plannerUnavailable`. A remote adapter can reject malformed input before it returns a plan. The fixture checks that reports omit protected input and raw failure text. The observer returns after a simulated diagnostic output failure.

## Compare planned costs with live measurements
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

# Comparing worker stores
%%%
tag := "worker-locality-checks"
%%%

Run `nix build -L --no-link .#checks.x86_64-linux.lean-laws` for the {ref "worker-locality-deployment"}[worker locality] checks. `WorkerFootprint.lean` must reject both an omitted byte count and a valid zero replayed for another invocation of the same proposal. To regenerate the protobuf bindings with the pinned `protoc` and a built `protocGenLean4Grpc` plugin, run `bash lean/Hydra/Agent/Grpc/Footprint/regenerate.sh`.

`PhaseAdvice.lean` gives two requests the same four synthetic scores under two different patterns of input sharing. In both cases require the {bpref "placement-transfer-estimate"}[comparison] to move only the second request from A to B. Count each missing path once per destination. The distinct byte total must rise by 896 for a shared input and fall by 128 for separate inputs. This check uses neither Nix nor HTTP.

`WorkerFootprint.lean` runs the worker’s unary handler with its provisioned observer and `WorkerFootprintNix.py` as a scripted `path-info` client. For both a direct daemon and a managed local target, two cache queries discover a derivation and its input before one destination query. Complete destination replies give 128 missing bytes for an empty store, 37 when only the derivation is missing and zero for both registrations.

A missing source input, an omitted target row, a registered derivation without its reference or a size disagreement must give no estimate. Changing only the origin or target in the descriptor must cause no query. The script checks the exact commands. This tests the metadata path without making a claim about live store contents or traffic.

The {bpref "worker-footprint-group"}[group check] gives two derivations of 37 and 41 bytes one shared 91-byte input. Expect 169 bytes when all are absent, 78 when only the derivations are missing and zero with all three registered. Two proposals for the first derivation alone give 128 on an empty target. Mixed profiles must fail before any metadata query. Dispatch must reject a second message or a duplicate key before calling the observer. Reversing the order must invalidate the original reply.

On Linux `WorkerStartup.py` checks footprint configuration before the listener opens. A single daemon destination requires a direct cache on every dynamic scope. Mixed stores, missing claimant, invalid identity and daemon routes under managed execution must fail.

## Test a cold store and shared prerequisites

`WorkerLocality.py` starts from a registered realization intent. It uses two direct named workers with `trustDirectSuccess` on loopback, a signed origin and separate private stores. Both workers lack the derivation. The first also lacks a static builder and the second a small data file. The path counts tie. The live comparison must move the inline planner’s choice to the second worker. Reverse the cached inputs and the first worker must win. With mismatched store identity the comparison must report `unavailable` and retain the first placement.

Before submitting the intent, the inline test probes the first worker with two derivations sharing the missing builder. The two individual estimates must each include the builder. The group must count it once, reject a different store scope and leave the receiving inventory unchanged. The queue decision in this trial concerns one job.

The fixture checks the planning event against the exact grant and resource charge. Restart the scheduler without advice and require the same grant. Both target inventories must match their initial registrations immediately after planning. Verify settlement, output bytes and received paths at the winning worker and check that the other store stays unchanged. The test counts uncompressed NAR bytes of newly registered inputs, excluding the build output. It bypasses browser submission and evaluation.

In the two-job trials the private stores A and B lack either one common input or separate inputs of equal size. Compute missing paths from the origin closures and initial registrations. Require identical per-offer scores across cases. In one run those scores were 2000 and 4160 bytes for job one on A and B, and 2120 and 2000 for job two.

The additive comparison moves job two to B in both cases. The split costs 4000 bytes. Keeping both on A costs 2984 with the shared input missing and 4120 with separate inputs. The test checks the inequalities because path sizes can vary.

With {bpref "worker-locality-accounting"}[`perStore`], require both jobs on A in the shared case and the split in the other. Check four single-root reads and one joint read for the original pair on A. Failing that joint read alone must keep both grants on A even in the separate-input case. A valid veto and a failed observation both give `unavailable`. Check selected operations, descriptors, charges and unchanged target inventories. These trials stop before launch.

## Interpret source and destination verification

In a separate metadata probe with Nix 2.35.6, a two-path closure gave 262736, 480 and 0 missing NAR bytes on empty, partially populated and warm stores. A file in place of the store directory gave no estimate. The HTTP server recorded one cache information request and two path metadata requests. It hosted no archives. These observations concern the probe alone. Measuring network savings requires following the actual imports and verification through dispatch.

A second Nix 2.35.6 probe used a file cache containing only metadata for a 472-byte derivation and a 120-byte input. An empty private store scored 592 even after copying in the input without registering it. A warm store scored zero. A copy with the input file removed but its registration intact still scored zero. Omitting the input metadata at the source gave no estimate.

# Worker admission after controller replacement
%%%
tag := "check-worker-recovery"
%%%

The `lean-laws` fixture `WorkerImports.lean` checks the combined import closure of the worker session, cache, observation and completion proofs, supervised execution, named consumer and generic observation projection. It rejects dependencies on selected Nix, Iets, database, gRPC and protobuf adapters, including private imports. This guard cannot establish physical quiescence. Code that opens SQLite histories imports `Hydra.Agent.Recovery` or `Hydra.Agent.ReservationScope` explicitly.

The `worker-admission` fixture uses a native Lean gRPC worker and SQLite holds. After the first controller dies before receiving its admission reply, a fresh controller uses the same grant and recovers the exact handle. A second fault blocks the start reply after an external child acknowledges launch and writes its PID.

The replacement controller replays the start, and the launch log records one child. While the child waits at its exit gate after stop, join and retirement report busy and a competing allocation is refused. The hold remains after the worker joins the exited child. Retirement releases it.

A separate permission is retired before it starts. Two controllers submit start requests for the same successor in the reused slot and observe one new start and one already-started reply. The fixture checks one successor PID and rejects the old delayed start while the successor is alive. All three scenarios passed in the targeted three-guest run. Admission and retirement records live in one worker process throughout. Worker restart and accounting for builds that outlive a client of an external build service require additional correspondence.

The `worker-recovery` fixture kills a worker supervisor while the original Nix daemon build remains live. A new native gRPC worker on the same SQLite pool refuses binding or starting the consumed permit, and its slot remains charged. It recovers and releases a separate durably retired unused permission. The original output becomes available after the gate opens. Its hold stays charged pending quiescence evidence. A run with the previous worker reproduced premature settlement while the original build still lived.

## Recover a launch or retirement after restart

The `lean-laws` check uses four Lean processes to test {bpref "managed-worker-recovery"}[managed worker recovery] through SQLite. It consumes a permit in one process, requires exact boundary evidence after reopening, and replays the retained confirmation and release. A conflicting identity cannot consume a second grant, evidence for another occurrence cannot release the original hold, and recovering a superseded assignment preserves the replacement's hold.

Three fresh processes exercise the {bpref "scoped-worker-recovery-sweep"}[recovery sweep] without retained handles. The recovery process finds retired and resolved work in its own scope, leaves a current unretired claim untouched, and continues when observing a superseded execution fails. The next process settles that exact execution and does not rediscover released claims. Ordinary, unused, and out-of-scope claims remain outside the managed inventory.

The bounded SQLite fixture advances past a failed boundary observation, settles later entries, then wraps and retries the original entry. Two workers race that retry. Exactly one releases the original hold, and the unretired current grant stays charged.

The launch-journal fixture also gives the status-only pool and the evidence-retaining pool identical grant records in one SQLite file. Activation, consumption, resolution, and release in one pool leave the other pool's authority and hold intact.

## Match worker scope and reject stale replies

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

## Observe a worker through the web gateway

The {bpref "web-native-worker-realization"}[native web dispatch fixture] submits an HTTP trigger, journals a fixed evaluator report, and holds the native worker handshake open without replying. The gateway keeps one reservation charged with no launch claim and rejects a direct-mode replica on the same registry. A worker with the same profile alias and a different prepared derivation refuses the exact descriptor before claiming or building it.

The fixture then exercises the {bpref "movable-native-worker-endpoint"}[address-independent route]. The address-bound registry refuses a port change on its own. A migration with a changed worker name keeps the old policy. A migration against an empty registry creates no scope, and explicit fresh startup can initialize that same empty registry. An exact migration activates the same original grant. A separately initialized ledger with identical grant fields and a distinct scope refuses the gateway's Bind and makes no launch claim.

Replaying the migration preserves both the scope and grant. A proxy discards the Start reply, and a fresh gateway at the worker's actual address recovers the original attempt. The fixture observes one Nix build invocation, the selected bytes, and the historical result on a later gateway. The worker supplies no positive whole-attempt evidence in this scenario, so the slot stays charged. The fixture passed with pinned Lean, SQLite, and Nix.

The {bpref "web-dynamic-worker-realization"}[dynamic native worker fixture] submits successive unrelated derivations through one configured worker scope. Both reports leave the selected output path unknown. It uses actual HTTP, native gRPC, SQLite, and a private Nix store. A proxy cuts the completion response after the guarded result is durable.

The fixture kills the gateway, stops the worker, and deletes the first output. A fresh gateway still reports the exact historical path. The next generation builds different work under the same scope, and the fixture checks the two original grants, learned paths, NAR hashes, and sizes. The worker starts exactly one Nix build per grant.

The {bpref "native-web-retirement-authority"}[native retirement fixture] replaces an assignment in SQLite as the worker transport delivers the original successful output. The earlier gateway submitted that stale proposal. The new gateway rechecks the exact grant and sends only retirement commands when reopening the superseded hold. The injected worker confirms quiescence separately. Settlement then releases the old slot while its successor remains pending and charged. A terminal decision by the successor supplies no original output path.

## Wait for a managed build to settle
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

## Pause and resume competing builds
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

## Reconnect through PostgreSQL after a route change

The `postgres-native-worker-gateway` fixture uses two native gateways, one Iets evaluator, one managed Nix worker, and a fixed PostgreSQL writer. It interrupts the original gateway after the client sends a trigger without reading its reply and PostgreSQL commits the registration. While a real sandboxed build waits at a FIFO, the peer and reopened gateway recover the same receipt.

The fixture requires both gateways to report the same terminal result, one evaluator launch, one Nix build invocation, one grant and launch claim, and release after whole-attempt evidence. The single-guest VM passed with native binaries built incrementally using the pinned Lean toolchain.

The `postgres-routed-worker-gateway` fixture places the primary, its direct standby, and the Hydra processes on three guests. It starts the same native worker action, withholds the route while the standby has received the protected WAL but has yet to apply it, and requires rejection of stale admission on the former writer. After replay and promotion, both gateways recover the original trigger receipt, and the worker completes the original builder with its retained local execution state.

The successor records the terminal result and releases capacity while the former writer still holds its original claim. The fixture also rejects mixed routing configurations and refuses to reopen the routed launch pool through a fixed connection. Both writer scenarios passed with native binaries built incrementally using the pinned Lean toolchain. See {ref "routed-realization-deployment"}[routed gateway and worker configuration].

The routed gateway scenario also ran with a {bpref "postgres-gateway-evaluation"}[shared evaluator quota]. It observed one settled evaluation grant before promotion, recovered that exact grant on the successor, and refused a gateway configured without the bound quota. Both gateways returned the original trigger receipt. The producer log contained one Iets launch.

The `postgres-routed-worker-first-read` VM exercises {bpref "routed-worker-pre-entry-retry"}[recovery before local admission] with binaries built incrementally using the pinned Lean toolchain. The fixture releases the executor while promotion withholds the route and keeps the route pending through its one-minute observation budget.

Systemd restarts the same unit with a new main PID and no second unit submission. While the route is pending, the exact claim stays held and there is no local admission. After publication, the restarted executor reads the original claim and enters a single sandboxed build. The successor settles that occurrence after whole-attempt evidence.

## Check eligibility before submission

In `lean-laws`, `LaunchScope.lean` checks preflight against a private Nix store. Input-addressed work stays in standard mode even if its expected path is missing. A {bpref "managed-nix-floating-selection"}[floating declaration] selects floating mode and preserves `^dev` without inventing a path. An undeclared output fails preflight.

The fixture also offers a derivation to two workers with different system lists. With {bpref "named-realization-eligibility"}[system checks], the compatible second worker gets the exact grant. Losing the metadata observation between planning and submission leaves no fresh proposal or charge. A pending preparation stays pending under incompatible policy. After the authority commits the original grant, recovery retains that charge without asking the resolver again.

In `lean-laws`, `lean-tests/EligibilityReads.py` exercises {bpref "batch-derivation-reads"}[metadata reuse] with sixteen SQLite registrations, two eligible placements each and one free slot. A scripted Nix executable counts one derivation read for the batch and one fresh read for the sole submitted grant. Controls vary the metadata source, store directory, derivation, selected output, declared path and required system. Missing or malformed replies are retried.

A system change before submission defers the first proposal and grants the other worker after replanning. Losing the observation at that boundary leaves no proposal journal entry or grant. A later sweep in the same scheduler observes a changed system. These counts measure calls with small scripted documents. They establish no speedup or worker execution.

## Recover a floating result and its retention root

`ManagedNixResult.lean` replays synthetic terminal records without launching a builder. A floating selection recovers only the realized `dev` path. The result interpreter accepts a matching prior path and rejects a contradictory one or an evaluator report that omits `dev`.

Replay rejects a backfilled expected path, a changed selection, a missing declaration, a sibling alone, a null result path or an invented output. Protected replay requires `protectedOutput` set to true. Legacy replay requires the field to be absent. An explicit false value satisfies neither mode and leaves quiescence observable.

`ManagedNixHandover.lean` runs the build helper against a private Nix store. A test launcher replaces the guest's store and isolation options while preserving the link arguments. Collection removes the unprotected floating `dev` result. Rebuilding with a provisional root must preserve it through collection before the first root check.

A different execution boundary, output name or target cannot substitute for the original. After installing a registry root and retiring the provisional link twice, collection must leave the same two-path closure. Releasing the registry root makes the result collectible again.

A local comparison held the `38786519` executor fixed and alternated the full worker and the companion helper under a scripted manager with a substitute Nix command. After two warmup pairs, the companion reached the command marker sooner in 34 of 40 pairs. The median paired difference was about 38 ms. The interval includes executor startup. It cannot explain the earlier guest dispatch delay or predict real build times. In a separate failure control, a missing helper produced no join evidence and retry could not launch again.

The `lean-laws` replay case checks the production adapter against a retained terminal record. A changed origin store, a report for another derivation or output, and a malformed result each block logical success while preserving the exact whole-action observation. A result mixing success and failure fields supplies neither classification. A malformed terminal record or a record copied from another authority supplies neither the result nor the whole-action observation.

## Start a remote worker with a fresh permission

The two-guest `realization-worker-grpc` fixture runs the packaged worker and a separate Nix gRPC origin. The caller drives native worker control against a held SQLite dispatch. The worker downloads the signed derivation closure, builds the named output through its local daemon, and checks the artifact and dependency bytes.

A replay returns the recorded decision. The fixture checks that the output stays absent at the origin and that the slot remains charged without a whole-attempt quiescence observation. Generated output lookup and recovery of an already-launched build after worker restart require separate checks.

The standalone dynamic-worker fixture grants two fresh derivations through one provisioned scope using native gRPC, a pinned private Nix store, and durable SQLite claims. The second derivation is instantiated after the first build and the worker configuration is unchanged. Its grant carries no expected path, and the fixture reads the exact path and bytes returned by realization. An ineligible system leaves its launch permission unused. A replacement that commits during preflight also prevents the older dispatch from consuming its permit.
