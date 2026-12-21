import VersoManual
import VersoBlueprint

open Verso.Genre Manual
open Informal

#doc (Manual) "Distributed evaluation and execution backends" =>
%%%
tag := "distribution-study"
%%%

The Lean adapters, standalone packages and upstream comparisons cover different parts of a request. Each result applies to the named component. Shared obligations appear in the {ref "design-review"}[design review].

# Can a worker build before every shard answers?

## Hydra with pinned Iets

An accepted {bpref "job-membership"}[positive report] can support admission before seal. Absence requires {bpref "absence-requires-coverage"}[coverage]. The `evaluation-shards` and `sharded-jobset-gateway` {ref "verification"}[fixtures] exercise the {bpref "evaluation-shard-session"}[shard exchange] and {bpref "sqlite-static-shard-recovery"}[durable frontier].

`iets eval-jobs --chunks M --chunk N --chunk-depth D` assigns names by depth-`D` prefix, shorter leaves by full name. Reports retain full names. Workers can repeat navigation above the boundary. Each host needs a usable snapshot and derivation registration. [Iets options](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md#L586-L625) · [Chunk admission](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/mod.rs#L290-L320)

The {bpref "durable-shard-runtime-refinement"}[general correspondence] requires scope, attempt and origin store consistent with one effective evaluation context. Successful exits leave three gaps.

:::table +header
* * Check
  * Failure despite local success
* * Effective inputs
  * Different relative argument files produced a pair impossible in either whole evaluation with identical sources and arguments. Flake inputs, settings and IFD also matter.
* * Error coverage
  * Another shard’s ancestor failure can leave a local descendant undecided.
* * Aggregates
  * Iets resolves [constituents](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md#L604-L619) per chunk. A cross-chunk member can appear absent.
:::

## Alternatives for discovering work

* *Gradient.* The primary [publishes a snapshot](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/backend/gradient-worker/src/executor/eval_split.rs#L253-L303). Companions [claim scopes](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/backend/gradient-db/src/eval_shards.rs#L23-L125) durably and may add deferred subtrees at settlement. The [planner](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/backend/gradient-scheduler/src/eval_split/create.rs#L58-L152) predicts makespan from subtree history, startup, transfer and memory. The [VM comparison](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/nix/tests/gradient/cluster/test.py#L160-L192) checks entry-point sets with one worker. Retry exhaustion can empty the queue with unanswered queries.
* *Gradient transfer.* Its [Rust evaluator](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/backend/gradient-eval/Cargo.toml#L5-L34) needs patched Nix hooks. The [staging batches](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/backend/gradient-worker/src/executor/eval.rs#L454-L501) prune known closures and [resumable transfers](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/docs/src/contributors/proto/transfer.md#L12-L81) reuse segments. Receiving-store acceptance and retention still need evidence.
* *Evix.* Evix [dispatches attribute paths](https://github.com/manic-systems/evix/blob/262b03694ebca8f840f602ff589da3ef91ed43da/crates/evix/src/async_master.rs#L295-L379), queues discovered children and transmits locked flake information and result paths. Derivations need a store handoff. A [lost worker’s in-flight path](https://github.com/manic-systems/evix/blob/262b03694ebca8f840f602ff589da3ef91ed43da/crates/evix/src/async_master.rs#L435-L449) can become a nonfatal attribute error without inspection.

# Which measurements can change placement?

## Advice in Hydra

Lean {bpref "durable-queue-admission"}[decision reports] bind proposals and retained grants to operations. {bpref "queue-recording-forecast"}[Phase advice] can relocate baseline work. {bpref "worker-locality-roster-execution"}[Locality] requires the joint footprint per store, beyond Rust Hydra’s aggregate transfer gauges. {bpref "queue-recording-forecast"}[Paired samples] compare a common decision point with execution identity, scope and resolution. Comparable fleet-wide collection remains open.

## What the source data measures

:::table +header
* * Source
  * Observation
  * Limit
* * [Iets](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md#L648-L681)
  * Optional elapsed time and arena allocation per attribute
  * Includes waits. The first attribute forcing shared work bears its cost.
* * Tribuchet
  * [runnable count](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/sample.rs#L29-L101) includes CPU waiters. Cumulative CPU measures execution.
  * Archived zero can mean no runnable threads or no samples. Sampled `memory.current` can miss peaks.
* * Pinned Tribuchet integration branch
  * [records](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record.rs#L61-L84) a [phase sequence](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/profile.rs#L1-L179) and uses [scalar placement history](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/DESIGN.md#L405-L442)
  * A [source digest](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/sources.rs#L28-L71) from the first matching deriver predicts cost without identifying an evaluation.
* * Tribuchet dependencies
  * [Observed successors](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/placement/follows.rs#L1-L65) rank offers.
  * Prerequisites can be incomplete.
* * Evanix
  * HiGHS selects under an [additive budget](https://github.com/sinanmohd/evanix/blob/8a3d50b5cc7c30b5096786fdfc8d2d98a0699845/src/solver_highs.c#L65-L169), counting shared prerequisites once.
  * Its bounded [pipeline](https://github.com/sinanmohd/evanix/blob/8a3d50b5cc7c30b5096786fdfc8d2d98a0699845/src/evanix.c#L364-L381) waits for evaluation. Equal durations can hide different simultaneous CPU demands.
:::

Process-tree measurements include delegated builds or daemons only within scope. Streaming use of Evanix would require independent graph and budget validation per finite snapshot.

## Pausing a local build

Hydra’s opt-in {ref "cpu-arbitration-deployment"}[Linux adapter] builds the pinned Tribuchet [policy](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/policy.rs#L1-L66) and tests unchanged. It extracts MIT-licensed memory, thread-state and moving-average code. Two registered leaf cgroups supply samples. An independent watchdog controls pauses without a Tribuchet daemon.

Sustained runnable demand can authorize a pause even without full CPU use by the leader. Followers retain memory. The [headroom samples](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/memory.rs#L1-L112) can miss pressure. The {bpref "cpu-arbitration-refinement"}[adapter obligation] requires independent resumption and continued reservation until whole-attempt evidence permits release.

# What reaches the destination store?

## Verified transfer in Hydra

:::table +header
* * Scope
  * Arrangement
  * Observation
* * `stock-nix-distribution` {ref "verification"}[fixture]
  * Three guests run packaged gateway, evaluator and managed worker. Operator-staged signed HTTP cache, fixed PostgreSQL writer and native Lean control.
  * Worker succeeds. Another store rejects the input-addressed result until it trusts the worker’s signature.
* * Isolated stock Nix
  * Content-addressed derivation and source via HTTP cache, plugins disabled
  * References agree across stores. Cache and destination derivation documents match. Truncated source NAR prevents derivation registration.
* * {bpref "nix-cited-publication-bridge"}[verified replica adapter]
  * Isolated host stores, origin witness in test process, original attributed report replayed after origin shutdown
  * Replica and worker reject corrupted dependency bytes. A healthy replica enables realization of the selected output.
:::

Workers with local daemons can read authorized sources without plugins. Deployment must preserve the prior witness and usable replicas. The {bpref "named-sender-delivery"}[receiving exchange] and {bpref "retained-selection-transfer"}[condition for combining outputs] require one receiving observation. Later use needs {bpref "store-retention-versus-closure"}[retention evidence] surviving covered failures.

## Whole NARs in Rust Hydra

1. *Control.* The builder opens a [bidirectional gRPC tunnel](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto) to the runner, checks version and store directory, registers and reports measurements. The runner [resolves build inputs](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step_info.rs#L55-L118) and sends execution UUID, derivation path, `BasicDerivation` and limits.
2. *Staging.* The [worker](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs) roots `FetchRequisites` prerequisites, checks local validity and substitution, requests missing paths via `FetchPaths` and builds through a [local daemon](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/daemon-client-utils/src/lib.rs#L15-L51). It pins outputs before releasing the build connection.
3. *Return.* The [runner](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/server/grpc.rs) prunes direct transfers with `HasPath`. `BuildResult` carries remaining NARs. `CompleteBuild` reports outcome separately. For HTTP object uploads the controller checks attempt authority, issues URLs and finalizes signed cache metadata.

Reusing Rust `daemon-client-utils` and `store-transfer` in Lean requires additional controls.

* *Bounds.* The [codec](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/store-transfer/src/export.rs) streams zstd NARs in metadata order. Either header or prerequisite reply can exceed the [50 MiB message limit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/server/grpc.rs) before payload. Bound manifest bytes and outstanding frames. Apply export backpressure.
* *Trust.* A [trusted daemon client](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/builder-module.nix) requests [import](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/store-transfer/src/import.rs) without signature checks. Beyond paths and counts, the {bpref "nix-cited-publication-bridge"}[verified transfer contract] needs complete framing and independent destination checks of addresses, NAR identities and references.
* *Retry.* The [pinned Lean gRPC handlers](https://github.com/RileyBetts/lean-grpc/blob/2e7712ae2f43a26a03790b573e2d788616cef655/Grpc/Server.lean) buffer streams in arrays. A proposed direct adapter could persist closure and offset across bounded calls. Slow receivers test buffering limits.

## Reusing chunks across revisions

Tribuchet separates [control and bulk connections](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/proto/tribuchet.proto#L5-L95). The [sender](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/chunker.rs#L1-L176) supplies an [ordered manifest](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/proto/tribuchet.proto#L116-L156). The receiver requests missing hashes, decompresses and verifies plaintext chunks, then reconstructs the NAR for daemon import. [Pack guards](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/chunkstore.rs#L62-L93) protect active chunks. [Pending frames](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/chunkio.rs#L20-L93) have bounds independent of HTTP/2.

Standalone `hydra-nar-transfer` extracts the MIT-licensed NAR serializer and file-body FastCDC chunker. Ordered entries bind bounded plaintext lengths to BLAKE3 identities.

* `need` reports missing or invalid cached frames.
* `restore` verifies frames and checks an independent SHA-256 digest and byte count before publication.
* *Nix fixture.* Bytes match `nix-store --dump` for a large file, executable and symlink. Renaming reuses body chunks. Missing, corrupt or reordered data and wrong whole identity prevent publication.

The caller transports frames. The {bpref "nix-exact-publication-selection"}[store authority] supplies registration, trust and closure observations.

On x86-64 Linux, `nix build --no-link .#checks.x86_64-linux.tribuchet-transfer` compares two producers with one Hydra receiver. The second producer uses the pinned Tribuchet serializer and chunker in Hydra’s `pack` command. Both use Hydra’s manifest and locked dependencies. Each starts with an empty receiver cache. A copy process exits after one frame and half the next. Fresh receiver processes reject incomplete, missing and substituted frames and a wrong whole digest. After repair and removal of the sender’s frames, both restores and their replays matched all 1,049,080 bytes of the independent Nix dump. The check allows different chunk boundaries. It covers local file transfer only. Daemon import, worker execution and report acknowledgement require separate tests.

On Linux, point `nix run .#tribuchet-transfer-benchmark -- ../tribuchet` at a local Tribuchet clone containing the four commits in `benchmarks/tribuchet-transfer/run.py`. The flake pins the serializer, chunker and cache. After caching the original tree, the benchmark compares new frames with the whole changed archive. Both columns count bytes at zstd level 3. Both reconstructions matched `nix-store --dump`.

:::table +header
* * Change
  * New frames
  * Whole NAR
* * Adjacent revision
  * 27,589
  * 791,135
* * Larger tree change
  * 915,740
  * 791,135
:::

Shifting a large file reduced payload but increased CPU time. The [payload benchmark](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/netbench/src/bench.rs#L26-L57) excludes latency, framing and daemon import. A transport comparison needs a [shaped link](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/netbench/src/ns.rs#L65-L117), controlled initial stores, [separate intervals](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/netbench/src/bench.rs#L441-L501) for cold and warm runs, bytes, buffering and destination acceptance for one closure. Evict a required chunk during interruption and require refetch before import.

# Who owns a build after disconnect?

## The release decision in Hydra

On [tunnel loss](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/main.rs#L51-L57), Rust Hydra’s builder asks each active [Tokio task](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L75-L85) to abort. The queue runner [marks interrupted steps aborted](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L593-L608) for retry. The Lean {bpref "worker-control-session"}[worker session] separates results from drainage. Release on the {bpref "managed-worker-recovery"}[managed path] requires a durable grant-to-occurrence link and evidence excluding surviving processes and delayed starts.

* *Tribuchet.* The [Trace generator](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/semantics/property.rs#L13-L69) covers disconnects, replay, contradictory replies and hub restart. A pure model takes placement and recovery choices as inputs. The [Runtime mirror](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/shadow.rs#L1-L8) logs reply discrepancies but omits some connection observations.
* *Hydra.* `lean-tests/control/SQLiteProposalRetirement.lean` tests all six orders of two submissions and a retirement, keeping all replies or dropping one of the three. After each step it reopens the ledger and compares dispatch, capacity and retained proposals with the {bpref "bounded-prepared-grant-progress"}[reservation and retirement model]. Hiding committed retirement breaks agreement.

## Tribuchet as an alternative executor

The pinned [external-builder comparison](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/DESIGN.md#L43-L153) uses hub assignment, versioned Nix JSON and [staged files](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/DESIGN.md#L43-L70) for structured attributes. Version 2 separates output roots for concurrent builds sharing a scratch name. The initiating daemon computes [final paths](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/DESIGN.md#L17-L37), rewrites self-references and registers outputs. Adapter checks must cover both versions and concurrent name reuse.

The [UID agent](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/sandbox-proto/proto/agent.proto#L1-L32) can survive hub disconnect. Returning workers check agent and build identities before [adoption](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/resume.rs#L60-L166). A [delivery acknowledgement](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/resume/delivery/claim.rs#L19-L65) checks which delivery is current.

* *Local probe.* Only the pinned agent subcommand ran under unprivileged systemd with generated protobuf messages. After discarding the `Start` reply, `Status` and `Adopt` recovered the live occurrence. A duplicate start failed while held. After `Cleanup` the same request launched again in another scratch directory. Production confinement remains separate. [Agent dispatch and launch](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent.rs#L248-L388)
* *Retirement.* The [agent state](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent.rs#L95-L130) is volatile. [Cleanup](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent.rs#L417-L435) forgets occurrences. [Linux cleanup](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent/linux.rs#L324-L347) logs cgroup or scratch removal errors. Hydra needs launch and retirement arbitration at one resource, drainage evidence and a retained tombstone. Test delayed launch, agent restart and cleanup failure.

## Recovering one child result

On x86-64 Linux, `nix build --no-link .#checks.x86_64-linux.tribuchet-execution` runs the same native child under two launchers. The child appends its attempt token and PID once and exits with status 17. Each launcher checks the PID against the child it started.

* *Held agent result.* The check compiles the pinned [plain launch and environment rewrite](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent.rs#L442-L476), [adoption handler](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent.rs#L368-L388) and [exit notification](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent.rs#L528-L535). The first notification hit a closed Unix socket. A different build ID failed. Two adoptions with the original ID returned the same PID, scratch directory and exit status with one effect.
* *Retained Hydra result.* The executor joined the child, retained its result with `Boundary.runRetaining` and exited before replying. A fresh process reopened the directory. A changed descriptor at the same occurrence recovered nothing. Two exact reads recovered the original result. Both repeat launch attempts were refused and the log still held one effect.

The Rust fixture supplies registration, joining and socket framing, with a stub for confinement. Clearing its in-memory slot made adoption fail. Calling plain launch again repeated the effect. This control models slot loss. It leaves the full agent’s start and cleanup protocol, process restart, sandbox, delegated work and storage failure outside the comparison.

## Reporting after adoption

On x86-64 Linux, `nix build --no-link .#checks.x86_64-linux.tribuchet-reporting` runs Tribuchet’s pinned [claim function](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/resume/delivery/claim.rs#L77-L85) on a held result. A single-threaded wrapper projects the adoption updates, request gate and acknowledgement eligibility test onto a small record with numbered sessions. The fixture maps a canonical decimal key pair to a Hydra request and generation, and the run’s epoch and sequence to its claimant and assignment.

The Lean receiver committed the exact success reference through SQLite and exited before replying. A new adoption changed the session and build ID. A stale request and a duplicate claim produced no delivery. Fresh receiver processes found a different generation unknown, a different claimant or assignment stale and changed bytes conflicting. Only the original run and bytes recovered the committed result.

The acknowledgement tests the key and current build ID. An old acknowledgement failed after rotation and became eligible again when the fixture reused that ID. A caller must preserve the binding to the run and result. This check leaves concurrent adoption, worker restart, wire delivery, result cleanup and durable hub recording open.

## Reusable local protocol and logs

The [MIT-licensed](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/LICENSE) [sandbox-proto library](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/sandbox-proto/Cargo.toml) generates protobuf types from `agent.proto`. Its [Unix-socket framing](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/sandbox-proto/src/framing.rs#L1-L24) passes host-local descriptors for staged inputs, logs and sometimes a freeze handle. Remote readers need transfer contracts.

On Linux, `nix build --no-link --print-out-paths .#tribuchet-agent-protocol` runs the pinned `sandbox-proto` library tests. The standalone flake check builds the same package. `share/tribuchet-agent` contains the schema, generated descriptor set for bindings and upstream license.

Tribuchet advances a [persisted log offset](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/logtail.rs#L30-L99) on enqueue. A disconnect can strand the reader behind that offset and the [hub bounds replay](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/state/replay.rs#L182-L219). Recoverable logs need execution identity, acknowledged prefix, missing-range retrieval and explicit expiry or truncation independent of result retention.
