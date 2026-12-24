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

## Hydra with Iets

An accepted {bpref "job-membership"}[positive report] can support admission before seal. Absence requires {bpref "absence-requires-coverage"}[coverage]. The `evaluation-shards` and `sharded-jobset-gateway` {ref "verification"}[fixtures] exercise the {bpref "evaluation-shard-session"}[shard exchange] and {bpref "sqlite-static-shard-recovery"}[durable frontier].

`iets eval-jobs --chunks M --chunk N --chunk-depth D` assigns names by depth-`D` prefix, shorter leaves by full name. Reports retain full names. Workers can repeat navigation above the boundary. Each host needs a usable snapshot and derivation registration. See `docs/reference/commands.md` and `src/jobs/mod.rs` in [numtide/iets](https://github.com/numtide/iets).

The {bpref "durable-shard-runtime-refinement"}[general correspondence] requires scope, attempt and origin store consistent with one effective evaluation context. Successful exits leave three gaps.

:::table +header
* * Check
  * Failure despite local success
* * Effective inputs
  * Different relative argument files produced a pair impossible in either whole evaluation with identical sources and arguments. Flake inputs, settings and IFD also matter.
* * Error coverage
  * Another shard’s ancestor failure can leave a local descendant undecided.
* * Aggregates
  * Iets resolves constituents (`docs/reference/commands.md`) per chunk. A cross-chunk member can appear absent.
:::

## Alternatives for discovering work

* *Gradient.* The primary publishes a snapshot (`backend/gradient-worker/src/executor/eval_split.rs`). Companions claim scopes durably (`backend/gradient-db/src/eval_shards.rs`) and may add deferred subtrees at settlement. The planner (`backend/gradient-scheduler/src/eval_split/create.rs`) predicts makespan from subtree history, startup, transfer and memory. The VM comparison (`nix/tests/gradient/cluster/test.py`) checks entry-point sets with one worker. Retry exhaustion can empty the queue with unanswered queries. See [wavelens/gradient](https://github.com/wavelens/gradient).
* *Gradient transfer.* Its Rust evaluator (`backend/gradient-eval/Cargo.toml`) needs patched Nix hooks. Staging batches (`backend/gradient-worker/src/executor/eval.rs`) prune known closures and resumable transfers (`docs/src/contributors/proto/transfer.md`) reuse segments. Receiving-store acceptance and retention still need evidence.
* *Evix.* Evix dispatches attribute paths (`crates/evix/src/async_master.rs` in [manic-systems/evix](https://github.com/manic-systems/evix)), queues discovered children and transmits locked flake information and result paths. Derivations need a store handoff. A lost worker’s in-flight path can become a nonfatal attribute error without inspection.

# Which measurements can change placement?

## Advice in Hydra

Lean {bpref "durable-queue-admission"}[decision reports] bind proposals and retained grants to operations. {bpref "queue-recording-forecast"}[Phase advice] can relocate baseline work. {bpref "worker-locality-roster-execution"}[Locality] requires the joint footprint per store, beyond Rust Hydra’s aggregate transfer gauges. {bpref "queue-recording-forecast"}[Paired samples] compare a common decision point with execution identity, scope and resolution. Comparable fleet-wide collection remains open.

## What the source data measures

:::table +header
* * Source
  * Observation
  * Limit
* * [Iets](https://github.com/numtide/iets) (`docs/reference/commands.md`)
  * Optional elapsed time and arena allocation per attribute
  * Includes waits. The first attribute forcing shared work bears its cost.
* * Tribuchet
  * The runnable count (`crates/tribuchet/src/worker/arbiter/sample.rs` in [connorbaker/tribuchet](https://github.com/connorbaker/tribuchet)) includes CPU waiters. Cumulative CPU measures execution.
  * Archived zero can mean no runnable threads or no samples. Sampled `memory.current` can miss peaks.
* * Tribuchet integration branch
  * Records a phase sequence (`crates/tribuchet/src/hub/record.rs`, `crates/tribuchet/src/worker/arbiter/profile.rs`) and uses scalar placement history (`DESIGN.md`).
  * A source digest (`crates/tribuchet/src/hub/sources.rs`) from the first matching deriver predicts cost without identifying an evaluation.
* * Tribuchet dependencies
  * Observed successors (`crates/tribuchet/src/hub/placement/follows.rs`) rank offers.
  * Prerequisites can be incomplete.
* * Evanix
  * HiGHS selects under an additive budget (`src/solver_highs.c` in [sinanmohd/evanix](https://github.com/sinanmohd/evanix)), counting shared prerequisites once.
  * Its bounded pipeline (`src/evanix.c`) waits for evaluation. Equal durations can hide different simultaneous CPU demands.
:::

Process-tree measurements include delegated builds or daemons only within scope. Streaming use of Evanix would require independent graph and budget validation per finite snapshot.

## Pausing a local build

Hydra’s opt-in {ref "cpu-arbitration-deployment"}[Linux adapter] builds the Tribuchet policy (`crates/tribuchet/src/worker/arbiter/policy.rs` in [connorbaker/tribuchet](https://github.com/connorbaker/tribuchet)) and tests unchanged. It extracts MIT-licensed memory, thread-state and moving-average code. Two registered leaf cgroups supply samples. An independent watchdog controls pauses without a Tribuchet daemon.

Sustained runnable demand can authorize a pause even without full CPU use by the leader. Followers retain memory. The headroom samples (`crates/tribuchet/src/worker/arbiter/memory.rs`) can miss pressure. The {bpref "cpu-arbitration-refinement"}[adapter refinement] requires independent resumption and continued reservation until whole-attempt evidence permits release.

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

1. *Control.* The builder opens a bidirectional gRPC tunnel (`subprojects/proto/v1/streaming.proto` in [NixOS/hydra](https://github.com/NixOS/hydra)) to the runner, checks version and store directory, registers and reports measurements. The runner resolves build inputs (`subprojects/hydra-queue-runner/src/state/step_info.rs`) and sends execution UUID, derivation path, `BasicDerivation` and limits.
2. *Staging.* The worker (`subprojects/hydra-builder/src/state.rs`) roots `FetchRequisites` prerequisites, checks local validity and substitution, requests missing paths via `FetchPaths` and builds through a local daemon (`subprojects/crates/daemon-client-utils/src/lib.rs`). It pins outputs before releasing the build connection.
3. *Return.* The runner (`subprojects/hydra-queue-runner/src/server/grpc.rs`) prunes direct transfers with `HasPath`. `BuildResult` carries remaining NARs. `CompleteBuild` reports outcome separately. For HTTP object uploads the controller checks attempt authority, issues URLs and finalizes signed cache metadata.

Reusing Rust `daemon-client-utils` and `store-transfer` in Lean requires additional controls.

* *Bounds.* The codec (`subprojects/crates/store-transfer/src/export.rs`) streams zstd NARs in metadata order. Either header or prerequisite reply can exceed the 50 MiB message limit (`subprojects/hydra-queue-runner/src/server/grpc.rs`) before payload. Bound manifest bytes and outstanding frames. Apply export backpressure.
* *Trust.* A trusted daemon client (`nixos-modules/builder-module.nix`) requests import (`subprojects/crates/store-transfer/src/import.rs`) without signature checks. Beyond paths and counts, the {bpref "nix-cited-publication-bridge"}[verified transfer contract] needs complete framing and independent destination checks of addresses, NAR identities and references.
* *Retry.* The [Lean gRPC](https://github.com/RileyBetts/lean-grpc) handlers (`Grpc/Server.lean`) buffer streams in arrays. A proposed direct adapter could persist closure and offset across bounded calls. Slow receivers test buffering limits.

## Reusing chunks across revisions

Tribuchet separates control and bulk connections (`crates/tribuchet/proto/tribuchet.proto` in [connorbaker/tribuchet](https://github.com/connorbaker/tribuchet)). The sender (`crates/tribuchet/src/chunker.rs`) supplies an ordered manifest. The receiver requests missing hashes, decompresses and verifies plaintext chunks, then reconstructs the NAR for daemon import. Pack guards (`crates/tribuchet/src/chunkstore.rs`) protect active chunks. Pending frames (`crates/tribuchet/src/chunkio.rs`) have bounds independent of HTTP/2.

Standalone `hydra-nar-transfer` extracts the MIT-licensed NAR serializer and file-body FastCDC chunker. Ordered entries bind bounded plaintext lengths to BLAKE3 identities.

* `need` reports missing or invalid cached frames.
* `restore` verifies frames and checks an independent SHA-256 digest and byte count before publication.
* *Nix fixture.* Bytes match `nix-store --dump` for a large file, executable and symlink. Renaming reuses body chunks. Missing, corrupt or reordered data and wrong whole identity prevent publication.

The caller transports frames. The {bpref "nix-exact-publication-selection"}[store authority] supplies registration, trust and closure observations.

On x86-64 Linux, `nix build --no-link .#checks.x86_64-linux.tribuchet-transfer` compares two producers with one Hydra receiver. The second producer uses the Tribuchet serializer and chunker in Hydra’s `pack` command. Both use Hydra’s manifest and locked dependencies. Each starts with an empty receiver cache. A copy process exits after one frame and half the next. Fresh receiver processes reject incomplete, missing and substituted frames and a wrong whole digest. After repair and removal of the sender’s frames, both restores and their replays matched all 1,049,080 bytes of the independent Nix dump. The check allows different chunk boundaries. It covers local file transfer only. Daemon import, worker execution and report acknowledgement require separate tests.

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

Shifting a large file reduced payload but increased CPU time. The payload benchmark (`crates/netbench/src/bench.rs`) excludes latency, framing and daemon import. A transport comparison needs a shaped link (`crates/netbench/src/ns.rs`), controlled initial stores, separate intervals (`crates/netbench/src/bench.rs`) for cold and warm runs, bytes, buffering and destination acceptance for one closure. Evict a required chunk during interruption and require refetch before import.

# Who owns a build after disconnect?

## The release decision in Hydra

On tunnel loss (`subprojects/hydra-builder/src/main.rs`), Rust Hydra’s builder asks each active Tokio task (`subprojects/hydra-builder/src/state.rs`) to abort. The queue runner marks interrupted steps aborted (`subprojects/hydra-queue-runner/src/state/mod.rs`) for retry. The Lean {bpref "worker-control-session"}[worker session] separates results from drainage. Release on the {bpref "managed-worker-recovery"}[managed path] requires a durable grant-to-occurrence link and evidence excluding surviving processes and delayed starts.

* *Tribuchet.* The trace generator (`crates/tribuchet/src/hub/semantics/property.rs`) covers disconnects, replay, contradictory replies and hub restart. A pure model takes placement and recovery choices as inputs. The runtime mirror (`crates/tribuchet/src/hub/shadow.rs`) logs reply discrepancies but omits some connection observations.
* *Hydra.* `lean-tests/control/SQLiteProposalRetirement.lean` tests all six orders of two submissions and a retirement, keeping all replies or dropping one of the three. After each step it reopens the ledger and compares dispatch, capacity and retained proposals with the {bpref "bounded-prepared-grant-progress"}[reservation and retirement model]. Hiding committed retirement breaks agreement.

## Tribuchet as an alternative executor

The external-builder comparison (`DESIGN.md` in [connorbaker/tribuchet](https://github.com/connorbaker/tribuchet)) uses hub assignment, versioned Nix JSON and staged files for structured attributes. Version 2 separates output roots for concurrent builds sharing a scratch name. The initiating daemon computes final paths, rewrites self-references and registers outputs. Adapter checks must cover both versions and concurrent name reuse.

The UID agent (`crates/sandbox-proto/proto/agent.proto`) can survive hub disconnect. Returning workers check agent and build identities before adoption (`crates/tribuchet/src/worker/resume.rs`). A delivery acknowledgement (`crates/tribuchet/src/worker/resume/delivery/claim.rs`) checks which delivery is current.

* *Local probe.* Only the agent subcommand ran under unprivileged systemd with generated protobuf messages. After discarding the `Start` reply, `Status` and `Adopt` recovered the live occurrence. A duplicate start failed while held. After `Cleanup` the same request launched again in another scratch directory. Production confinement remains separate (`crates/tribuchet/src/worker/agent.rs`).
* *Retirement.* The agent state (`crates/tribuchet/src/worker/agent.rs`) is volatile. Cleanup forgets occurrences. Linux cleanup (`crates/tribuchet/src/worker/agent/linux.rs`) logs cgroup or scratch removal errors. Hydra needs launch and retirement arbitration at one resource, drainage evidence and a retained tombstone. Test delayed launch, agent restart and cleanup failure.

## Recovering one child result

On x86-64 Linux, `nix build --no-link .#checks.x86_64-linux.tribuchet-execution` runs the same native child under two launchers. The child appends its attempt token and PID once and exits with status 17. Each launcher checks the PID against the child it started.

* *Held agent lifecycle.* The check compiles the plain launch and environment rewrite, `kill_sweep`, adoption, kill, finish, cleanup, and exit notification functions from `crates/tribuchet/src/worker/agent.rs` in [connorbaker/tribuchet](https://github.com/connorbaker/tribuchet). It verifies `TMPDIR` prefix rewriting without altering unrelated values. The first notification hit a closed Unix socket. Unknown build IDs failed across adopt, kill, finish and cleanup. Two adoptions with the original ID returned the same PID, scratch directory and exit status with one effect. Finish ran the sweep and recorded outputs while leaving the build adoptable. Cleanup removed the in-memory slot. Separately, killing a live child sent `SIGKILL` to its process group while keeping the build adoptable so its exit notice (`137`) could still be re-adopted before cleanup cleared the slot.
* *Retained Hydra result.* The executor joined the child, retained its result with `Boundary.runRetaining` and exited before replying. A fresh process reopened the directory. A changed descriptor at the same occurrence recovered nothing. Two exact reads recovered the original result. Both repeat launch attempts were refused and the log still held one effect.

The Rust fixture supplies registration, joining and socket framing, with stubs for confinement and uid-wide sweeping. After `handle_cleanup` cleared the slot, a second cleanup returned unknown and calling plain launch again repeated the effect because no tombstone is retained. This leaves `handle_start`, `dispatch`, `serve`, full sandboxing, process restart, delegated work and storage failure outside the comparison.

## Reporting after adoption

On x86-64 Linux, `nix build --no-link .#checks.x86_64-linux.tribuchet-reporting` compiles `ack_delivery`, `claim` and `try_deliver` from `crates/tribuchet/src/worker/resume/delivery/claim.rs` together with `resumable_keys`, `held_runs`, `adopt_assignment` and `remove_build_dir` from `crates/tribuchet/src/worker.rs` in [connorbaker/tribuchet](https://github.com/connorbaker/tribuchet). A single-threaded wrapper projects `WorkerCtx` onto numbered session senders and a local state directory. The fixture maps a canonical decimal key pair to a Hydra request and generation, and the run’s epoch and sequence to its claimant and assignment.

The Lean receiver committed the exact success reference through SQLite and exited before replying. Unasked delivery and stale session numbers produced no delivery. `adopt_assignment` rotated the session and build ID and stopped the previous log tailer. A duplicate claim within the same adoption produced no second delivery. Fresh receiver processes found a different generation unknown, a different claimant or assignment stale, changed bytes conflicting and a non-canonical key alias rejected. Only the original run and bytes recovered the committed result.

Additional in-memory checks exercise mid-flight re-adoption across `try_deliver` without dropping the single-flight guard, rejection of cancelled finished builds by `adopt_assignment`, `resumable_keys` and `held_runs`, voiding of pending cancels versus unvoided live cancels with wait notifications, and deferred entry removal in `ack_delivery` when a delivery or chunk reader is still active (after `state.json` is removed first).

The acknowledgement tests the key and current build ID. An old acknowledgement failed after rotation while keeping `state.json` and the entry intact. When the fixture reused that old build ID via `adopt_assignment`, the old acknowledgement became eligible and `ack_delivery` deleted the entry, `state.json` and build directory. A caller must preserve the binding to the run and result. This check leaves concurrent threads, worker restart, wire delivery and durable hub recording open.

## Reusable local protocol and logs

The MIT-licensed (`LICENSE`) `sandbox-proto` library (`crates/sandbox-proto/Cargo.toml` in [connorbaker/tribuchet](https://github.com/connorbaker/tribuchet)) generates protobuf types from `agent.proto`. Its Unix-socket framing (`crates/sandbox-proto/src/framing.rs`) passes host-local descriptors for staged inputs, logs and sometimes a freeze handle. Remote readers need transfer contracts.

On Linux, `nix build --no-link --print-out-paths .#tribuchet-agent-protocol` runs the `sandbox-proto` library tests. The standalone flake check builds the same package. `share/tribuchet-agent` contains the schema, generated descriptor set for bindings and upstream license.

Tribuchet advances a persisted log offset (`crates/tribuchet/src/worker/logtail.rs`) on enqueue. A disconnect can strand the reader behind that offset and the hub bounds replay (`crates/tribuchet/src/hub/state/replay.rs`). Recoverable logs need execution identity, acknowledged prefix, missing-range retrieval and explicit expiry or truncation independent of result retention.
