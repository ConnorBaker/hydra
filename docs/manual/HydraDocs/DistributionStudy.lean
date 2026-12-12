import VersoManual
import VersoBlueprint

open Verso.Genre Manual
open Informal

#doc (Manual) "Distributed evaluation and execution backends" =>
%%%
tag := "distribution-study"
%%%

Hydra can change where work runs while preserving what the caller learns. The examples start with the Lean path at each boundary, then compare alternatives. A standalone package or comparison fixture exercises only the component named. See the {ref "design-review"}[design review] for shared invariants.

# Can a worker build before every shard answers?

## Hydra with pinned Iets

A worker can use a {bpref "job-membership"}[positive report] from an accepted scope while another scope is pending. A missing report leaves the question open until there is {bpref "absence-requires-coverage"}[coverage]. Follow the {bpref "evaluation-shard-session"}[shard exchange] through the {bpref "sqlite-shard-frontier"}[durable frontier] to the `evaluation-shards` and `sharded-jobset-gateway` {ref "verification"}[fixtures].

Pinned `iets eval-jobs` supports `--chunks M --chunk N --chunk-depth D`. At or below the partition depth, ownership follows the prefix at that depth. A shallower leaf is assigned by its own name. Every report retains its full name. Workers may repeat navigation above the partition boundary. Each host needs a locally usable snapshot and a store that can register its derivations. Equal profile arguments alone cannot establish equal effective inputs. Relative files, flake inputs, settings, and IFD can affect the observation. [Iets options](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md#L586-L625) [Chunk admission](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/mod.rs#L290-L320)

Check each report’s scope, attempt and origin store against one common evaluation context. Three cases explain why the {bpref "durable-shard-runtime-refinement"}[general correspondence] needs more than successful exits.

* *Input.* With identical sources and arguments but different relative argument files, two successful chunks reported a pair that neither whole evaluation could produce.
* *Errors.* One shard reported an ancestor failure that left a descendant undecided in another shard. A local search for errors in the second journal would miss it.
* *Aggregates.* Iets resolves [constituents](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md#L604-L619) within each chunk. A constituent in another chunk can look absent until the lookup covers the full scope.

## Alternatives for discovering work

Gradient’s primary [publishes a snapshot](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/backend/gradient-worker/src/executor/eval_split.rs#L253-L303). Companions [claim scopes](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/backend/gradient-db/src/eval_shards.rs#L23-L125) from a durable queue. Settling a scope can add deferred subtrees. The [planner](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/backend/gradient-scheduler/src/eval_split/create.rs#L58-L152) uses subtree history, startup, transfer cost and worker memory to predict makespan. The [VM comparison](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/nix/tests/gradient/cluster/test.py#L160-L192) checks entry-point sets against a single worker. Exhausted retries can drain the queue while leaving unanswered queries.

Gradient’s [Rust evaluator](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/backend/gradient-eval/Cargo.toml#L5-L34) uses hooks from patched Nix. Its [staging batches](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/backend/gradient-worker/src/executor/eval.rs#L454-L501) prune known closures, and [resumable transfers](https://github.com/wavelens/gradient/blob/1a0a15dc134e84d0b5e202dfc56e9f02bade5027/docs/src/contributors/proto/transfer.md#L12-L81) can reuse shared segments. Hydra would still need evidence that the receiving store accepted and retained each required closure.

Evix [dispatches attribute paths](https://github.com/manic-systems/evix/blob/262b03694ebca8f840f602ff589da3ef91ed43da/crates/evix/src/async_master.rs#L295-L379) and enqueues children discovered in branch results. Its wire carries locked flake information and result paths. Reported derivations still need a store handoff. A [lost worker’s in-flight path](https://github.com/manic-systems/evix/blob/262b03694ebca8f840f602ff589da3ef91ed43da/crates/evix/src/async_master.rs#L435-L449) can yield a nonfatal attribute error. That path may never have been inspected.

# Which measurements can change placement?

## Advice in Hydra

The Lean scheduler’s {bpref "scheduler-admission-reporting"}[decision reports] relate proposals and retained grants to exact operations. {bpref "phase-forecast-feed"}[Phase advice] can change where the baseline’s work runs. {bpref "worker-locality-grouped-cost"}[Locality] needs a particular store and the joint footprint of work assigned there. Aggregate transfer gauges from the Rust queue runner cannot answer that question.

Keep the execution identity, meter scope and resolution with each observation. {bpref "metered-recording-cut"}[Paired samples] allow comparison at a common decision point. Comparable fleet-wide collection remains open.

## What the source data measures

* [Iets](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md#L648-L681) optionally reports elapsed time and arena allocation per attribute. Elapsed time includes waits. Shared lazy work falls to the first attribute that forces it. A process-tree meter includes a daemon or delegated build only if that work runs in the measured scope.
* Tribuchet’s [runnable count](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/sample.rs#L29-L101) includes threads waiting for CPU. Its cumulative CPU counter measures execution. A sampled maximum of `memory.current` can miss a peak. An archived runnable zero lacks the sample count needed to distinguish no observation from a measured zero.
* The pinned Tribuchet integration branch [records](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/record.rs#L61-L84) a compact [phase sequence](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/profile.rs#L1-L179) and uses [scalar placement history](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/DESIGN.md#L405-L442). A [source digest](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/sources.rs#L28-L71) based on the first matching deriver can refine forecasts without establishing evaluation identity. [Observed successors](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/placement/follows.rs#L1-L65) can rank offered work but cannot establish complete prerequisites.

Evanix uses HiGHS to select derivations under an [additive budget](https://github.com/sinanmohd/evanix/blob/8a3d50b5cc7c30b5096786fdfc8d2d98a0699845/src/solver_highs.c#L65-L169), counting a shared prerequisite once. Its bounded [pipeline](https://github.com/sinanmohd/evanix/blob/8a3d50b5cc7c30b5096786fdfc8d2d98a0699845/src/evanix.c#L364-L381) waits for evaluation. Applying this to a finite streaming snapshot would require independent graph and budget validation. A sum of estimated durations cannot determine whether simultaneous demands fit a shared capacity limit.

## Pausing a local build

Hydra’s opt-in {ref "cpu-arbitration-deployment"}[Linux adapter] compiles the pinned Tribuchet [policy](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/policy.rs#L1-L66) and its tests unchanged. It also extracts memory, thread-state and moving-average code under the upstream MIT license. Two registered leaf cgroups supply samples. An independent watchdog controls a pause. No Tribuchet daemon is needed.

Sustained runnable demand can justify a request under the policy. It cannot show that the leader consumed every CPU. A paused follower still holds memory, and [headroom samples](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/arbiter/memory.rs#L1-L112) can miss intervening pressure. The {bpref "cpu-arbitration-refinement"}[adapter obligation] requires an independent way to resume the follower. Keep its reservation until whole-attempt evidence authorizes release.

# What reaches the destination store?

## Verified transfer in Hydra

The `stock-nix-distribution` {ref "verification"}[fixture] runs the packaged gateway, evaluator and managed worker on three guests. It uses operator-staged inputs in a signed HTTP binary cache, a fixed PostgreSQL writer and native Lean worker control. The worker succeeds. A separate store rejects the input-addressed result until it trusts the worker’s signature.

An isolated stock Nix probe copied a content-addressed derivation and its source over an HTTP cache with plugins disabled. The stores agreed on references and the cache and destination yielded the same derivation document. Truncating the source NAR left the derivation unregistered.

A plugin-free deployment can keep each daemon local and let a worker read an authorized source directly. The {bpref "nix-verified-derivation-replica"}[verified replica adapter] uses an origin witness captured before loss. The host fixture replays the original attributed report after disabling its origin store, rejects corrupted dependency bytes at a replica and at the worker, and realizes the selected output through a healthy replica. The fixture uses isolated stores and keeps the witness in the test process. A deployment must preserve the witness and arrange usable replicas. A later destination promise also needs {bpref "store-retention-versus-closure"}[retention evidence] that survives the failures the deployment covers.

For results, follow the {bpref "named-receipt-handoff"}[receiving exchange] and the {bpref "named-output-set-transfer"}[condition for combining outputs]. Independently valid replies can describe different receiving observations.

## Whole NARs in Rust Hydra

A builder opens a [bidirectional gRPC tunnel](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto) to the queue runner. It checks version and store directory, registers its machine and reports measurements. The runner [resolves build inputs](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step_info.rs#L55-L118) and sends the execution UUID, derivation path, `BasicDerivation` and limits. The builder uses a [local daemon](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/daemon-client-utils/src/lib.rs#L15-L51). The applications implement the cross-host exchange.

The [worker](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs) roots prerequisites from `FetchRequisites`, tries local validity and substitution, then requests remaining paths with `FetchPaths`. It pins outputs before releasing the build connection. The [runner](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/server/grpc.rs) supports two delivery paths.

* Direct transfer prunes the closure with `HasPath` and sends remaining NARs through `BuildResult`. `CompleteBuild` separately reports the outcome.
* For an object store, the controller checks attempt authority, supplies upload URLs and finalizes signed binary-cache metadata after HTTP uploads.

Reusing the Rust `daemon-client-utils` and `store-transfer` crates in Lean would require two further checks.

* *Bounds.* The [codec](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/store-transfer/src/export.rs) sends one metadata header followed by a zstd stream of NARs in header order. Either the prerequisite reply or the header can exceed the [50 MiB message limit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/server/grpc.rs) before any payload arrives. Bound manifests by bytes, bound outstanding frames and apply backpressure to the export queue. A path-count limit alone cannot do this.
* *Trust.* A [trusted daemon client](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/builder-module.nix) requests [import](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/store-transfer/src/import.rs) without signature checks. Declared paths and byte counts can miss a wrong closure. Check complete framing and independently compare addresses, NAR identities and reference edges at the receiving store under the {bpref "nix-verified-output-transfer"}[verified transfer contract].

The [pinned Lean gRPC handlers](https://github.com/RileyBetts/lean-grpc/blob/2e7712ae2f43a26a03790b573e2d788616cef655/Grpc/Server.lean) buffer streaming calls in arrays. A proposed direct adapter could instead use bounded calls with persistent cursors. Retry must identify the same closure and offset. Test bounded buffering with a slow receiver.

## Reusing chunks across revisions

Tribuchet separates [control and bulk connections](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/proto/tribuchet.proto#L5-L95). The [sender](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/chunker.rs#L1-L176) describes NAR bytes with an [ordered manifest](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/proto/tribuchet.proto#L116-L156). The receiver requests missing hashes, decompresses and verifies plaintext chunks, then reassembles the NAR for daemon import. [Pack guards](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/chunkstore.rs#L62-L93) protect chunks during a transfer. [Pending frames](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/chunkio.rs#L20-L93) have limits independent of HTTP/2 flow control.

The standalone `hydra-nar-transfer` package extracts the NAR serializer and file-body FastCDC chunker under the MIT license. Its ordered manifest carries bounded plaintext lengths and BLAKE3 chunk identities. `need` reports absent or invalid frames in a receiver's cache. `restore` checks each frame and compares the assembled NAR with a SHA-256 digest and byte count supplied independently by the caller before publishing the file.

A Nix fixture compares the resulting bytes with `nix-store --dump` for a tree with a large file, an executable, and a symlink. Renaming the large file reuses its body chunks. Missing or corrupt frames, reordered chunks, and a mismatched whole identity fail without publishing a file. A caller chooses how to exchange frames. The {bpref "nix-publication-capture"}[store authority] still supplies registration, trust, and closure observations.

The opt-in `nix run .#tribuchet-transfer-benchmark -- ../tribuchet` compiles Tribuchet's pinned chunker, chunk store, and NAR packing code for a local comparison with whole-NAR zstd. An adjacent revision used 27,589 missing compressed bytes versus 791,135 whole-NAR bytes. A larger tree change used 915,740 versus 791,135. The shifted large-file fixture reduced payload while increasing CPU time. Each reconstruction matched the pinned Nix NAR bytes. These results report local payload and CPU work. Network latency, framing, and daemon import are outside the measured interval.

For a transport comparison, combine the [payload benchmark](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/netbench/src/bench.rs#L26-L57) with the upstream [shaped link](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/netbench/src/ns.rs#L65-L117) and [separate intervals](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/netbench/src/bench.rs#L441-L501) for cold and warm runs. Control initial store state and measure bytes, buffering and destination acceptance for the same closure. Interrupt a transfer, evict a needed chunk and require the receiver to fetch it again before import.

# Who owns a build after disconnect?

## The release decision in Hydra

The {bpref "worker-control-session"}[worker session] separates a result from evidence that the execution has drained. Compare Rust Hydra, where cancellation [aborts an in-memory task](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/main.rs#L32-L75) and [closing the tunnel](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/server/grpc.rs#L290-L399) causes requeue. To release a held reservation, Hydra’s {bpref "managed-worker-recovery"}[managed path] needs a durable link from grant to occurrence and evidence ruling out remaining processes and delayed starts.

Tribuchet compares the hub's replies with a pure transition model that takes placement and recovery choices as inputs. Random histories include disconnects, replays, contradictory replies, and hub restarts. The runtime mirror logs disagreements and omits some connection observations. Hydra uses the same testing pattern with its own {bpref "exact-prepared-proposal-retirement"}[reservation and retirement model]. The SQLite fixture compares dispatch, capacity, and retained proposals after each step across 24 finite histories with reordered submissions, dropped replies, and reopened handles. Hiding a committed retirement makes the comparison fail. [Trace generator](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/semantics/property.rs#L13-L69) [Runtime mirror](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/shadow.rs#L1-L8)

## Tribuchet as an alternative executor

In the pinned [external-builder comparison](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/DESIGN.md#L43-L153), the hub assigns work. Tribuchet parses Nix’s versioned JSON and moves [staged files](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/DESIGN.md#L43-L70) for structured attributes. Version 2 can isolate concurrent builds using one scratch name with separate output roots. The initiating daemon determines [final paths](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/DESIGN.md#L17-L37), rewrites self-references and registers outputs. An adapter should exercise both versions and concurrent scratch names.

Tribuchet’s [UID agent](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/sandbox-proto/proto/agent.proto#L1-L32) can outlive the hub connection. A returning worker checks the agent and build identities before [adoption](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/resume.rs#L60-L166). A [delivery acknowledgement](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/resume/delivery/claim.rs#L19-L65) checks which delivery is current.

A local probe ran only the pinned UID agent subcommand in an unprivileged systemd scope with generated protobuf messages. It discarded the first `Start` reply, recovered the live occurrence through `Status` and `Adopt`, and observed refusal of another `Start` while that occurrence was held. When the same request was sent after `Cleanup`, it started a second execution in a different scratch directory. The probe exercised the local framing and adoption behavior. The agent's production confinement has separate requirements. [Agent dispatch and launch](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent.rs#L248-L388)

The [agent state](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent.rs#L95-L130) lives in memory. [Cleanup](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent.rs#L417-L435) forgets the occurrence and [Linux cleanup](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/agent/linux.rs#L324-L347) logs errors removing the cgroup or scratch tree. An executor for Hydra would have to arbitrate launch and retirement at the same resource and retain a tombstone after drainage. Try a delayed launch after retirement, an agent restart and a failed cleanup. A cleanup acknowledgement alone cannot release capacity.

## Reusable local protocol and logs

The upstream [MIT-licensed](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/LICENSE) [sandbox-proto library](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/sandbox-proto/Cargo.toml) generates protobuf types from `agent.proto`. Its [Unix-socket framing](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/sandbox-proto/src/framing.rs#L1-L24) passes descriptors for staged inputs, logs and sometimes a freeze handle. Those descriptors stay on the host. Remote artifact and log readers need separate transfer contracts.

On Linux, `nix build --no-link --print-out-paths .#tribuchet-agent-protocol` runs the protocol library's tests from the pinned Cargo workspace. The output's `share/tribuchet-agent` directory contains the original schema, generated descriptor set for client bindings, and upstream license. The standalone flake check builds the same package.

Tribuchet advances a [persisted log offset](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/worker/logtail.rs#L30-L99) when an outbound queue accepts a chunk. A cut after enqueue can leave the offset ahead of the reader, and the [hub bounds replay](https://github.com/connorbaker/tribuchet/blob/efbdf3d82a1e869805195527d8cb106b3e47d780/crates/tribuchet/src/hub/state/replay.rs#L182-L219). A recoverable log needs the execution identity, acknowledged byte prefix, missing-range retrieval and explicit expiry or truncation. Retaining the result alone cannot recover the log.
