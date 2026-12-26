import VersoManual
import VersoBlueprint

open Verso.Genre Manual
open Informal

#doc (Manual) "Distributed evaluation and execution backends" =>
%%%
tag := "distribution-study"
%%%

Component comparisons with upstream systems complement Hydra's formal claims. Shared obligations appear in the {ref "design-review"}[design review].

# Can a worker build before every shard answers?

An accepted {bpref "discovery-observation"}[positive report] supports admission before seal; absence requires {bpref "absence-requires-coverage"}[coverage]. `iets eval-jobs --chunks M --chunk N --chunk-depth D` partitions by depth-`D` prefix; full correspondence still requires identical effective inputs, error coverage, and cross-chunk aggregate handling. Upstream comparisons: Gradient (durable subtree claims, patched Nix hooks) and Evix (dynamic attribute dispatch, in-flight loss risk).

# Which measurements can change placement?

Hydra binds proposals and grants to operations ({bpref "durable-queue-admission"}[decision reports]), uses {bpref "queue-recording-forecast"}[phase advice] over paired samples, and requires {bpref "worker-locality-roster-execution"}[per-store locality] counting shared prerequisites once. Upstream comparisons: Iets (per-attribute `wallMs`/`allocBytes`), Tribuchet (runnable count/CPU/memory phases and `policy.rs` arbiter), and Evanix (HiGHS additive budget). Hydra's opt-in {ref "cpu-arbitration-deployment"}[Linux arbiter] extracts Tribuchet's MIT-licensed policy with an independent watchdog.

# What reaches the destination store?

Hydra verifies closures via signed HTTP caches, direct NAR transfer, and {bpref "nix-cited-publication-bridge"}[verified replicas], requiring one coherent destination observation ({bpref "retained-selection-transfer"}[closure check]) and retention surviving covered failures ({bpref "publication-establishes-usability"}[retention]). Upstream comparisons: Rust Hydra (bidirectional gRPC tunnel, `store-transfer`, 50 MiB limit without signature checks) and Tribuchet (`hydra-nar-transfer`, FastCDC chunking + BLAKE3 frames + SHA-256 verification, verified in `tribuchet-transfer` and `tribuchet-transfer-benchmark`).

# Who owns a build after disconnect?

On disconnect, Hydra's {bpref "worker-control-session"}[worker session] separates results from drainage; {bpref "managed-worker-recovery"}[managed settlement] requires a durable grant-to-occurrence link and whole-attempt quiescence (`SQLiteProposalRetirement.lean`). Component checks compare Hydra's retained boundary against Tribuchet's `agent.rs` (`tribuchet-execution`, `tribuchet-reporting`, and `sandbox-proto` in `tribuchet-agent-protocol`), highlighting the need for durable tombstones, exact binding retention across ID rotations, and acknowledged log-prefix recovery.
