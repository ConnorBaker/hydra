import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Service and store background" =>
%%%
tag := "service-store-background"
file := "Background"
%%%

Upstream Hydra’s {ref "service-lifecycle"}[restart state] and {ref "legacy-store-transfers"}[artifacts in transit] determine what a replacement must recover. A {ref "candidate-nix-backends"}[different store] may change the required handoffs. Lean configuration appears under {ref "worker-stores-deployment"}[worker store endpoints].

# Recovery in Rust and Perl Hydra

:::table +header
* * Event
  * Recovery action
  * Limit
* * [Evaluator startup](https://github.com/NixOS/hydra) (`subprojects/hydra-evaluator/src/evaluator.rs`)
  * [Jobset reset](https://github.com/NixOS/hydra) (`subprojects/hydra-evaluator/src/queries.rs`) clears all start markers.
  * A second evaluator could clear an active peer’s marker.
* * [Queue runner startup](https://github.com/NixOS/hydra) (`subprojects/hydra-queue-runner/src/main.rs`)
  * Takes a local filesystem lock and resets busy state.
  * [Machine state](https://github.com/NixOS/hydra) (`subprojects/hydra-queue-runner/src/state/machine.rs`), queues and assignments live in process.
* * [Builder tunnel loss](https://github.com/NixOS/hydra) (`subprojects/hydra-builder/src/main.rs`)
  * Runner requeues work. Builder attempts cancellation.
  * Replacement requires explicit recovery or transfer of ownership.
:::

The evaluator shares its host with the web service for Perl helpers, configuration, store access and roots. See `nixos-modules/evaluator-module.nix` in [NixOS/hydra](https://github.com/NixOS/hydra).

## Service lifecycle
%%%
tag := "service-lifecycle"
%%%

The upstream flake exports seven configurable NixOS components and a container with Apache reverse proxy. Modules generate units, accounts, working directories and configuration. See `nixos-modules/default.nix` and `flake.nix` in [NixOS/hydra](https://github.com/NixOS/hydra).

With the default database URL, local PostgreSQL provisioning precedes `hydra-init`. This oneshot initializes or migrates the schema. See `nixos-modules/postgresql.nix` and `subprojects/hydra/script/hydra-init` in [NixOS/hydra](https://github.com/NixOS/hydra).

:::table +header
* * Component
  * Startup dependency
  * Interface
* * `hydra-server`
  * Requires successful initialization
  * Inherits a listening socket. See `nixos-modules/web-app.nix` in [NixOS/hydra](https://github.com/NixOS/hydra).
* * `hydra-evaluator`
  * Requires successful initialization
  * The evaluator unit (`nixos-modules/evaluator-module.nix`) runs `hydra-evaluator --unlock` after stop. Evaluator subprocesses (`subprojects/hydra-evaluator/src/evaluate.rs`) include input helpers.
* * `hydra-notify`
  * Requires successful initialization
  * The notifier unit (`nixos-modules/notify-module.nix`) shares the runner’s service account for logs.
* * Queue runner and sockets (`nixos-modules/queue-runner-module.nix`)
  * Local Nix daemon socket. After initialization if scheduled.
  * Separately named inherited REST and gRPC sockets
* * Builder unit (`nixos-modules/builder-module.nix`)
  * Local Nix daemon socket
  * Outbound connection to configured runner
* * WebSocket units (`nixos-modules/ws-server-module.nix`)
  * After initialization if scheduled
  * Inherited TCP or Unix socket
* * Ad-hoc units (`nixos-modules/ad-hoc-module.nix`)
  * Local Nix daemon socket. After initialization if scheduled.
  * Group-restricted Unix socket. Builds go to Hydra, reads and uploads to the upstream store (`subprojects/hydra-ad-hoc/src/handler.rs`).
:::

All seven daemons use `Restart=always`. Configuration changes restart evaluator and builder. The queue runner reloads on SIGHUP. Timers refresh roots twice daily and compress older logs on Sundays. Stats start at the multi-user target. See `nixos-modules/{queue-runner-module.nix,web-app.nix,notify-module.nix}` in [NixOS/hydra](https://github.com/NixOS/hydra).

* *Space.* Every five minutes evaluator and queue runner timers check local `/nix/store` bytes. Below threshold the guard stops active services and marks them under `/var/lib/hydra`. It requests restart after free space exceeds threshold by 10 GiB. [Socket activation](https://www.freedesktop.org/software/systemd/man/latest/systemd.socket.html) remains possible. See `nixos-modules/{evaluator-module.nix,queue-runner-module.nix,check-space.sh}` in [NixOS/hydra](https://github.com/NixOS/hydra).
* *VM observation.* With shipped guard and named sockets, substitute executable and artificial threshold, either socket reactivated the stopped service while marked. Shared capacity requires separate authoritative admission.
* *Readiness.* Builder startup (`subprojects/hydra-builder/src/main.rs`) spawns the connection task and signals readiness to systemd without waiting for the version check and registration (`subprojects/hydra-builder/src/grpc.rs`). Admission requires current capability evidence.

Upstream alternatives include Foreman scripts and launchd. See `Procfile` and `darwin-modules/builder-module.nix` in [NixOS/hydra](https://github.com/NixOS/hydra).

*Lean recovery.* The {ref "verification"}[Lean VM fixtures] supervise test producers, journal servers and controllers with systemd. Declarative NixOS modules for the Lean control-plane roles and umbrella fleet live in `nixos-modules/lean-*.nix` and are documented under {ref "lean-nixos-modules"}[Lean NixOS modules].

* Restore attributed prefixes from the {bpref "durable-evaluation-journal"}[evaluation journal]. Preserve registrations, receipts, outstanding dispatches, held allocations, exposed decisions and retained artifacts across {bpref "assignment-grant-recovery"}[grant recovery] and {bpref "recoverable-dispatch-refinement"}[dispatch recovery].
* Establish current authority at every guarded effect. Progress after missed timers or notifications requires available authority, a willing worker and fair reconciliation of durable obligations.

## Legacy store transfers
%%%
tag := "legacy-store-transfers"
%%%

1. *Coordinator.* The evaluator fetches inputs, runs `nix-eval-jobs`, writes derivations and registers roots. PostgreSQL holds names, derivation and output paths and build metadata. The runner reads derivations from the shared Nix store when scheduling. Separate stores need derivation closure transfer. See `subprojects/hydra-manual/src/architecture.md`, `subprojects/hydra-evaluator/src/nix_eval_jobs.rs`, and `subprojects/hydra-evaluator/src/ingest.rs` in [NixOS/hydra](https://github.com/NixOS/hydra).
2. *Gateway.* The runner resolves inputs to paths and sends identity and typed `Basic` derivation in `BuildMessage` via Hydra’s `OpenTunnel`. The {ref "candidate-nix-backends"}[candidate backends] include the separate `nix-grpc-store` interface. See `subprojects/hydra-queue-runner/src/state/mod.rs` and `subprojects/proto/v1/streaming.proto` in [NixOS/hydra](https://github.com/NixOS/hydra).
3. *Builder.* For paths available from the runner via `FetchRequisites`, check and root local copies, try configured source substitutes and request remaining paths with `FetchPaths`. Local daemon `buildDerivation` may still need cache substitution. See `subprojects/hydra-builder/src/state.rs` in [NixOS/hydra](https://github.com/NixOS/hydra).
4. *Transfer.* `FetchPaths` and `BuildResult` carry metadata then compressed Nix archives (NARs). Sequential daemon import permits partial transfer. The runner can publish from its own store. See `subprojects/proto/v1/streaming.proto`, `subprojects/crates/store-transfer/src/import.rs`, and `subprojects/hydra-manual/src/architecture.md` in [NixOS/hydra](https://github.com/NixOS/hydra).
5. *Presigned S3.* The builder uploads NARs directly. The runner issues URLs, completes multipart uploads and publishes cache metadata. Logs and `CompleteBuild` remain on gRPC. See `subprojects/hydra-builder/src/state.rs` and `subprojects/hydra-queue-runner/src/server/grpc.rs` in [NixOS/hydra](https://github.com/NixOS/hydra).

Worker roots (`subprojects/hydra-builder/src/state.rs`) cover inputs and outputs through a build-time daemon connection. Replacements need usable closures at consumption and at the {bpref "resolved-store-observation"}[destination observation]. Later use requires the {bpref "store-retention-versus-closure"}[retention law].

# Candidate evaluator stores and realization services
%%%
tag := "candidate-nix-backends"
%%%

Evaluator, worker and caller may use three stores. Even a stable root address can resolve to different artifacts. Each handoff must establish selected identities and references together. See {bpref "resolved-store-observation"}[the destination model] and {bpref "job-output-to-store"}[the end-to-end theorem]. Packaged clients, supported paths and farm configuration appear under {ref "nix-grpc-store-deployment"}[nix-grpc-store].

## nix-tarmac and iets

:::table +header
* * Component
  * Operation
  * Dependency
* * [Tarmac fetch cache](https://github.com/Mic92/nix-tarmac) (`README.md`)
  * Nix tarball plugin intended to preserve tree hashes
  * Tarmac’s own cache retention
* * `tarmac://`
  * Persistent Nix plugin packs derivations and sources with references for external Nix copy (`README.md`, `plugin/store.cc`).
  * Separate build store supplies realization registry and output observations (`plugin/store.cc`).
* * `iets eval-jobs`
  * Discovers and registers instantiated jobs during evaluation. See `src/jobs/instantiate.rs` in [numtide/iets](https://github.com/numtide/iets).
  * Worker-protocol store such as a local daemon (`docs/reference/commands.md`).
* * `iets plumbing build`
  * Native gRPC farm client for named outputs (`docs/reference/plumbing.md`).
  * Compatible server and available input closure. Vendor gRPC adapter correspondence remains open (`docs/reference/builders.md`).
:::

* *Tarmac.* The test starts with a derivation absent from the build store and checks build success. See `tests/e2e.sh` in [Mic92/nix-tarmac](https://github.com/Mic92/nix-tarmac).
* *Staging only.* `iets plumbing build --no-build` copied three closure paths with matching NAR bytes and hashes to the packaged gRPC store. Replay uploaded nothing. The output remained unbuilt.
* *Realization.* The {ref "iets-grpc-direct-check"}[two-guest build test] runs `iets plumbing build --builder "$STORE" --out dev "$drv"` against one standalone server without the Nix plugin. `--fetch-to DIR` unpacks outside the client store. Optional web integration stages and realizes through the Nix store client.

## Binary cache and reusable transfer code

* [Harmonia cache](https://github.com/nix-community/harmonia) serves HTTP metadata and NARs with optional metadata signing. This supports substitution and published reads. Builds still need import and realization endpoints.
* The Rust [Hydra transfer library](https://github.com/NixOS/hydra) (`subprojects/crates/store-transfer/src/lib.rs`) handles daemon NAR import and export for builder and runner. Exposing `store-transfer` as a separate service to Lean would require an adapter with corresponding acceptance and failure semantics.

*Evidence boundary.* The local two-store scenario shares a Nix namespace. It stages the evaluator daemon’s derivation closure, builds one named output and checks the target closure during evaluation. Candidate comparisons use fixed upstream snapshots. Vendor tests remain open for missing transitive references, interrupted or asynchronous transfer, signature mismatch and outputs unknown until realization. Unsupported realizations require explicit refusal or a compatible worker permitted by the request.
