import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"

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
* * [Evaluator startup](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluator.rs#L93-L109)
  * [Jobset reset](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/queries.rs#L433-L442) clears all start markers.
  * A second evaluator could clear an active peer’s marker.
* * [Queue runner startup](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/main.rs#L89-L100)
  * Takes a local filesystem lock and resets busy state.
  * [Machine state](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/machine.rs#L571-L607), queues and assignments live in process.
* * [Builder tunnel loss](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/main.rs#L51-L57)
  * Runner requeues work. Builder attempts cancellation.
  * Replacement requires explicit recovery or transfer of ownership.
:::

The evaluator shares its host with the web service for Perl helpers, configuration, store access and roots. [NixOS evaluator](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/evaluator-module.nix#L60-L69)

## Service lifecycle
%%%
tag := "service-lifecycle"
%%%

The upstream flake exports seven configurable NixOS components and a container with Apache reverse proxy. Modules generate units, accounts, working directories and configuration. [Module bundle and proxy](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/default.nix#L80-L113) · [Container system](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/flake.nix#L270-L294)

With the default database URL, local PostgreSQL provisioning precedes `hydra-init`. This oneshot initializes or migrates the schema. [Database initialization unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/postgresql.nix#L43-L111) · [Schema script](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/script/hydra-init#L20-L74)

:::table +header
* * Component
  * Startup dependency
  * Interface
* * `hydra-server`
  * Requires successful initialization
  * Inherits a listening socket. [Web units](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix#L257-L303)
* * `hydra-evaluator`
  * Requires successful initialization
  * [Evaluator unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/evaluator-module.nix#L180-L225) runs `hydra-evaluator --unlock` after stop. [Evaluator subprocesses](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluate.rs#L245-L290) include input helpers.
* * `hydra-notify`
  * Requires successful initialization
  * [Notifier unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/notify-module.nix#L57-L85) shares the runner’s service account for logs.
* * [Queue runner and sockets](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix#L327-L462)
  * Local Nix daemon socket. After initialization if scheduled.
  * Separately named inherited REST and gRPC sockets
* * [Builder unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/builder-module.nix#L180-L234)
  * Local Nix daemon socket
  * Outbound connection to configured runner
* * [WebSocket units](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/ws-server-module.nix#L90-L173)
  * After initialization if scheduled
  * Inherited TCP or Unix socket
* * [Ad-hoc units](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/ad-hoc-module.nix#L93-L195)
  * Local Nix daemon socket. After initialization if scheduled.
  * Group-restricted Unix socket. Builds go to Hydra, reads and uploads to the upstream store. [Ad-hoc dispatch and proxy](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/handler.rs#L33-L48)
:::

All seven daemons use `Restart=always`. Configuration changes restart evaluator and builder. The queue runner reloads on SIGHUP. Timers refresh roots twice daily and compress older logs on Sundays. Stats start at the multi-user target. [Queue runner reload](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix#L344-L391) · [GC roots and stats](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix#L305-L339) · [Log maintenance](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/notify-module.nix#L88-L106)

* *Space.* Every five minutes evaluator and queue runner timers check local `/nix/store` bytes. Below threshold the guard stops active services and marks them under `/var/lib/hydra`. It requests restart after free space exceeds threshold by 10 GiB. [Socket activation](https://www.freedesktop.org/software/systemd/man/latest/systemd.socket.html) remains possible. [Evaluator timer](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/evaluator-module.nix#L228-L239) · [Queue runner timer](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix#L465-L476) · [Disk guard](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/check-space.sh#L1-L17)
* *VM observation.* With shipped guard and named sockets, substitute executable and artificial threshold, either socket reactivated the stopped service while marked. Shared capacity requires separate authoritative admission.
* *Readiness.* [Builder startup](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/main.rs#L24-L33) spawns the connection task and signals readiness to systemd without waiting for the [version check and registration](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/grpc.rs#L351-L365). Admission requires current capability evidence.

Upstream alternatives include Foreman scripts and launchd. [Development process file](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/Procfile#L1-L10) · [Darwin builder](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/darwin-modules/builder-module.nix#L173-L223)

*Lean recovery.* The {ref "verification"}[Lean VM fixtures] supervise test producers, journal servers and controllers with systemd. A production Lean NixOS module remains open.

* Restore attributed prefixes from the {bpref "durable-evaluation-journal"}[evaluation journal]. Preserve registrations, receipts, outstanding dispatches, held allocations, exposed decisions and retained artifacts across {bpref "assignment-grant-recovery"}[grant recovery] and {bpref "recoverable-dispatch-refinement"}[dispatch recovery].
* Establish current authority at every guarded effect. Progress after missed timers or notifications requires available authority, a willing worker and fair reconciliation of durable obligations.

## Legacy store transfers
%%%
tag := "legacy-store-transfers"
%%%

1. *Coordinator.* The evaluator fetches inputs, runs `nix-eval-jobs`, writes derivations and registers roots. PostgreSQL holds names, derivation and output paths and build metadata. The runner reads derivations from the shared Nix store when scheduling. Separate stores need derivation closure transfer. [Coordinator topology](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-manual/src/architecture.md#L14-L40) · [Evaluation and roots](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/nix_eval_jobs.rs#L433-L450) · [Build records](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/ingest.rs#L117-L145)
2. *Gateway.* The runner resolves inputs to paths and sends identity and typed `Basic` derivation in `BuildMessage` via Hydra’s `OpenTunnel`. The {ref "candidate-nix-backends"}[candidate backends] include the separate `nix-grpc-store` interface. [Input resolution](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L908-L926) · [Gateway RPCs](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto#L13-L26) · [Build message](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto#L129-L145)
3. *Builder.* For paths available from the runner via `FetchRequisites`, check and root local copies, try configured source substitutes and request remaining paths with `FetchPaths`. Local daemon `buildDerivation` may still need cache substitution. [Worker staging](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L885-L988) · [Cache substitution](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1456-L1468) · [Daemon invocation](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L414-L430)
4. *Transfer.* `FetchPaths` and `BuildResult` carry metadata then compressed Nix archives (NARs). Sequential daemon import permits partial transfer. The runner can publish from its own store. [NAR framing](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto#L156-L180) · [Sequential import](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/store-transfer/src/import.rs#L67-L105) · [Configured destination](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-manual/src/architecture.md#L56-L69)
5. *Presigned S3.* The builder uploads NARs directly. The runner issues URLs, completes multipart uploads and publishes cache metadata. Logs and `CompleteBuild` remain on gRPC. [Direct upload reports](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1318-L1370) · [Cache publication](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/server/grpc.rs#L881-L934)

[Worker roots](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L512-L521) cover inputs and outputs through a build-time daemon connection. Replacements need usable closures at consumption and at the {bpref "resolved-store-observation"}[destination observation]. Later use requires the {bpref "store-retention-versus-closure"}[retention law].

# Candidate evaluator stores and realization services
%%%
tag := "candidate-nix-backends"
%%%

Evaluator, worker and caller may use three stores. Even a stable root address can resolve to different artifacts. Each handoff must establish selected identities and references together. See {bpref "resolved-store-observation"}[the destination model] and {bpref "job-output-to-store"}[the end-to-end obligation]. Packaged clients, supported paths and farm configuration appear under {ref "nix-grpc-store-deployment"}[nix-grpc-store].

## nix-tarmac and iets

:::table +header
* * Component
  * Operation
  * Dependency
* * [Tarmac fetch cache](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L7-L17)
  * Nix tarball plugin intended to preserve tree hashes
  * Tarmac’s own cache retention
* * `tarmac://`
  * Persistent Nix plugin packs derivations and sources with references for external Nix copy. [Evaluation store and retention](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L54-L97) · [Derivation references](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/plugin/store.cc#L322-L353)
  * Separate build store supplies realization registry and output observations. [Realization operations](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/plugin/store.cc#L515-L525)
* * `iets eval-jobs`
  * Discovers and registers instantiated jobs during evaluation. [Instantiation](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/instantiate.rs#L43-L81)
  * Worker-protocol store such as a local daemon. [Evaluation store options](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md#L602-L609)
* * `iets plumbing build`
  * Native gRPC farm client for named outputs. [Existing derivations](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/plumbing.md#L198-L222)
  * Compatible server and available input closure. Adapter correspondence remains open. [gRPC build sequence](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/builders.md#L229-L282)
:::

* *Tarmac.* The test starts with a derivation absent from the build store and checks build success. [Upstream fixture](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/tests/e2e.sh#L80-L122)
* *Staging only.* Pinned `iets plumbing build --no-build` copied three closure paths with matching NAR bytes and hashes to the packaged gRPC store. Replay uploaded nothing. The output remained unbuilt.
* *Realization.* The {ref "iets-grpc-direct-check"}[two-guest build test] runs `iets plumbing build --builder "$STORE" --out dev "$drv"` against one standalone server without the Nix plugin. `--fetch-to DIR` unpacks outside the client store. Optional web integration stages and realizes through the pinned Nix store client.

## Binary cache and reusable transfer code

* [Harmonia cache](https://github.com/nix-community/harmonia/blob/2c3ebef1db50e1c28e90d0bf463718a87ad4a616/README.md) serves HTTP metadata and NARs with optional metadata signing. This supports substitution and published reads. Builds still need import and realization endpoints.
* The Rust [Hydra transfer library](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/store-transfer/src/lib.rs) handles daemon NAR import and export for builder and runner. Exposing `store-transfer` as a separate service to Lean would require an adapter with corresponding acceptance and failure semantics.

*Evidence boundary.* The local two-store scenario shares a Nix namespace. It stages the evaluator daemon’s derivation closure, builds one named output and checks the target closure during evaluation. Candidate comparisons use pinned source. Vendor tests remain open for missing transitive references, interrupted or asynchronous transfer, signature mismatch and outputs unknown until realization. Unsupported realizations require explicit refusal or a compatible worker permitted by the request.
