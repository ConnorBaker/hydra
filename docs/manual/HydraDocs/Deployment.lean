import Hydra.Denotation.Fencing
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Deployment and failover" =>
%%%
tag := "deployment"
%%%

A caller addresses a request generation and expects any committed terminal decision to remain readable after a covered failure. An operation that loses its reply has an uncertain outcome. The caller can retry with the same identity and payload or query by generation. A conflict must leave the committed decision intact. The {bpref "recover-committed-completion"}[completion contract] makes the conditions on durability and visibility explicit.

# Persistence and authority promotion

:::group "deployment-refinement"
Deployment and recovery refinements
:::

The completion authority records request generations, terminal decisions, and any receipt and pending-work observations promised by the workflow. A relational transaction, a durable conditional update to a key-value record, or a replicated journal can provide that authority if its operations admit the same histories under the covered fault policy. When the adapter stores a grant and its recoverable dispatch separately, it must preserve the promised observations across failures between updates. A scheduler can derive pending work from the durable state. Changing implementations in a running installation also requires an initial-state interpretation that preserves outstanding work and previously exposed decisions. See {bpref "backend-substitution"}[backend substitution].

:::theorem "database-failover-refinement" (parent := "deployment-refinement") (uses := "persistence-contract, backend-refinement, recover-committed-completion")
Fix the failures covered by the persistence contract. Interpret successful reserve, resolve, and authoritative read operations across a change of authority as a legal history of the generation-keyed interface, respecting real-time order. Exclude new authoritative writes by the replaced authority. Preserve each decision already exposed by an authoritative read, including a decision whose resolution reply was lost. A read of success followed by a read of pending for the same generation after failover violates the history. Retrying an interrupted resolution of a reserved generation can commit the still-pending decision, confirm an existing matching decision, or report a conflict.
:::

## PostgreSQL as one implementation

The existing Hydra module accepts a PostgreSQL URL, and its local provisioning applies only to the default local URL. A hosted service can supply that engine once the access and required extensions are configured. The evaluator and queue runner still have their respective ownership requirements. [Hydra database configuration](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix#L60-L75) [Local database provisioning](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/postgresql.nix)

For example, RDS PostgreSQL Multi-AZ DB instances maintain a synchronous standby in another Availability Zone and change DNS on promotion. The client has to reconnect and use the current writer for authoritative reads. PostgreSQL's synchronous WAL flush and standby replay provide different visibility guarantees. Read-after-commit at a standby needs the requisite replay and a fresh snapshot. [RDS Multi-AZ instances](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/Concepts.MultiAZSingleStandby.html) [RDS failover and DNS](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/Concepts.MultiAZ.Failover.html) [PostgreSQL commit settings](https://www.postgresql.org/docs/18/runtime-config-wal.html#GUC-SYNCHRONOUS-COMMIT) [PostgreSQL hot standby](https://www.postgresql.org/docs/18/hot-standby.html)

# Recovery in Rust and Perl Hydra

The evaluator clears every jobset's start marker when it starts. A second evaluator could clear an active peer's marker. The NixOS module currently co-locates the evaluator and web service for Perl helpers, configuration, shared store access, and roots. The queue runner acquires a local filesystem lock and clears busy state at startup. Worker registrations, message queues, and assignments are held in the runner process. When a builder loses its tunnel, the runner requeues work and the builder attempts to abort active builds. These mechanisms allow recovery with one owner, and a replacement controller needs to recover or replace that ownership explicitly. [Evaluator startup](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluator.rs#L93-L109) [Jobset reset](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/queries.rs#L433-L442) [NixOS evaluator](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/evaluator-module.nix#L60-L69) [Queue runner startup](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/main.rs#L89-L100) [Machine state](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/machine.rs#L571-L607) [Builder tunnel loss](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/main.rs#L51-L57)

## Service lifecycle
%%%
tag := "service-lifecycle"
%%%

The flake exports a NixOS module bundle with seven configurable components and a NixOS container system that imports the bundle and an Apache reverse proxy. The modules generate units, configuration files, service accounts, and working directories. The `hydra-init` oneshot initializes the schema or applies migrations at startup. With the default database URL, the module also provisions local PostgreSQL and orders `hydra-init` after its setup. [Module bundle and proxy](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/default.nix#L80-L113) [Container system](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/flake.nix#L270-L294) [Database initialization unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/postgresql.nix#L43-L111) [Schema script](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/script/hydra-init#L20-L74)

* `hydra-server`, `hydra-evaluator`, and `hydra-notify` require successful initialization. The web process inherits a listening socket. The evaluator starts its input helpers and evaluation subprocesses, and systemd runs `hydra-evaluator --unlock` after it stops. The notifier uses the queue runner's service account for shared log access. [Web units](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix#L257-L303) [Evaluator unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/evaluator-module.nix#L180-L225) [Evaluator subprocesses](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluate.rs#L245-L290) [Notifier unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/notify-module.nix#L57-L85)
* The queue runner requires the local Nix daemon socket and inherits separately named REST and gRPC listening sockets. The builder requires a local Nix daemon and connects outward to its configured queue runner. The WebSocket service inherits a TCP or Unix socket. The ad-hoc dispatcher accepts Nix connections on a group-restricted Unix socket, submits build requests to Hydra, and proxies store reads and uploads to its upstream store. The queue runner, WebSocket service, and ad-hoc dispatcher order startup after `hydra-init` when it is scheduled. [Queue runner and sockets](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix#L327-L462) [Builder unit](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/builder-module.nix#L180-L234) [WebSocket units](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/ws-server-module.nix#L90-L173) [Ad-hoc units](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/ad-hoc-module.nix#L93-L195) [Ad-hoc dispatch and proxy](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/handler.rs#L33-L48)
* The seven component daemons use `Restart=always`. Configuration changes restart services such as the evaluator and builder. The queue runner reloads on SIGHUP. Separate timers refresh GC roots twice daily and compress older build logs on Sundays. A stats process starts at the multi-user target. [Queue runner reload](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix#L344-L391) [GC roots and stats](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix#L305-L339) [Log maintenance](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/notify-module.nix#L88-L106)

Every five minutes the evaluator and queue runner timers check available bytes on the local `/nix/store` filesystem. The script stops an active service below its configured threshold, writes a marker under `/var/lib/hydra`, and requests a restart for a marked service once free space exceeds the threshold by 10 GiB. The script leaves listening sockets in place, so incoming traffic can still request queue runner activation. Admission against a shared capacity limit needs its own authoritative check. [Evaluator timer](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/evaluator-module.nix#L228-L239) [Queue runner timer](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix#L465-L476) [Disk guard](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/check-space.sh#L1-L17) [Socket activation](https://www.freedesktop.org/software/systemd/man/latest/systemd.socket.html)

The builder reports systemd readiness after spawning its connection task. The stream version check and worker registration occur later. A scheduler that needs an eligible execution endpoint must observe the relevant worker capability at admission. [Builder startup](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/main.rs#L24-L33) [Builder registration](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/grpc.rs#L351-L365)

A focused NixOS VM probe confirmed the low-space unit interaction. It uses the shipped guard and named sockets, a substitute service executable, and an artificial threshold. The guard stopped the service and left the low-space marker. Traffic on either inherited socket launched a fresh service invocation while the marker was still present.

The repository also provides Foreman shell scripts for development and a launchd module for the Darwin builder. Whatever starts a process, each role must recover the observations its workflow promises. Examples include an attributed report prefix, committed registrations and grant receipts, outstanding dispatches, held allocations, exposed decisions, and retained artifacts. A replacement must establish current authority at every guarded effect. Progress after a missed timer or lost notification requires an available authority, a willing worker, and a fair reconciliation path to the durable obligations. See the {bpref "durable-evaluation-journal"}[evaluation journal], {bpref "assignment-grant-recovery"}[grant recovery], and {bpref "recoverable-dispatch-refinement"}[dispatch recovery]. [Development process file](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/Procfile#L1-L10) [Darwin builder](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/darwin-modules/builder-module.nix#L173-L223)

The {ref "verification"}[Lean VM fixtures] supervise test producers, journal servers, and controllers with systemd to exercise selected restart paths. The current module bundle deploys Rust and Perl Hydra. A production NixOS module for the Lean services remains open.

## Legacy store transfers
%%%
tag := "legacy-store-transfers"
%%%

The jobset evaluator fetches inputs into the coordinator's Nix store and runs `nix-eval-jobs` there. The evaluator and queue runner use the same local store in the NixOS deployment. Evaluation writes derivations and registers roots. Ingestion records job names, derivation and output paths, and build metadata in PostgreSQL. The runner reads the actual derivation from the shared store when it schedules the build. Independent evaluator and runner stores would need a handoff for the derivation and its references. [Coordinator topology](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-manual/src/architecture.md#L14-L40) [Evaluation and roots](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/nix_eval_jobs.rs#L433-L450) [Build records](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/ingest.rs#L117-L145)

The runner resolves derivation inputs to concrete store paths and sends the derivation identity and a typed `Basic` derivation in `BuildMessage` over Hydra's `OpenTunnel` RPC. The builder asks `FetchRequisites` for the input paths available from the runner, checks and roots its local copies, and may try configured substitutes for source paths. `FetchPaths` transfers the remaining paths in that list. A cache-only input may still need substitution during realization. The builder passes the resolved derivation to its own Nix daemon's `buildDerivation`. This exchange uses Hydra's own gateway protocol. See {ref "candidate-nix-backends"}[candidate backends] for the separate `nix-grpc-store` interface. [Input resolution](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs#L908-L926) [Gateway RPCs](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto#L13-L26) [Build message](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto#L129-L145) [Worker staging](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L885-L988) [Cache substitution](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1456-L1468) [Daemon invocation](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L414-L430)

`FetchPaths` and the usual return path through `BuildResult` carry path metadata followed by compressed Nix archive (NAR) bytes. Each receiver imports paths into its daemon one at a time, so interruption can leave a partial transfer. The runner can publish outputs from its store to a configured destination. With presigned S3 uploads, the builder sends the NAR bytes directly to the destination. The runner still issues upload URLs, completes multipart uploads, and publishes cache metadata. Build logs and the `CompleteBuild` summary still use gRPC. [NAR framing](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto#L156-L180) [Sequential import](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/store-transfer/src/import.rs#L67-L105) [Configured destination](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-manual/src/architecture.md#L56-L69) [Direct upload reports](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1318-L1370) [Cache publication](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/server/grpc.rs#L881-L934)

The worker roots its inputs and outputs through a daemon connection for the build. A replacement topology needs to establish which exact artifacts and transitive references are usable when the worker consumes the inputs and when callers observe publication. A returned path identifies a candidate object. Any promise that callers can use it later also needs evidence of retention at the requested destination. See the {bpref "resolved-store-observation"}[destination observation] and {bpref "store-retention-versus-closure"}[retention law]. [Worker roots](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L512-L521)

# Web UI and Lean control plane
%%%
tag := "lean-web-deployment"
%%%

The deployment goal is a configurable `nix run` app that starts the site and Lean control plane together. Operators configure jobsets, evaluators, workers, artifact destinations, and persistence. Evaluation and realization can run on separate hosts. A scheduler uses current worker capability and accepted discovery evidence, so eligible builds can start while evaluation continues. See {bpref "report-materialization-contract"}[report registration], {bpref "scoped-grant-admission-loop"}[grant admission], and {ref "candidate-nix-backends"}[store and evaluator deployment].

The web layer submits jobset commands and reads evaluation, queue, and result observations through a service interface. A user can follow an attributed job report through admission to its outcome. Successful evaluation, successful realization, and availability at a destination are distinct observations. See {bpref "job-membership"}[membership], {bpref "recover-committed-completion"}[completion], and {bpref "resolved-store-observation"}[store observation].

## Running the web app

On Linux, use the following example with a locked local flake exporting `hydraJobs.ci.job`. Save it as `jobsets.json` and set `source` to the actual flake path.

```
{
  "jobsets": [
    {
      "project": "example",
      "name": "main",
      "enabled": true,
      "source": "path:/absolute/path/to/flake#hydraJobs",
      "evaluationArgs": ["--workers", "1", "--eval-store", "daemon", "--force-recurse", "--flake"],
      "selections": [{ "name": ["ci", "job"], "output": "out" }]
    }
  ]
}
```

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-web -- ./jobsets.json
```

Open `http://127.0.0.1:3000/`, select the jobset, and choose *Evaluate jobset*. Refresh its page to see evaluation status, each admitted output's realization status, and the successful output's store path. The optional arguments after the configuration file override the web and gateway ports, which default to 3000 and 8089. Both listeners bind to IPv4 loopback. The launcher supplies the pinned `iets` and Nix tools. Set `HYDRA_WEB_STATE_DIR` to choose where the web process keeps its local files. The first implementation reads and realizes derivations through the configured shared store.

The Perl app uses the `hydra-web-gateway` service to list jobsets, read their current observations, and submit triggers. With the local configuration above, the gateway keeps the latest run for each jobset in memory. A trigger during an active run returns the identity of the work already in progress. The {bpref "jobset-trigger-coalescing"}[coalescing law] states when evidence for that work can discharge another evaluation request under a stated policy.

Selected outputs can start when their accepted reports arrive. The run succeeds when evaluation succeeds and all configured selections are realized. A missing selected output fails this run, while proving absence in the evaluator's report still requires coverage. Recovering an accepted command after restart requires its durable association with the attributed evaluation and work.

The packaged `jobset-gateway` VM test passed. It submits triggers through the Perl site for two configured jobsets, checks a run identity from evaluation through completion, and checks both rendered results and artifact bytes. The separate {ref "verification"}[early dispatch fixtures] exercise realization while discovery continues.

## Worker store endpoints

A web configuration can supply a `workers` array. Each entry names a worker, its store endpoint, the supported `systems`, and its number of `slots`. The controller stages each accepted derivation's closure from the configured source store to its assigned worker's store, delegates the selected output to Nix, and checks that output at the worker. The pool limits work assigned within one gateway process. Publication elsewhere and reservation across gateway processes have separate contracts.

The `jobset-distribution` VM test passed with the packaged Nix 2.35.6 client and `nix-grpc-store-server` on two worker guests. It staged two derivations through `AddMultipleToStore` and realized them through `BuildDerivation` on different workers while evaluation remained open. The web UI reported each selected output and its worker. The fixture checked each selected output and dependency closure there and checked absence of that output at the controller and the other worker. Run the fixture with `nix build -L .#checks.x86_64-linux.jobset-distribution`.

## Realization worker app

Run `nix run .#hydra-realization-worker -- ./worker.json` to serve the Lean realization control protocol over native gRPC. An optional IPv4 `HOST:PORT` overrides `127.0.0.1:50070`. The configuration supplies a SQLite or PostgreSQL slot ledger and named profiles with `originStore`, `targetStore`, `derivationPath`, and `outputName`. Requests name a held profile and the grant that authorizes it. The service exposes binding, start, observation, revocation, completion, quiescence, and settlement. It delegates realization and closure inspection to Nix.

The `realization-worker-grpc` VM check drives the standalone worker over native Lean gRPC from a separate guest. The worker fetches signed inputs from a gRPC store, realizes the named output through its local Nix daemon, and replays the same guarded completion. A started attempt remains held without a whole-attempt quiescence observation. A separate loopback test races two starts and checks refusal of changed completion evidence and settlement of a revoked attempt that never started. The current web pool calls its configured Nix store endpoints. Wiring its controller to select and supervise the native worker-control service remains part of the distributed deployment.

# Remote evaluators
%%%
tag := "remote-evaluator-deployment"
%%%

## Evaluation worker app

Run `nix run .#hydra-evaluator-worker -- ./evaluator.json` on the evaluation host. The worker listens on `127.0.0.1:50060` by default. An optional IPv4 `HOST:PORT` selects its bind address. The configuration supplies a SQLite `journal` path and `profiles` with `key`, `source`, and `evaluationArgs`. The launcher supplies pinned Iets and SQLite executables. The worker reads the configured source and options for the requested profile. A controller supplies the profile key and attempt identity through the native gRPC start operation and reads committed pages by attempt and ordinal. The current app uses h2c with a trusted controller.

The worker records the profile, source, arguments, and evaluator executable with each attempt. The controller checks that binding against its expected profile before accepting the journal view. The operator supplies the stable input and evaluator environment for the judgment being made. An exact replay observes the existing binding without launching another producer. A restarted evaluator can serve its retained pages when it reopens the journal. Replacement of an abandoned producer needs a new authorized attempt.

The `evaluator-start` two-guest VM passed with an independent protobuf client. It exercised fresh and repeated starts, refused changed or unknown profiles, read a genuine Iets report while evaluation was open, and recovered the exact committed page after restarting the evaluator. The evaluator used its configured daemon store. The report service carries discovery observations. Workers obtain the derivations and input closure through their configured store endpoints.

## Connecting the web gateway

The optional `remote` web configuration chooses an evaluator `authority`, IPv4 `host`, and `port`, with a profile mapping for each configured jobset. The evaluator profile's source, arguments, and executable agree with the expected binding. The authority names the durable attempt and journal namespace. Preserve that identity and the journal when moving the endpoint. A SQLite or PostgreSQL `registry` supplies the gateway's trigger, registration, and completion records. The configured evaluator endpoint and the `tools.store` origin for derivation transfers serve separate roles.

The gateway registers each supplied trigger identity with its bound run and reuses that receipt on exact retry. It checks the remote journal binding and commits selected work registrations as reports arrive. Only a fresh guarded assignment permits a build in this controller. A recovered assignment without a terminal decision stays pending. A persisted terminal verdict can outlive the gateway's in-memory output details. Recovering the path and publication evidence requires a retained observation.

The `remote-jobset-gateway` VM exercised the browser form, evaluator, and realization store on three guests. It checked that a named output and its dependency were usable at the worker before evaluation closed. After replacing the gateway, it replayed the browser trigger, verified the same run identity, and observed one evaluator launch.

## Remote discovery correspondence

An agent can run the existing `iets` CLI beside its Nix daemon using a fixed effective input observation and evaluator context. Each accepted report must remain attributable to its invocation. If a replacement starts evaluation anew, give its result a distinct identity or establish that its reports extend the accepted prefix as one admissible discovery. Equal input keys can admit several incompatible discoveries. An eligible accepted report can support dispatch during evaluation. The worker may stage the derivation closure after assignment and establish its usability when consuming it.

The {bpref "single-job-controller"}[one-shot Lean controller] coordinates one evaluator and a local work task. A deployment that resumes discovery across process replacement needs durable invocation and report observations under the delivery contract.

The receiver can close a discovery once it has accounted for the occurrences promised by the delivery interface. An adapter for reordered delivery can identify occurrences by invocation and ordinal and close after accounting for the declared final range. If the adapter acknowledges a resumable cursor, its committed prefix must survive the covered failures at that cursor. A terminal message can arrive while the only valid report for job `b` is still in transit. The receiver must keep `b` unknown at that point and accept the report when it arrives under the same authority. A coverage certificate then specifies the scope in which a missing report establishes absence. Process exit and delivery accounting establish separate facts.

:::theorem "remote-discovery-refinement" (parent := "deployment-refinement") (uses := "accepted-report-prefix, job-membership, reference-closure, report-delivery-refinement")
Relate an execution with reordered, replayed, or interrupted report delivery to the accepted prefix for the assigned observation. Repeated delivery of one occurrence leaves its accepted answer unchanged. Reports that have lost authority for that invocation leave the accepted view unchanged. Show that the delivery evidence suffices to apply the abstract close with any independently justified coverage, and that dispatch of a known job can use the prefix while it remains open. Establish derivation closure usability at the store where the worker consumes it.
:::

:::proof "remote-discovery-refinement" (uses := "accepted-report-preservation")
Use the checked receiver projection after relating runtime deliveries and retained cursors to its steps. The deployment must justify source attribution, stable report identities, and any coverage certificate. For the `iets` adapter the proof also requires {bpref "iets-derivation-correspondence"}[derivation correspondence].
:::

# Replicated controllers

A deployment with two controllers can use a shared backend for conditional assignment and completion. A request generation identifies the request being resolved. An assignment limits which work may propose a decision for that generation, and an operation identity identifies a retry when the workflow promises the original receipt. Controllers can obtain authority through a fenced active/passive arrangement or claim work independently in disjoint scopes.

## Remote scheduling from short-lived controllers

A serverless invocation or an on-premises scheduled process can accept requests, reconcile pending work, or handle results. Evaluation and realization can run remotely in independent worker pools or draw from shared resources. Evaluation runs against its accepted input observation. An accepted report can justify realization before that evaluator finishes. Workers supply the process lifetimes and store capabilities required by their work. These examples assume a trusted transport for role, invocation, and assignment identities. See {bpref "early-job-admission"}[early admission] and {ref "candidate-nix-backends"}[candidate worker and store capabilities].

After a controller exits, a successor needs durable evidence for the observations the workflow promised. This can include outstanding jobset requests, attributable report positions and coverage, a committed resume cursor, current assignments and their work descriptors, retry receipts, and terminal decisions already exposed. A wake-up can prompt reconciliation against that evidence. Compare an assignment and record its accepted successor at the authority for its generation. Where evaluation and realization compete for a shared limit, check and install their reservations under the same capacity authority. Independent scopes can advance independently. An obsolete assignment can leave a worker running, so a bound on actual execution must count that work until it ends. See {bpref "scoped-reservation"}[scoped reservation] and {bpref "current-dispatch-keys"}[current dispatch inventory].

The current Lean sweep reads one inventory of already granted generations, rechecks each current dispatch, and bounds concurrent attempts within that invocation. The {bpref "selection-registration-interface"}[registration inventory] can recover accepted realization intents before their first grant. The {bpref "unit-reserved-completion-store"}[unit-slot ledger] can check and record one hold per successful grant across concurrent callers. Two sweeps can still start the same held assignment. A physical concurrency guarantee depends on the worker's authority to launch or adopt one execution for that hold, or on obtaining another charge for a distinct start. Integration with the scheduling policy and eventual service across controller loss remain deployment obligations. See {bpref "bounded-dispatch-reconciliation"}[the bounded reconciliation implementation].

A decision based on an attempt report must check the report's authority at the decision transition. A transition that incurs a dispatch or delivery obligation must leave enough durable evidence to recover that obligation after a covered failure. If a controller records an assignment without enough information to dispatch it and crashes before a separate enqueue, its replacement can leave the request stuck. An outbox committed with the assignment can preserve the obligation. Polling a committed assignment with the requisite work parameters and settlement evidence can recover the same obligation.

:::theorem "recoverable-dispatch-refinement" (parent := "deployment-refinement") (uses := "recoverable-dispatch, replay-unacknowledged-delivery, authority-and-capacity")
Relate a successful claim to one authoritative transition that incurs a recoverable dispatch obligation. Reconstruct outstanding dispatches from the durable projection after a covered failure, including a crash before the first send. Retrying one obligation preserves its authorized scope and its logical capacity reservation where promised. If an effect can succeed before its acknowledgment is recorded, establish that replay preserves the promised effect observation. Show eventual dispatch under explicit assumptions about authority availability, worker readiness, and fair retry.
:::

Hydra's builder can already send NAR bytes directly to an S3 endpoint. The controller still coordinates publication. On recovery, establish which derivation and output closures are available in each destination, retain their roots for the promised interval, and reconcile log and manifest publication. Staging immutable objects permits repeated transfers while the mutable publication is guarded separately. [Builder upload](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs#L1308-L1370) [Uploader recovery](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs)

A paused controller can send an old publication after a successor has published. Make the observation authoritative at a conditional pointer update over immutable staged artifacts, or have the destination enforce its own fencing token for the resource. Register the higher token before the new assignment takes effect at that destination. Validate the token and apply the mutable update in the same destination operation. A precheck in the controller leaves a window for a delayed request, and a write to the ledger alone leaves an external destination unaware of the successor. [Burrows, The Chubby lock service, section 2.4](https://www.usenix.org/legacy/event/osdi06/tech/full_papers/burrows/burrows_html/index.html)

:::definition "destination-publication-authority" (parent := "deployment-refinement") (lean := "Hydra.Fencing.State, Hydra.Fencing.State.install, Hydra.Fencing.State.publish")
The state of one mutable destination records its authorized epoch and the value visible to readers. An authority install advances the epoch monotonically. A guarded publication updates the observed value only when its epoch equals the installed epoch. The model treats authority installation as a trusted destination operation.
Release order is a separate promise. A delayed publication under the current epoch can still replace a newer release. A policy that promises monotone releases needs the destination to compare the releases when it updates the pointer.
:::

:::theorem "stale-publication-preserves-state" (parent := "deployment-refinement") (uses := "destination-publication-authority") (lean := "Hydra.Fencing.State.stale_after_install")
Once a destination installs an epoch, a publication with an older epoch leaves its entire state unchanged after any finite sequence of authority installs and guarded publications.
:::

:::theorem "precheck-does-not-fence" (parent := "deployment-refinement") (uses := "destination-publication-authority") (lean := "Hydra.Fencing.precheck_does_not_fence")
An earlier check can authorize an old assignment. After a successor installs its epoch and publishes a different value, the old assignment's delayed unconditional write can change the observed value. Applying that write through the destination's guard preserves the current state.
:::

:::theorem "replicated-controller-refinement" (parent := "deployment-refinement") (uses := "guarded-outcome-refinement, recoverable-dispatch-refinement, completion-session-refinement, artifact-publication")
Interpret the observations made through replicas as legal request histories and destination observations at their declared scopes. After a replacement assignment takes effect, a delayed report from the old assignment leaves terminal decisions unchanged. Once a successor's fence is installed at an external destination, delayed publication under the old fence leaves the current published value unchanged. Check any additional shared invariant across those scopes. Progress requires an available authority and destination, reconnection, and fair retry or polling. A deployment that survives replacement of the persistence authority additionally needs the {bpref "database-failover-refinement"}[authority promotion refinement].
:::

:::proof "replicated-controller-refinement" (uses := "stale-publication-preserves-state, guarded-completion-preserves-decisions")
Relate effective destination transitions and guarded decisions to their respective models. Show that the deployed transactions and external destination checks preserve the needed relations through retries and replacement. Apply the proved preservation laws only after establishing these correspondences.
:::

The completion VM fixture kills a controller after its terminal decision commits and before it replies, then recovers through a fresh process using PostgreSQL or SQLite. It also runs the {bpref "postgres-guarded-completion"}[guarded PostgreSQL adapter] on two controller guests. Two claims contend for the same row and produce one grant. Two further cases run the old worker's resolution and a replacement assignment in each lock order. Resolution first fixes the terminal decision. Replacement first makes the old report stale.

The native gRPC restart scenario interrupts a committed grant's reply and recovers the original receipt and current dispatch from a fresh server process using the same PostgreSQL writer. This exercises the {bpref "postgres-recoverable-grants"}[recoverable grant adapter] with real protobuf requests. The {bpref "completion-session-refinement"}[session refinement] and database promotion proof remain open.

Remaining deployment tests include a stale publication after a successor installs the destination fence, writer failure and promotion, and a worker crash after an external effect but before its acknowledgment is recorded. A remote evaluator test can deliver terminal status before a report gap closes, then replay the missing occurrence through a replacement receiver. Check that ready jobs can start early and that absence requires accounting for the certified scope.

# What needs shared authority

Coordinate changes that jointly determine an observation promised to callers. Examples include one terminal decision per request generation, a release pointer shared by readers, and a quota promised across workers. Partition by request, jobset, or destination where operations commute in their state effects and preserve allowed replies and shared invariants. Different storage keys can still participate in one quota or release condition.

Two controllers can each see a pending generation and acknowledge different terminal decisions. Neither order of those acknowledgments fits the {bpref "sequential-completion-history"}[completion history]. Reserving the last slot in each of two independent pools satisfies both capacity bounds. If those same jobs compete for one shared slot, both grants together violate {bpref "authority-and-capacity"}[the capacity contract]. The bound's scope determines which grants require coordination, even for jobs with independent completion histories.

An evaluator can work from its own input snapshot and replay accepted reports for its invocation. Sharing realization work for the same derivation is optional where separate attempts yield allowed observations. A reuse decision must account for freshness, trust, and any promised cost or attempt attribution. Immutable artifact replicas and caches may have different contents. Establish usability at the requested destination, and coordinate updates to its current pointer under the release policy.

Under the {bpref "notification-contract"}[notification contract], a missed wake-up can delay a reconciliation. A promised obligation remains recoverable. After a send with an uncertain acknowledgment, a replacement may see an obligation as pending even when the receiver already performed its effect. An idempotent effect or stable identity that the receiver can reconcile lets the successor preserve the desired observation on retry. A workflow that exposes intermediate states must preserve the promised observations at those states, including after a crash.

A deployment can make each controller host replaceable while keeping a logical authority for each shared invariant. Specify what callers can observe during failover, which exposed decisions survive within the covered fault model, and under which recovery and connectivity assumptions outstanding work progresses.

# Candidate evaluator stores and realization services
%%%
tag := "candidate-nix-backends"
%%%

An evaluation can register its derivation in one store, a worker can realize it in another, and a caller can request a usable result at a third. Each handoff needs evidence for the selected object identities and their references. Backend names and URLs locate possible objects. A stable root may still refer to an address that resolves to different artifacts in two stores. Publication needs a coherent observation of the accepted closure at the requested destination. See {bpref "resolved-store-observation"}[the destination model] and {bpref "job-output-to-store"}[the end-to-end obligation].

## nix-grpc-store

The Linux flake packages `nix-with-grpc-store` and `nix-grpc-store-server` for the pinned Nix version. The web launcher uses the client so a `workers` entry can name a `grpc://` store endpoint. The store service runs next to the Nix daemon that imports, realizes, and serves the closure. The pinned client validates static input and output requirements before delegating the build. It can report sibling outputs alongside the requested one. Hydra checks the reported paths and projects the selected name in its response. [Pinned farm client](https://github.com/Mic92/nix-grpc-store/blob/1136edcf65413ab721385ed599b11e79e291dacc/src/client/build.cc#L636-L668)

The direct store offers a Nix worker-protocol tunnel and separate RPCs for path queries, bulk imports, and NAR downloads. Protobuf envelopes carry Nix worker-protocol records in several RPCs. The farm places ready derivations on compatible workers through scheduling and build RPCs. Its client requires statically known paths and rejects nested derived path requests and floating content-addressed outputs. Its build server also enforces static output paths. An assignment or cached verdict needs separate evidence for Hydra's caller-visible request history and destination. [Wire records](https://github.com/Mic92/nix-grpc-store/blob/266a14c824a677f9e6abd9abcf7ffdb043152792/proto/nix_remote.proto#L23-L72) [Store and scheduling RPCs](https://github.com/Mic92/nix-grpc-store/blob/266a14c824a677f9e6abd9abcf7ffdb043152792/proto/nix_remote.proto#L134-L159) [Farm's static paths](https://github.com/Mic92/nix-grpc-store/blob/266a14c824a677f9e6abd9abcf7ffdb043152792/src/client/build.cc#L718-L736) [Dynamic request rejection](https://github.com/Mic92/nix-grpc-store/blob/266a14c824a677f9e6abd9abcf7ffdb043152792/src/client/build.cc#L829-L838) [Worker admission](https://github.com/Mic92/nix-grpc-store/blob/266a14c824a677f9e6abd9abcf7ffdb043152792/src/daemon/main.cc#L929-L964)

The farm rebuilds work placements after scheduler loss and can briefly run the same derivation twice. When another build already published a path, the publisher adopts the cache's copy. This matters for input-addressed builds that disagree on the bytes at a path. Hydra's attribution must follow the accepted artifact, including when the caller permits reuse. [Farm restart](https://github.com/Mic92/nix-grpc-store/blob/266a14c824a677f9e6abd9abcf7ffdb043152792/docs/farm.md#L74-L96) [Cache reconciliation](https://github.com/Mic92/nix-grpc-store/blob/266a14c824a677f9e6abd9abcf7ffdb043152792/src/daemon/main.cc#L172-L198)

The import implementation registers paths individually before optional cache publication. An interruption after registration begins can leave a valid subset of the closure. The server applies Nix's acceptance checks to writes from its constrained role. Session roots can expire or be lost when their daemon connection closes. An adapter must establish coherent usability in the named destination after failure and justify any promised lifetime. [Import and publication](https://github.com/Mic92/nix-grpc-store/blob/266a14c824a677f9e6abd9abcf7ffdb043152792/src/daemon/main.cc#L478-L541) [Trust model](https://github.com/Mic92/nix-grpc-store/blob/266a14c824a677f9e6abd9abcf7ffdb043152792/README.md#L170-L220) [Session roots](https://github.com/Mic92/nix-grpc-store/blob/266a14c824a677f9e6abd9abcf7ffdb043152792/src/daemon/session-roots.hh#L24-L112)

## nix-tarmac and iets

Tarmac plugs into Nix as a tarball fetch cache and as the persistent `tarmac://` evaluation store. The fetcher aims to preserve Nix's tree hash. The store's pack records derivations and sources, reports their Nix references, and lets external Nix copy them into the build store. Its upstream test checks that the derivation starts absent from that store and the subsequent build succeeds. Tarmac's cache has its own retention policy. The separate build store supplies the realization registry and observations of realized outputs. [Tarmac fetch cache](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L7-L17) [Evaluation store and retention](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/README.md#L54-L97) [Derivation references](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/plugin/store.cc#L322-L353) [Realization operations](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/plugin/store.cc#L515-L525) [Upstream fixture](https://github.com/Mic92/nix-tarmac/blob/c1ab570b5925b1bf6b682e508d5e649e9ffceff1/tests/e2e.sh#L80-L122)

`iets eval-jobs` supplies discovery and registers instantiated jobs through a Nix worker connection while evaluation continues. The pinned instantiator requires a worker-protocol store, such as its local daemon. Separately, `iets plumbing build` accepts an existing derivation with named outputs and has a native gRPC farm client. That path depends on a compatible farm server and an available input closure. Its adapter correspondence remains open. Tarmac's evaluation store is available through its Nix plugin. [Instantiation](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/src/jobs/instantiate.rs#L43-L81) [Evaluation store options](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/commands.md#L602-L609) [Existing derivations](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/plumbing.md#L198-L222) [gRPC build sequence](https://github.com/numtide/iets/blob/1e5aae36bbc046f0d4086df95aea6ef60da50c3a/docs/reference/builders.md#L229-L282)

A focused check ran the pinned `iets plumbing build --no-build` client against the packaged gRPC store. It copied a three-path derivation closure with matching NAR bytes and hashes. Replaying the request uploaded nothing and the selected output remained unbuilt. The web launcher uses the pinned Nix client for staging and realization.

## Binary cache and reusable transfer code

Harmonia serves Nix store metadata and NAR reads over HTTP and can sign the metadata. It can supply a worker's read-side substitution or serve an already published output. A worker still needs an import and realization endpoint. Hydra's Rust `store-transfer` library handles NAR import and export through a daemon. The existing builder and queue runner call it under their own protocol. Exposing it to Lean independently would require a standalone service and a correspondence for its acceptance and failure behavior. [Harmonia cache](https://github.com/nix-community/harmonia/blob/2c3ebef1db50e1c28e90d0bf463718a87ad4a616/README.md) [Hydra transfer library](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/store-transfer/src/lib.rs)

The local two-store scenario starts with an evaluator's daemon store and a separate build store in the same Nix namespace. It stages the derivation closure, builds one named output in the target, and checks the target closure while evaluation remains open. The candidate comparison is based on pinned source. Vendor conformance tests still need to exercise a missing transitive reference, interrupted or asynchronous transfer, mismatched signature policy, and a selected output unknown until realization. A candidate can handle an unsupported realization by returning an explicit refusal or using a compatible worker as allowed by the request.

# Hosted and on-premises examples

The examples pair components by the obligations they could implement. Each deployment still needs the indicated durability, replay, visibility, or execution assumptions.

* *History and failover.* An RDS PostgreSQL Multi-AZ writer and PostgreSQL managed by Patroni are examples of the same SQL interface under different promotion policies. Verify the candidate's commit visibility and exclusion of the old writer. Patroni defaults to asynchronous replication, so the required durability depends on its synchronous settings and the covered failures. [RDS Multi-AZ instances](https://docs.aws.amazon.com/AmazonRDS/latest/UserGuide/Concepts.MultiAZSingleStandby.html) [Patroni replication modes](https://patroni.readthedocs.io/en/latest/replication_modes.html)
* *Wake-ups.* Standard SQS, RabbitMQ quorum queues, and polling can prompt reconciliation. SQS may redeliver out of order, and a RabbitMQ consumer can receive a message again after losing its acknowledgment. Recover promised work from the durable state that determines outstanding obligations. Messages can identify what to re-read. [SQS standard queues](https://docs.aws.amazon.com/AWSSimpleQueueService/latest/SQSDeveloperGuide/standard-queues.html) [RabbitMQ quorum queues](https://www.rabbitmq.com/docs/quorum-queues)
* *Workflow supervision.* Step Functions Standard, self-hosted Temporal, or an ordinary worker loop can supervise selected workflows, such as polling a durable completion or retrying publication. A workflow engine's execution guarantee applies within its own contract. Hydra's database commits and external effects still need their own replay rules. [Step Functions workflow types](https://docs.aws.amazon.com/step-functions/latest/dg/choosing-workflow-type.html) [Self-hosted Temporal](https://docs.temporal.io/self-hosted-guide)
* *Compute.* EC2 instances and on-premises Linux VM pools can run Nix agents with local daemon, store, and sandbox access. A Lambda handler can perform a short, idempotent reaction such as requesting reconciliation. The long-lived evaluation and realization agents provide the process and store lifecycles described above. [EC2 instances](https://docs.aws.amazon.com/AWSEC2/latest/UserGuide/concepts.html) [Lambda quotas](https://docs.aws.amazon.com/lambda/latest/dg/gettingstarted-limits.html)
* *Artifact bytes.* Amazon S3 and Garage can host NARs through the S3 API. Check the required upload, signing, and read behavior per backend. Hydra's existing overflow-store fixture uses Garage with replication factor one, supplying evidence for the exercised S3 operations. [Garage S3 compatibility](https://garagehq.deuxfleurs.fr/documentation/reference-manual/s3-compatibility/) [Hydra overflow-store test](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-tests/s3-overflow.nix#L63-L84)
