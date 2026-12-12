# Hydra: architecture, implementation, and operational semantics

**Repository:** [NixOS/hydra](https://github.com/NixOS/hydra)  
**Source revision:** [`2485b9e7dee7fc9664166f2c9bfb4887562eec97`](https://github.com/NixOS/hydra/commit/2485b9e7dee7fc9664166f2c9bfb4887562eec97) (2026-12-10, 17:41 UTC)  
**Scope:** Upstream architecture at this revision, not the configuration of a particular Hydra installation. Source-level analysis; no local checkout, compilation, runtime tests, or performance measurements. The appendix records the inspected files and their Git blob identities. References are pinned to the same revision throughout.

## 1. Executive summary

Hydra is a database-coordinated CI system specialized for Nix. Its core is a centralized scheduler for a shared, dynamically extensible graph of Nix derivations, backed by a distributed fleet of execution agents. Its evaluator converts source-level jobset definitions into logical build requests; the scheduler turns those requests into actual work; builders delegate execution to Nix daemons. PostgreSQL retains CI state, provenance, and realization history, while Nix stores and binary caches contain the actual computational inputs and outputs.

The implementation is a hybrid of Rust and Perl. The Cargo workspace contains five Rust service crates (`hydra-evaluator`, `hydra-queue-runner`, `hydra-builder`, `hydra-ad-hoc`, and `hydra-ws`), plus shared libraries. The web application, notification service, plugin interfaces, input-fetching helper, and garbage-collection root management retain substantial Perl implementations. Rust services use Harmonia for Nix store types, derivation parsing, NARs, realization records, and daemon protocol operations.

The central architectural property is that Hydra separates **the declaration of desired work, the scheduling of work, the execution of work, and the availability of results**. These layers have distinct state and identity. A logical CI build need not cause an execution; one execution can satisfy multiple logical builds; a completed build need not have an available artifact; an unresolved derivation can acquire new dependency identities at runtime.

The optional experimental `hydra-ad-hoc` service demonstrates that Hydra's realization subsystem is useful independently of jobset evaluation. It accepts selected Nix daemon requests and schedules them through the same infrastructure. It is not a complete general-purpose Nix daemon replacement.

Sources: [Cargo workspace](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/Cargo.toml), [NixOS module composition](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/default.nix), [development process topology](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/Procfile), [ad hoc service entry point](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/main.rs).

## 2. System architecture

```mermaid
flowchart TD
    S[Source repositories / flake references] --> E[hydra-evaluator]
    E --> F[Perl input-fetching helper]
    E --> N[nix-eval-jobs]
    N --> DS[Controller Nix store]
    E --> PG[(PostgreSQL)]
    A[Nix client] --> AH[hydra-ad-hoc]
    AH --> PG
    AH --> DS
    UI[hydra-server / REST] <--> PG
    PG --> QR[hydra-queue-runner]
    QR --> PG
    QR <--> DS
    QR <-->|gRPC tunnel and RPCs| B1[hydra-builder 1]
    QR <-->|gRPC tunnel and RPCs| B2[hydra-builder 2]
    B1 --> D1[Local Nix daemon and store]
    B2 --> D2[Local Nix daemon and store]
    QR --> C[(Binary cache / optional overflow)]
    B1 -. optional direct upload .-> C
    B2 -. optional direct upload .-> C
    C -. substitution .-> D1
    C -. substitution .-> D2
    PG --> NT[hydra-notify]
    PG --> WS[hydra-ws]
    PG --> GC[hydra-update-gc-roots]
    GC --> DS
```

This diagram describes logical interfaces and data flow, not a mandated physical deployment. In particular, builders initiate the tunnel; the arrow between scheduler and builder does not imply an inbound worker service. The controller and evaluator can share a store, and a binary cache is an optional deployment choice.

| Component | Language / interface | Primary responsibility | State it owns or manipulates |
|---|---|---|---|
| `hydra-evaluator` | Rust / SQLx / subprocesses | Schedule and run jobset evaluations, ingest results | Running evaluations, resolved inputs, evaluation membership |
| `nix-eval-jobs` | External Nix evaluator | Discover jobs and instantiate derivations | Nix evaluation state, derivation paths |
| `hydra-fetch-input` | Perl helper | Resolve plugin-provided input types | Fetch results and input lifetime roots |
| `hydra-queue-runner` | Rust / gRPC / REST / SQLx | Expand dependency graph, dispatch and reconcile work | Steps, runnable queues, assignments, jobset usage, upload coordination |
| `hydra-builder` | Rust / gRPC / Nix daemon protocol | Import inputs, execute resolved derivations, publish outputs | Worker-local active jobs, transfer state, temporary GC roots |
| `hydra-ad-hoc` | Rust / Nix daemon protocol / SQLx | Submit realization requests without jobset evaluation | Client waiters, hidden jobset, ad hoc submissions |
| `hydra-server` | Perl / Catalyst / DBIx::Class | Web application, management, HTTP API, artifact and log access | Web/session state, CI database records |
| `hydra-notify` | Perl / PostgreSQL events | External integration and plugin lifecycle hooks | Plugin retry records |
| `hydra-ws` | Rust / WebSocket | Live build and step event distribution | Client connections and subscriptions |
| `hydra-update-gc-roots` | Perl / Nix store | Reconcile retention policy with physical roots | GC root links |
| PostgreSQL | Relational database | Durable logical state, history, and wakeup signals | Projects, jobsets, evaluations, builds, steps, realization mappings |
| Nix daemon / stores | Nix protocol | Store validity and actual realization semantics | Derivations, source paths, output paths and closures |
| Binary cache | NAR/narinfo, S3 or other configured store interfaces | Artifact reuse and distribution | Serialized store objects and metadata |

There are two distinct scheduling problems: evaluation scheduling (when and which source snapshots to evaluate) and realization scheduling (which eligible derivations to execute and where). Their concurrency, state, and failure modes are largely independent.

Sources: [Cargo.toml](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/Cargo.toml), [Procfile](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/Procfile), [modules](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/default.nix), [queue runner entry point](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/main.rs), [gRPC definition](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto), [Perl application](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra.pm).

## 3. Domain model and identity

Hydra's relational model starts with projects, jobsets, and evaluations. A project groups jobsets; a jobset defines the sources and expression to evaluate, evaluation policy, and scheduling shares; an evaluation describes a particular resolved input snapshot and its discovered jobs.

A **job** is a named output of evaluation. A **build** is a logical CI record associated with a job and potentially several evaluations. A **step** is a derivation in the scheduler's shared execution graph, while a persisted `BuildSteps` row represents recorded execution or substitution history in the context of a logical build.

```mermaid
 erDiagram
    PROJECTS ||--o{ JOBSETS : contains
    JOBSETS ||--o{ JOBSETEVALS : evaluated_as
    JOBSETS ||--o{ BUILDS : owns
    JOBSETEVALS ||--o{ JOBSETEVALINPUTS : records
    JOBSETEVALS ||--o{ JOBSETEVALMEMBERS : includes
    BUILDS ||--o{ JOBSETEVALMEMBERS : appears_in
    BUILDS ||--o{ BUILDOUTPUTS : has
    BUILDS ||--o{ BUILDSTEPS : records
    BUILDSTEPS ||--o{ BUILDSTEPOUTPUTS : records
    BUILDS ||--o{ BUILDPRODUCTS : publishes
    BUILDS ||--o{ BUILDMETRICS : measures
```

Selected relationships only; see the SQL schema for all keys, constraints, triggers, and indexes.

### 3.1 Distinct equivalence relations

| Layer | Key or comparison | Consequence |
|---|---|---|
| Evaluation skip | Most recent input hash and applicable locked flake reference | Coarse jobset-level reuse |
| Build inheritance | Previous evaluation, jobset, job name, first output name and path (or derivation path if unknown) | History-sensitive logical identity |
| In-memory step interning | Derivation store path | Cross-jobset shared dependency graph |
| Resolved derivation | Concrete derivation after resolving symbolic input outputs | Execution identity can differ from original derivation |
| Worker assignment | UUID plus worker identity | Correlates one attempt with status and completion |
| Persisted step | `(build, stepnr)` | Historical records are not globally normalized by derivation |
| Realization | Derivation and output name mapped to concrete store path | Supports outputs not known before realization |
| Store object | Store path plus validity/content metadata | Determines whether an input/output is available in a particular store |

Logical builds deliberately incorporate publication history. An A→B→A source transition can create three build records even when the final derivation equals an earlier one. A matching output can also cause an existing build record to be repointed to a different derivation and marked unfinished. Consequently, an evaluation's membership relation does not imply every referenced build record is an immutable provenance object.

This separation is essential for understanding both reuse and failure propagation. Nix store paths are not simply a universal hash of computation semantics: input-addressed, fixed-output, and content-addressed derivations have different identity properties. Hydra exploits the identities that the store exposes rather than proving semantic equivalence of arbitrary computations.

Sources: [schema](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/sql/hydra.sql), [ingestion](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/ingest.rs), [inheritance and repointing SQL](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/queries.rs), [step interning](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step.rs), [realization resolution](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/connection/resolve.rs).

## 4. Evaluator

### 4.1 Scheduling and input resolution

`evaluator.rs` is an asynchronous jobset scheduler. It loads eligible jobsets from the database, tracks active evaluations and their concurrency slots, reacts to notifications, and computes wakeup times. The candidate ordering prioritizes trigger time, previous check time, then jobset ID. It tracks per-jobset exclusion separately from global concurrency; follow-up bookkeeping can free an evaluation slot while the jobset remains marked active.

`evaluate.rs` orchestrates a single evaluation. Inputs are fetched or resolved before the core evaluation transaction. For a plugin-defined input, `fetcher.rs` lazily starts a helper process (`hydra-fetch-input`), sends JSON requests over stdin, and reads replies over stdout. One worker is reused within the evaluation. The helper is kept alive until the evaluation no longer needs its temporary store roots. Flake inputs are separately locked using `nix flake metadata --refresh --json`.

This is an orchestration service, not a Rust implementation of Nix language semantics.

### 4.2 Whole-jobset evaluation avoidance

The evaluator constructs an input hash from the legacy expression location and serialized input arguments. It compares that hash against the latest evaluation, checks `forceeval`, and, for a flake, checks the locked reference. A match can skip calling the Nix evaluator. This is a latest-snapshot comparison, not a fine-grained incremental evaluation graph.

For flake evaluation the command explicitly disables the Nix flake evaluation cache. The code explains this in terms of SQLite lock contention among workers and limited expected reuse for a revision. That rationale is not a benchmark or an argument against an alternative incremental evaluator.

### 4.3 Job discovery

The command generator supports legacy expressions and flakes, selecting `hydraJobs` or `checks` for a flake. It sets worker count, worker memory limit, job limit, recursion options, and metadata/constituent extraction. Import-from-derivation can be disabled by configuration. The subprocess emits JSON lines describing jobs or errors.

The evaluator clears `NIX_PATH`, releases its pooled database connection while `nix-eval-jobs` runs, and retains only metadata relevant to Hydra. It still stores the decoded results in `Vec<Job>` before ingestion. Therefore the result collection grows with job count; line-by-line subprocess reading does not imply bounded-memory streaming ingestion. Decode failures are warned about and omitted, while a nonzero subprocess exit fails evaluation.

### 4.4 Transactional ingestion

`ingest.rs` compares each discovered job with its predecessor. It can inherit a previous build, insert a new build and output rows, repoint an existing build, associate builds with evaluations, and record aggregate constituent relationships. Aggregate aliases are canonicalized by shortest job name, then alphabetical order.

The core records and relevant notifications are written within a transaction with serialization-retry handling. Build inheritance uses the previous applicable evaluation rather than an unrestricted search over all historical builds. The SQL compares the first output; if a concrete path is absent, it compares the derivation. Repointing clears completion status and changes `drvpath` under ordered row locks.

Marking builds current is separate: `queries.rs::mark_current` performs batched updates outside the core transaction. This limits lock contention against the queue runner; comments describe the cost for jobsets with roughly 100,000 builds. It also means observers may encounter a transitional `isCurrent` projection. The evaluator preserves per-jobset exclusion until the follow-up ends, and later cached evaluations can repeat the follow-up.

```text
schedule jobset → fetch inputs / lock flake → compare evaluation identity
                                       ├── same: record cache event / follow-up
                                       └── changed: nix-eval-jobs → Vec<Job>
                                                       → ingestion transaction
                                                       → current-build follow-up
```

The three different types of reuse here are input-snapshot avoidance, logical build inheritance, and subsequent store substitution. None implements dependency tracking within Nix evaluation itself.

Sources: [evaluator scheduler](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluator.rs), [evaluation orchestration](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluate.rs), [input helper](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/fetcher.rs), [command construction and parser](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/nix_eval_jobs.rs), [ingestion](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/ingest.rs), [queries](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/queries.rs).

## 5. Queue runner

The queue runner is the control plane of distributed realization. Its `State` aggregates store access, database access, build and jobset state, graph interning, machine registration, runnable and scheduled queues, output publication, metrics, and dispatch signaling. Its entry point starts monitor, dispatch, uploader, copier, upload-completion, and configuration-reload tasks; a fixed-output checker is optional. It exposes separate REST and gRPC listeners.

### 5.1 Graph representation

The scheduler interns live `Step` objects by derivation store path. `Steps` contains a map from `StorePath` to `Weak<Step>`. Strong forward dependencies keep prerequisites alive; weak reverse dependencies and weak references to top-level builds avoid ownership cycles. Builds hold their top-level steps. This representation permits shared subgraphs and reference-count-based reclamation.

For an edge u→v meaning v depends on u, v maintains a strong reference to u, while u maintains a weak reverse edge to v. A reverse edge can carry dynamic output-name information. A step also retains its associated jobsets, metadata needed for scheduling, atomic status/priority fields, and an optional path-resolution state. The full derivation can be re-read at realization time instead of retained in every graph node.

```mermaid
flowchart BT
  D[Bootstrap drv] --> X[Shared compiler drv]
  D --> Y[Shared library drv]
  X --> A[Package A drv]
  X --> B[Package B drv]
  Y --> B
  Y --> C[Package C drv]
  A --> BA[Logical build A]
  B --> BB[Logical build B]
  C --> BC[Logical build C]
  B --> BD[Another logical build requesting B]
```

A graph node is not a historical execution record. If multiple jobs request the same derivation simultaneously, they can attach to the same live step. Completed dependencies may never require an active graph node to execute. Nodes can be reclaimed and reconstructed later.

### 5.2 Demand-driven graph expansion

The queue monitor queries unfinished builds, reads `.drv` files using Harmonia's ATerm parser, and checks recorded failures and output availability. `create_step` interns a step and only recursively visits input derivations if its outputs are incomplete and it has no cached previous failure. Existing steps are rechecked rather than recreated indiscriminately.

Recursive ingestion spawns tasks for dependencies and uses bounded prefetch concurrency. This avoids exhausting database connections and prevents deeply nested recursive future polling from overflowing a worker stack. The code uses a per-level buffered stream and a shared bound for prefetches; the overall graph traversal is still workload-dependent.

The graph explicitly distinguishes four availability outcomes:

| Outcome | Scheduling consequence |
|---|---|
| Complete | Can mark the step finished without executing it |
| Incomplete | Recursively discover prerequisites and execute when eligible |
| PendingUpload | Locally available but waiting on publication attempt for builder access |
| PendingCopy | Available in an overflow store but needs copy to the appropriate destination |

There is a separate previous-failure path. The uploader's completion signal is sent even on upload failure, intentionally permitting dependent workers to try obtaining inputs themselves rather than waiting indefinitely. Hence the publication gate is not an unconditional proof of remote artifact availability.

Sources: [step structures and tests](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step.rs), [graph creation, availability and dispatch](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs), [uploader](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs).

### 5.3 Runnable queues and scheduling order

`Queues` maintains shared job maps, a scheduled map keyed by derivation, and system-specific vectors of weak references to `StepInfo`. A runnable step has no unsatisfied forward dependencies and has completed graph initialization. The dispatcher drains newly runnable steps, periodically scans existing graph state, adds them to queues, and processes eligible jobs. It skips scheduled, finished, and backoff-delayed steps. Failure to match required features does not necessarily prevent trying later jobs; capacity exhaustion can terminate useful scanning for that system.

The ordering key, in ascending lexicographic order, is

```
(-global_priority, normalized_usage, -graph_weight, -local_priority, oldest_build_id)
```

The graph weight is 0 for `Legacy`, the direct reverse-dependency count for `WithRdeps`, or the longest unfinished reverse-dependency chain in number of steps for `WithCriticalPath`. The default step policy is `WithRdeps`. The critical-path computation is iterative, memoized during traversal, and throttled to at most one computation per 60 seconds. It does not estimate actual build duration.

The key is a snapshot, not a continuously maintained heap ordering. The vector is sorted when new jobs are inserted, and a configuration change can force a sort. Changes to the underlying statistics do not automatically reorder existing entries. The dispatch loop can update usage and critical-path values without explicitly re-sorting each backlog. Therefore a workload with a stable queue and changing priorities deserves a targeted test.

The order is local to a system-specific queue, and machine eligibility can override the apparent order. It is not a global optimum or a guarantee of starvation freedom.

Sources: [comparator and tests](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step_info.rs), [queue implementation](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/queue.rs), [graph weights](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step.rs), [dispatch loop](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs), [configuration](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/config.rs).

### 5.4 Jobset resource accounting

Jobset usage is based on recorded build-step elapsed seconds over a nominal 24-hour window, divided by configured scheduling shares. A shared step uses the minimum normalized usage of its associated jobsets; global priority outranks that criterion. This is a historical weighted priority heuristic rather than weighted fair queuing with a proven allocation guarantee. It does not account directly for consumed CPU-core seconds, accelerator time, or per-job memory demands.

A concrete accounting inconsistency exists in the inspected implementation: historical durations are stored in a map keyed solely by second-resolution start time, while every duration is added to a running sum. For multiple steps starting within the same second, insertion overwrites a previous map entry but preserves its contribution to the sum. When the timestamp expires, only the final mapped duration is subtracted. The invariant between the sum and the history map is violated. Database reconstruction also feeds individual rows into this operation without grouping timestamps. A regression test should check both reconstruction and expiration, with collisions and duplicate records. The SQL also selects the window by stop time while pruning uses start time; long-running steps crossing that boundary warrant explicit specification.

Sources: [jobset accounting](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/jobset.rs), [timestamp definition](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/lib.rs), [history query](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/connection/jobsets.rs), [shared-step share selection](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step.rs).

### 5.5 Machine selection and capacity

A machine advertises systems, supported and mandatory features, maximum jobs, speed factor, CPU count, BogoMIPS, and other metadata. Periodic pings update load, pressure-stall information, storage space, memory usage and transfer counters. An eligible machine must satisfy system and feature constraints, and the chosen capacity policy. For ordinary systems, suitable machines are selected by lowest assigned-jobs/max-jobs ratio; their configured performance score breaks ties. The special `builtin` system searches the machine UUID map, so the sorted-list score tie-break does not necessarily apply.

| Capacity policy | Gate |
|---|---|
| `Static` | Current assignments < maximum jobs |
| `Dynamic` | CPU/memory/I/O PSI thresholds, or load-average fallback when CPU PSI is unavailable |
| `DynamicWithMaxJobLimit` | Both dynamic and static gates |

All modes check the outbound message channel and available build-directory/store capacity. Dynamic mode is feedback-based admission, not a prediction of an individual derivation's resource demands. In particular, a GPU requirement can be encoded as a feature, but feature matching is not a GPU-memory admission controller.

Performance scores are configurable as speed factor only, speed factor × CPU count, or speed factor × CPU count × max(BogoMIPS, 1). There is a deployment-specific default distinction: the Rust enum defaults to `BogomipsWithSpeedFactor`, whereas the upstream NixOS queue-runner module specifies `SpeedFactorOnly`. Both select `Static` capacity and `WithRdeps` step ordering by default. Actual configuration must be inspected before assigning an operational policy to an instance.

Sources: [machine model and selection](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/machine.rs), [Rust defaults](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/config.rs), [NixOS module defaults](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix), [wire fields](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto).

## 6. Worker protocol and realization

`hydra-builder` is a worker agent rather than a new Nix implementation. It initiates a persistent bidirectional gRPC tunnel to the queue runner, registers a machine identity, and emits periodic health/resource reports. The controller sends build assignments, aborts and configuration updates through that tunnel. Independent RPCs transfer logs and artifacts and report status.

| RPC family | Responsibility |
|---|---|
| `CheckVersion`, `OpenTunnel` | Version checking, worker registration, control channel |
| `BuildLog`, `BuildStepUpdate`, `CompleteBuild` | Log stream, lifecycle status, completion |
| `FetchRequisites`, `HasPath`, `FetchPaths` | Determine and transfer input paths |
| `BuildResult` | Stream outputs into the controller-side store |
| `RequestPresignedUrl`, `RequestMultipartParts`, `NotifyPresignedUploadComplete` | Optional direct object-store upload protocol |

An assignment includes an execution UUID, original derivation path, resolved `BasicDerivation`, and limits such as build time, silent time, log size, and output size. The worker obtains prerequisites, substitutes or imports missing paths, creates a daemon connection with the appropriate options, and invokes `build_derivation`. It records output path metadata, enforces NAR size limits, transfers the results, extracts build-produced metadata, and sends completion. Its temporary root connection retains input/output closures across these stages; it pins realized paths before dropping the build connection to avoid an intervening garbage collection.

The controller's gRPC server dispatches protocol calls into the scheduler's state transitions. TLS with client certificates is configurable; the deployment modules also support Unix sockets and a separate REST listener. This is a deployment and trust boundary, not an assessment of the completeness of authentication or isolation.

### 6.1 Result semantics and recovery

The wire result enum, scheduler's internal result, and database status enum are different. Genuine build failure, timeout, log limit and output-size failure are distinguished from import/upload/transport and other transient failures. Retryability and failure caching depend on classification. A retryable infrastructure failure can be persisted as `Aborted` rather than as a genuine derivation failure. Cached permanent failures can prevent unnecessary re-execution and propagate dependency failure.

On worker disconnect the controller closes the assignment list and reconciles assigned steps as aborted/retryable. The worker aborts active jobs when its tunnel exits. Controller code checks for stale reporters and can reconcile a former machine's orphaned busy row without touching the new owner's step. The controller also has a startup path that clears busy rows. These are recovery-oriented mechanisms; they do not establish exactly-once physical execution or atomicity spanning daemon execution, uploads, and PostgreSQL commits.

Sources: [protocol](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto), [controller gRPC handlers](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/server/grpc.rs), [worker lifecycle](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/main.rs), [worker execution](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs), [worker RPCs](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/grpc.rs), [result classification](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/build.rs), [controller recovery](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs), [database statuses](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/models.rs).

## 7. Content-addressed and dynamic derivations

The realization subsystem must handle output identities that are not known at evaluation time. A symbolic dependency can refer to the output of a derivation that itself produces a derivation. For a chain such as `root.drv^foo^bar^out`, only the root is initially known; subsequent `.drv` paths are resolved from realized outputs.

Hydra represents symbolic dependencies as a root store path plus an `OutputNameChain`. Reverse dependency edges carry the remaining relation. When a generated derivation is produced, the scheduler obtains its concrete output path, constructs the corresponding step, and connects it to the dependent with the remaining chain. The graph therefore grows during realization, not merely during initial evaluation.

`StepInfo::try_resolve_force` resolves symbolic inputs to concrete paths, using a batched recursive SQL query over realization history and applicable derivation-file fallbacks. The database also tracks transitions from unresolved to resolved derivations. The queue runner can write a resolved derivation and redirect dependent scheduling to it. `BuildStepOutputs` supplies recorded output identities; the recursive SQL follows both successful and resolved-step records. Tests in the source exercise single-level and nested chains and resolution through a resolved step.

There are three separate layers: dynamic graph expansion during scheduling, persistent realization lookup, and dynamic top-level request handling in `hydra-ad-hoc`. The presence of all three makes dynamic realization an architectural feature, although not a certification of every experimental Nix feature, multi-output combination, or restart scenario. The schema itself identifies signatures for build-trace records as outstanding work.

Sources: [symbolic paths](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/drv.rs), [scheduler resolution](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step_info.rs), [dynamic reverse dependency handling](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs), [SQL resolution and tests](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/connection/resolve.rs), [build trace schema](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/sql/hydra.sql), [ad hoc handler](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/handler.rs).

## 8. Storage, publication, and garbage collection

Hydra combines control-plane state with store-based data transport. Store roles can include the evaluator/controller store, worker-local stores, upstream substituters, an S3 binary cache, and an optional overflow cache. Output realization and distribution are separate events. A store path being present on one host does not prove that it exists in another configured store.

There are two principal output data paths:

```text
Controller-mediated:  worker store → controller store → binary cache
Direct:               worker store ────────────────→ binary cache
                                  controller supplies upload authorization
```

The direct path removes the controller from the bulk output-data path, not from scheduling or publication coordination. The shared `binary-cache` crate handles NAR/narinfo metadata, signing, compression, multipart uploads, presigned upload operations, per-path single-flight locks, and a persistent positive presence cache. The latter reduces repeated presence queries but is not equivalent to an always-current global inventory of all remote artifacts.

The scheduler's uploader and copier have local JSON state files, in addition to the database. The upload queue persists queued and in-flight messages; the copy queue has a separate file. Startup attempts to reload these, logging failures. The inspected `save_state` uses a direct file write, not an explicitly demonstrated transactional journal. Thus the system has multiple persistence domains: PostgreSQL, scheduler memory, local upload state, Nix store state and object-store metadata. Recovery must reconcile these domains. The uploader tries configured remote destinations independently, treats individual failures as nonfatal, and signals gated steps after an attempt, allowing fallback rather than indefinite blocking.

Hydra's output metadata contract is ordinary files under `nix-support/`: `hydra-build-products`, `hydra-metrics`, `hydra-release-name`, and `failed`. The `nix-support` Rust crate parses these with a typed representation of products, metrics, release information and failure indication. CI metadata can therefore be emitted by a build without requiring a live Hydra API.

GC management is distinct from historical record retention. The Perl `hydra-update-gc-roots` script considers scheduled derivations, explicitly kept builds, unfinished evaluations, a configured count of recent completed evaluations, and the most recent successful builds for current jobs. It retains failed derivations in relevant cases so they can be restarted. It protects recently created roots from a race between evaluation and ingestion. Local successful-output roots are conditional on store configuration and validity. This policy does not ensure independent S3 retention or that every historical build has retrievable output bytes.

Sources: [binary cache](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/binary-cache/src/lib.rs), [uploader/copy state and publication semantics](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs), [worker temporary roots](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs), [metadata parser](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/nix-support/src/lib.rs), [GC roots](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/script/hydra-update-gc-roots).

## 9. Persistence and coordination

PostgreSQL is Hydra's durable logical control-plane database. The Perl application uses DBIx::Class; Rust services use SQLx through the shared `db` crate and typed model definitions. SQL schema and migration files define a compatibility contract between independently implemented services.

| Tables | Semantics |
|---|---|
| `Projects`, `Jobsets`, `JobsetInputs`, `JobsetInputAlts` | Administrative configuration and inputs |
| `JobsetEvals`, `JobsetEvalInputs`, `JobsetEvalMembers` | Evaluation identity, provenance and membership |
| `Builds`, `BuildOutputs` | Logical work and expected/realized outputs |
| `BuildSteps`, `BuildStepOutputs` | Historical execution, substitution and realization mappings |
| `BuildProducts`, `BuildMetrics`, `AggregateConstituents` | Artifact metadata, measurements and aggregate CI semantics |
| `FailedPaths` | Persistent failure caching |
| `TaskRetries` | Retry records for notification plugin tasks |

`BuildSteps` is explicitly not normalized globally; the schema allows multiple rows for a single underlying derivation step. The in-memory graph shares work at a different granularity than historical reporting. The queue runner allocates step numbers per logical build, serializing the hot path with sharded in-process locks; some database paths can retry allocation conflicts. This is concrete evidence of a single-writer scheduler design, not database-backed distributed task claiming.

### 9.1 Notifications and consistency

The services use PostgreSQL `LISTEN`/`NOTIFY`. Notifications sent inside an evaluation transaction are delivered on commit, so readers can observe the committed records they announce. Schema triggers signal build deletion, cancellation, restart and priority changes, as well as jobset configuration changes. Notifications are wakeups, not a durable replay log. A consumer that loses its listener may miss events; recovery behavior is component-specific.

The queue monitor registers channels then queries queued builds, handles queue changes and jobset shares, and backs off on query failure. Its queue timer is configurable, and the Rust default disables periodic queue-trigger polling; the dispatcher has a separate timer. The ad hoc waiter has explicit reconnection and reconciliation of registered builds. The WebSocket listener handles completion notifications and can exit if the stream ends; its entry point logs listener termination. Notification retries preserve individual failed plugin tasks but are not proof of durable delivery of every originating event.

### 9.2 Centralized ownership and restart

The queue runner obtains a filesystem lock and clears previously busy rows before starting its loops. Operational state includes live graph nodes, machine registration, outstanding assignments, queue ordering and retry timing. These are not collectively checkpointed as a database transaction. The filesystem lock is not distributed leader election or a fencing mechanism for multiple independent hosts sharing a database.

The resulting topology is distributed execution with centralized scheduling. This may simplify shared graph deduplication and global policy. It also concentrates scheduling work in one controller. Whether the controller is a significant throughput bottleneck depends on the workload, hardware, database access patterns and publication configuration; that cannot be determined solely from source code.

Sources: [schema](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/sql/hydra.sql), [db interface](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/lib.rs), [connection layout](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/connection/mod.rs), [step SQL and allocation](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/connection/steps.rs), [startup and lock](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/main.rs), [lock implementation](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/lock_file.rs), [queue monitor and state](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs), [ad hoc waiter](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/waiter.rs), [WebSocket listener](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ws/src/pg_listener.rs).

## 10. Ad hoc realization service

`hydra-ad-hoc` is an optional experimental daemon-protocol endpoint. Read/store upload operations can be proxied to an upstream daemon; selected realization operations are translated into Hydra builds with no evaluation membership. It ensures that the hidden `adhoc/adhoc` jobset exists, inserts a logical build, registers a waiter before transaction commit, signals the queue runner, and returns the outcome after completion. Build/step notifications also drive live log forwarding.

The handler implements `BuildDerivation`, `BuildPaths` and `BuildPathsWithResults` paths in normal mode, with limitations. It rejects unsupported modes, requires derivation availability upstream, and rejects opaque paths in the inspected `BuildPaths` paths. It resolves top-level dynamic derivation requests recursively by scheduling intermediate derivations and using their recorded outputs. The inspected path loops through a request's derived paths; it does not establish fully parallel batched submission or arbitrary requested-output semantics.

Ad hoc builds are marked `keep=1`, since they are not included in an evaluation's GC retention policy. The hidden jobset does not represent each client as a separately attributed CI tenant. Its waiter retains registered requests over transient disconnects, attempts to reconcile finished rows after reconnect, and rejects new registrations while unhealthy. The module exposes a Unix socket with a designated client group rather than unrestricted local access.

This provides a plausible architecture for a common realization fleet serving CI and developer work. It is narrower than a complete Nix remote-store implementation, and client attribution, retention, quotas, output-selection semantics and mode compatibility deserve validation before generalizing it into multi-tenant infrastructure.

Sources: [scope and service assembly](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/main.rs), [protocol handler](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/handler.rs), [submission](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/submit.rs), [waiter](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/waiter.rs), [daemon server](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/server.rs), [deployment module](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/ad-hoc-module.nix).

## 11. Web application, events, extensibility, and deployment

The Perl Catalyst application is Hydra's principal HTTP-facing management and reporting interface. It uses Moose, DBIx::Class, and a Template Toolkit view. Controllers associate URL routes with builds, jobsets, evaluations, logs and other records; build endpoints include REST actions and output-availability presentation. The UI is not the realization scheduler, and it is not merely a read-only reporting application either. The repository contains an OpenAPI specification and a test target for validating it.

`hydra-ws` is a separate Tokio WebSocket service. It subscribes to build and step completion events, matches them to in-memory subscriptions and sends updates to clients. It does not provide durable event history. `hydra-notify` is a separate Perl event dispatcher using Hydra's plugin model, with lifecycle hooks for evaluation and build events and persisted retries for failed plugin tasks. Plugins also implement input types, fetching and commit-history retrieval. Plugin input fetching remains on the evaluator's critical path through the helper process.

The upstream flake exports packages, NixOS and Darwin module sets, tests, and a development environment. The aggregate NixOS module imports web, evaluator, scheduler, builder, notification, WebSocket and ad hoc module definitions; individual enablement remains configurable. The evaluator and queue runner require database/schema initialization, workers require the Nix daemon, and systemd sockets provide listeners for several services. The queue runner supports config reload; the builder and ad hoc module restart on configuration changes. The web and GC-root services are configured in the web application module. Program locations are explicitly configured rather than relying on ambient `PATH` in these modules.

The workspace's shared libraries, in particular Harmonia-derived types, binary cache implementation, database interface, daemon utilities, build log/metadata handling, and protocol types, factor implementation concerns across executables. Their use internally does not establish an independent stable public library API.

Sources: [Perl application](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra.pm), [build controller](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/Build.pm), [notification dispatcher](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/script/hydra-notify), [plugin API](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Plugin.pm), [WebSocket entry point](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ws/src/main.rs), [flake](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/flake.nix), [module composition](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/default.nix), [evaluator module](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/evaluator-module.nix), [queue runner module](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix), [builder module](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/builder-module.nix), [web deployment](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix), [integration test definitions](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-tests/default.nix), [workspace](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/Cargo.toml).

## 12. Architectural assessment and verification agenda

### 12.1 Scaling characteristics

Hydra's performance is governed by several independently measurable bottlenecks. The evaluator's source-level computation, JSON result retention, and SQL ingestion have different memory and latency profiles. The scheduler's graph traversal, weak-reference bookkeeping, sorting of runnable vectors, output-availability queries, and transaction rates are independent of the actual build workload. Worker CPU, memory and I/O limits determine execution throughput, while cache storage, publication and transfer can dominate workloads with large shared closures. Direct upload and substitution reduce some data movement but add publication and consistency boundaries.

| Concern | Architecture-supported observation | What must be measured |
|---|---|---|
| Nix evaluation | Whole-input skip, parallel external evaluator, full retained result vector | Time and peak RSS by evaluation and ingestion stage; reuse across revisions |
| Shared graph | Derivation-path interning and pruning of satisfied work | Node/edge counts, memory, traversal time and DB read amplification |
| Queue ordering | Snapshot vector sorts with structural weights | Sort cost, backlog wait time, makespan, stale-priority effects |
| Fairness | Historical elapsed-time/shares heuristic | Long-run allocation, shared-step charging, timestamp collisions and starvation |
| Worker capacity | Feature matching, fixed slots or PSI thresholds | Utilization, OOM/pressure incidents, scarce accelerator assignment |
| Persistent history | Mutable logical build records plus step history | Query plans, lock waits, write amplification, provenance preservation |
| Cache transport | Controller-mediated and direct paths | NAR bytes, transfer latency, cache hit rate, egress and publication lag |
| Availability and recovery | Separate store, database and scheduler states | Recovery under worker/controller/DB failure and missed events |

The code supports several architectural strengths: cross-jobset reuse, dependency pruning, heterogeneous worker eligibility, independent evaluation and realization, and reuse of ordinary Nix store machinery. The important limitations are centralized ownership, history-sensitive build identities, non-durable notifications, resource accounting and publication consistency. A partitioned scheduler, different database or different evaluation engine might be useful, but static inspection alone does not justify replacing existing components.

### 12.2 Concrete correctness and design questions

The following items are prioritized by the strength of static evidence and their potential impact, not by measured production severity.

| Area | Finding | Validation |
|---|---|---|
| Scheduling accounting | Second-resolution timestamp overwrite violates sum/history invariant | Regression test for colliding starts and expiry; test restart reconstruction and boundary-spanning jobs |
| Queue ordering | Cached sort keys can become stale between sort triggers | Change shares/priority with a fixed backlog and observe actual dispatch |
| Evaluation identity | Space-joined argument encoding is ambiguous; hash preserves compatibility with legacy Perl | Test canonical argument identity and consider versioned encoding |
| Evaluation result completeness | Unreadable JSON records are skipped even though all decoded records are retained | Successful evaluator exit with malformed record; compare error/incomplete evaluation semantics |
| Build inheritance | First-output match and mutable `drvpath` are insufficient evidence of immutable historical identity | Test multi-output derivations, A→B→A, active repoint, historical query semantics |
| Publication | Upload completion is not guaranteed to mean remote presence; state snapshots are a separate persistence domain | Failed upload, controller crash during save, cache eviction, fallback input import |
| Recovery | Startup abort and disconnect reconciliation instead of a global exactly-once protocol | Fault injection across dispatch, realization, publication and completion commit |
| Dynamic derivations | Multiple resolution paths and recorded outputs, with explicit signature-related debt | Input-addressed, CA and nested dynamic integration scenarios across restart |
| Ad hoc daemon | Restricted operations, one jobset, retained builds | Client attribution, quota/retention, batch concurrency, result and cancellation semantics |

These are engineering hypotheses or code-level findings, not claims that corresponding end-to-end failures have been observed. The timestamp accounting invariant is the clearest direct static counterexample. Other items require integration experiments or examination of the applicable Nix guarantees.

### 12.3 Test strategy

The repository declares NixOS integration tests covering installation, notifications, Gitea, limits, transient retries, S3 NAR listings (including presigned uploads), overflow storage, and API validation. Unit tests inspected in the Rust source assert scheduler key ordering, graph critical-path values, weak-reference lifetime, database resolution through resolved steps, and ad hoc insertion/retention behavior. These establish intended behavior, not passing test results.

A useful performance harness would separate evaluator wall time/RSS, scheduler graph expansion and dispatch latency, SQL contention, worker execution, and publication. It should replay identical jobset revisions and derivation graphs across the three step-ordering policies and compare makespan, time-to-first-result, per-jobset waits, queue sizes, retries and output reuse. Workloads should include deep chains, broad fanout, shared dependencies, mixed-system or scarce-feature workers, cached outputs, and dynamic derivation discovery. Fault injection should distinguish logical status, actual execution attempts, and store availability after recovery.

## 13. Conclusion

Hydra is best understood as a composition of a CI provenance and management layer, a jobset evaluator, and a central distributed Nix realization scheduler. The scheduler coordinates heterogeneous workers over a demand-driven graph whose dependency identities can become known during execution. Nix remains the authority on language evaluation and realization semantics; PostgreSQL records and coordinates logical work; stores and binary caches supply reusable artifacts.

The most significant architectural boundary is between logical requests, physical attempts and realized store objects. Keeping those identities separate makes it possible to reason accurately about deduplication, fairness, cancellation, recovery, GC, dynamic derivations, and evaluation reuse. It also identifies where an incremental evaluator or a different distributed execution policy can integrate without rewriting unrelated layers.

The source files in the appendix provide the entry points for further implementation-level work. A local checkout, full tree enumeration and execution of the tests are required before treating this analysis as an exhaustive audit or performance characterization. I have not established the version or configuration of any deployed Hydra instance.

## Appendix A. Source inventory

The following 55 distinct source files were retrieved at the pinned revision and inspected at relevant points. The Git blob SHAs permit independent verification. Coverage is selected, not a complete repository enumeration or certification of every line.

| File | Git blob SHA | Architectural significance |
|---|---|---|
| [`Cargo.toml`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/Cargo.toml) | `8018e861a434ec96805832a45711b5680061eb48` | Workspace boundary, dependencies and Harmonia integration |
| [`flake.nix`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/flake.nix) | `a7c134d14f2221844f584750dfb3351067ed791a` | Packages, tests, deployment module exports; distinguish workspace from deployment |
| [`Procfile`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/Procfile) | `8019937a8344b946ed60ec554c1f532f9673c21e` | Development topology, not production enablement |
| [`nixos-modules/default.nix`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/default.nix) | `37d719c4face704a00f1e2f12468b8ad33505b59` | Service module composition, dev package bindings |
| [`nixos-tests/default.nix`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-tests/default.nix) | `8df0d245bda40e586373662577c2c6c984599a00` | Integration test inventory: retries, S3, overflow, limits, notifications |
| [`subprojects/hydra-evaluator/src/evaluator.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluator.rs) | `b3ce8cc22e69c3c8548d23251a1c4efdf3f67128` | Scheduling, trigger semantics, global slots versus per-jobset exclusion |
| [`subprojects/hydra-evaluator/src/evaluate.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/evaluate.rs) | `58f0b926c8ad92251e1d95980f8f70f2aa8a44a3` | Input resolution, hash comparison, lock, ingestion transaction, followup |
| [`subprojects/hydra-evaluator/src/nix_eval_jobs.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/nix_eval_jobs.rs) | `aff7f393e5078f07e7788d50c691592cca0027d8` | Command construction, cache key, JSON parser, retained result vector |
| [`subprojects/hydra-evaluator/src/ingest.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/ingest.rs) | `072732044f3aff0c28248a3488abf375827b3847` | Logical build inheritance, aggregate relations, events, repointing |
| [`subprojects/hydra-evaluator/src/queries.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/queries.rs) | `45d0d067d0c11870637ede8807afadce005580c3` | SQL implementation of identity, current flags, repointing and locking |
| [`subprojects/hydra-evaluator/src/fetcher.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-evaluator/src/fetcher.rs) | `a0fa57c1dc934d76f4fd23f449c836d90926798a` | Per-evaluation helper worker; Rust/Perl boundary |
| [`subprojects/hydra-queue-runner/src/main.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/main.rs) | `5681b44106ada276dfd20fa476ded57451aa7a96` | Startup, clear busy, service loops and shutdown |
| [`subprojects/hydra-queue-runner/src/lock_file.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/lock_file.rs) | `e40ec36b63a26c9fd18df021adb952c937e0595d` | Local locking, not distributed leadership |
| [`subprojects/hydra-queue-runner/src/config.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/config.rs) | `8f9c8d6efdf4460f8da4a4935e3ade67b108e546` | Policy defaults, retry and dispatch timer configuration |
| [`subprojects/hydra-queue-runner/src/state/mod.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/mod.rs) | `8b2758f7407d53781c5e0aedb698c33591410cd9` | Primary orchestration: graph expansion, output availability, dispatch, recovery, DB transitions |
| [`subprojects/hydra-queue-runner/src/state/step.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step.rs) | `70f4e469e713d8eafadfc126500336ed5805eca6` | Graph identity, ownership, runnability, priority propagation, critical path tests |
| [`subprojects/hydra-queue-runner/src/state/step_info.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/step_info.rs) | `30dda4219dd339935101d58d87938b2a867bca2b` | Comparator, priority snapshots, resolution of symbolic inputs |
| [`subprojects/hydra-queue-runner/src/state/queue.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/queue.rs) | `84d35abed66f074d830c1ccf02588430c680a740` | Actual vector ordering, scheduling ownership, dispatch/eligibility |
| [`subprojects/hydra-queue-runner/src/state/jobset.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/jobset.rs) | `49af7aa2b4982eac541aaf8112c0c37fa0bba5bf` | Historical accounting, shares, pruning; A1 |
| [`subprojects/hydra-queue-runner/src/state/machine.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/machine.rs) | `ecf96673efe876fc8389fcb42e85492977603ff0` | Feature matching, machine load selection, dynamic/static admission, assignments |
| [`subprojects/hydra-queue-runner/src/state/drv.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/drv.rs) | `d36527e11405dada5f38048961b7c7ca8f58cc57` | Dynamic output path representation and flattening |
| [`subprojects/hydra-queue-runner/src/state/build.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/build.rs) | `f81e05b78c4dad337779aa82bf26055059e8fb17` | Logical build representation, result-to-status mapping and retryability |
| [`subprojects/proto/v1/streaming.proto`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/proto/v1/streaming.proto) | `b140747d89d72796feb2103fecf337056fc69d13` | Worker-controller wire contract, IDs, transfer and completion RPCs |
| [`subprojects/hydra-builder/src/state.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/state.rs) | `52877db608460ee590140bcf17c43e7f014bb97e` | Daemon execution, temporary roots, import, upload, metadata, cancellation |
| [`subprojects/hydra-builder/src/grpc.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/grpc.rs) | `c7906a9cb3bb4825ba876191c9d9b5c2c2a27511` | Outbound tunnel, protocol compatibility, retried RPCs |
| [`subprojects/hydra-builder/src/main.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-builder/src/main.rs) | `f3806d062937cae37229f0a28325672fee400c33` | Process lifecycle; abort on tunnel loss |
| [`subprojects/hydra-ad-hoc/src/main.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/main.rs) | `3fa2093dbc48e49ad0f053a964fd04e6d8f11143` | Explicit experimental scope and daemon endpoint assembly |
| [`subprojects/hydra-ad-hoc/src/handler.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/handler.rs) | `68919837906a0236a6187867707ad6b6bd4ae74b` | Actual protocol subset, top-level dynamic derivation resolution, registration-before-commit |
| [`subprojects/hydra-ad-hoc/src/server.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/server.rs) | `75338ca230bdcf79b98b0f6c68d33d694eec1045` | Unix socket server and daemon connection implementation |
| [`subprojects/hydra-ad-hoc/src/submit.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/submit.rs) | `f1c9c39fe54ea9348d95bac25512c84e5100772d` | Hidden jobset, keep=1, submission tests |
| [`subprojects/hydra-ad-hoc/src/waiter.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ad-hoc/src/waiter.rs) | `20413966de1c78f95b5b377e81154afe5a610f8b` | Notification recovery design and health state |
| [`subprojects/hydra-ws/src/main.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ws/src/main.rs) | `7ed4a17b8370d404352c5cbdc796133eed351af6` | WebSocket event task lifecycle |
| [`subprojects/hydra-ws/src/pg_listener.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-ws/src/pg_listener.rs) | `82fd4dfdc963e92f1cac2e8b019df7691d38529e` | Step/build completion event subscriptions and stream-end behavior |
| [`subprojects/crates/db/src/lib.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/lib.rs) | `ed695a03731094479f4f6ec88601de5fa02519db` | Database interface, second-resolution Timestamp, notification tests |
| [`subprojects/crates/db/src/models.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/models.rs) | `38fd0699ebfb1a551507c2c601160c97943ab178` | Persisted status types and step/build model |
| [`subprojects/crates/db/src/connection/mod.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/connection/mod.rs) | `cf4dbbf7de194934a367e7088f6f63c7709bf3e5` | Database connection/transaction module layout |
| [`subprojects/crates/db/src/connection/jobsets.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/connection/jobsets.rs) | `a5b7725b5437f8fa9b8bdbdc8266bd1aee5cbf19` | Scheduling usage history query and time-window semantics |
| [`subprojects/crates/db/src/connection/resolve.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/connection/resolve.rs) | `e847e361316214b6882926589a5a66616b5c24e5` | Recursive SQL realization resolution, resolved-step redirection, test assertions |
| [`subprojects/crates/db/src/connection/steps.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/db/src/connection/steps.rs) | `fe3e0feed629d0b01de08784ca159e0da85b3e6a` | Busy-step recovery, step number allocation, recorded outputs |
| [`subprojects/crates/binary-cache/src/lib.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/binary-cache/src/lib.rs) | `81d525604950151e6d8d4fff7a095d963d311c19` | S3 backend, upload dedup, presence cache, build trace key, multipart |
| [`subprojects/crates/nix-support/src/lib.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/crates/nix-support/src/lib.rs) | `6e85bf21c0d43d3fca44c08993bd2f385ace29c1` | Output-side build metadata contract and mockable filesystem abstraction |
| [`subprojects/hydra/sql/hydra.sql`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/sql/hydra.sql) | `03cc55b0085b7ce7165ce0078de83193cb1e4bb5` | Schema and triggers, identity, build trace and explicit normalization debt |
| [`subprojects/hydra/lib/Hydra.pm`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra.pm) | `b0036ff8cb3f16c3ead6756e2e9cef92210d0653` | Perl Catalyst app composition and DBIx authentication |
| [`subprojects/hydra/lib/Hydra/Controller/Build.pm`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Controller/Build.pm) | `1ef92ef82fb021b2a8154422bb9f683c3cf84b46` | Build REST endpoints and store availability display |
| [`subprojects/hydra/lib/Hydra/Plugin.pm`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/lib/Hydra/Plugin.pm) | `0b60db7f88e8779fe466d50e0bf1bbf16aa08ce4` | Plugin event and input fetching contracts |
| [`subprojects/hydra/script/hydra-notify`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/script/hydra-notify) | `1e666bf764f583e53957005c84890a774406a789` | Separate event dispatcher, retry loop |
| [`subprojects/hydra/script/hydra-update-gc-roots`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra/script/hydra-update-gc-roots) | `a4a27fdbc4d7148c1d72a7475465871ea2260a75` | Retention and GC policy, local output vs drv roots |
| [`nixos-modules/queue-runner-module.nix`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/queue-runner-module.nix) | `4707f064d4815327010a618071c267bd0c453694` | Deployment defaults, socket activation, TLS configuration and reload policy |
| [`nixos-modules/builder-module.nix`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/builder-module.nix) | `83b0073599578cb1a9027af4500dea5c950d220b` | Worker deployment, daemon dependency, mTLS configuration |
| [`nixos-modules/evaluator-module.nix`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/evaluator-module.nix) | `e1c87207f4447c94e00ac0062b4d0e1e5a66d699` | Evaluator deployment, initialization and helper program paths |
| [`nixos-modules/web-app.nix`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/web-app.nix) | `210f0279e4f65b52f6f93d479acdead33e9ef3a2` | Web service, GC-root timer and service identities |
| [`nixos-modules/ad-hoc-module.nix`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/nixos-modules/ad-hoc-module.nix) | `ffdb2646be169438dc100d4eda0f34bc8f29320e` | Unix socket, client group and service lifecycle |
| [`subprojects/hydra-queue-runner/src/state/uploader.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/state/uploader.rs) | `16a1352c23957c52c87ea89761f3bc63a8e25a09` | Upload/copy state persistence, closure publication and completion-on-failure semantics |
| [`subprojects/hydra-queue-runner/src/server/mod.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/server/mod.rs) | `8eb7894859020c46ffaf9f81f4fcb78e05a63cd9` | Server boundary: HTTP and gRPC |
| [`subprojects/hydra-queue-runner/src/server/grpc.rs`](https://github.com/NixOS/hydra/blob/2485b9e7dee7fc9664166f2c9bfb4887562eec97/subprojects/hydra-queue-runner/src/server/grpc.rs) | `f78412a6c4f63b167243e3f6a7ad796b2769348f` | Controller-side worker protocol handlers and optional TLS |
