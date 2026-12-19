import HydraDocs.Verification.Evaluation
import HydraDocs.Verification.Replay
import HydraDocs.Verification.Registration
import HydraDocs.Verification.Jobsets
import HydraDocs.Verification.AcrossHosts
import HydraDocs.Verification.Releases
import HydraDocs.Verification.Completion
import HydraDocs.Verification.Dispatch
import HydraDocs.Verification.Grpc
import HydraDocs.Verification.Injected
import HydraDocs.Verification.LibraryReuse
import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Verification" =>
%%%
tag := "verification"
%%%

{ref "verification-commands"}[Run the Linux suite] or {ref "verification-focused"}[select a target]. Full release comparisons and some multi-host failure tests run separately.

:::table +header
* * Operational question
  * Where to look
* * Can I use a report while evaluation is still open?
  * Check {ref "check-open-producer"}[the first build] and {ref "check-journal-replay"}[replay after producer failure].
* * What happens when reports exceed one page?
  * Check {ref "check-report-ranges"}[one oversized reply] or {ref "check-report-backlog"}[a backlog of ordinary pages].
* * Do the two evaluators agree?
  * Start with {ref "evaluator-comparison-check"}[small snapshots] before comparing {ref "full-release-streams"}[full Nixpkgs streams].
* * Did a retried form start a second run?
  * Follow {ref "check-browser-replay"}[the trigger receipt] through {ref "check-concurrent-gateways"}[gateway replacement].
* * Can a managed worker start with a cold store?
  * {ref "scheduled-cross-host-checks"}[Input transfer] and {ref "scheduled-receiver-checks"}[delivery to another store]
* * Can a Pod start from zero replicas?
  * {ref "warm-jobset-checks"}[Worker activation]
* * Why did the scheduler choose that worker?
  * Compare {ref "check-planner"}[planner replies], {ref "check-load"}[measured demand] and {ref "worker-locality-checks"}[missing inputs].
* * Did choosing the warmer store reduce cache traffic?
  * Compare {ref "warm-transfer-checks"}[cache traffic] separately from {ref "warm-pressure-checks"}[activation under load].
* * When can another job use the slot?
  * Check {ref "check-managed-settlement"}[descendant exit] and {ref "check-grant-retry"}[the recovered reservation].
* * What survives losing a writer?
  * Separate {ref "check-promotion"}[database promotion] from {ref "kubernetes-failure-checks"}[client-visible recovery].
:::

Blueprint links definitions and checked theorems to the Lean declarations they describe. A theorem covers the model and hypotheses in its statement.

The {ref "library-reuse-survey"}[library reuse survey] records checked matches and the distinctions the Hydra models must preserve.

The packaged {ref "verification-focused"}[`lean-laws` suite] elaborates Lean examples and runs finite observations, including `#eval` and `--run` with injected dependencies or real service processes in a Nix build sandbox. NixOS fixtures add guest environments for deployment and distributed failure scenarios. A passing fixture establishes the observations it asserts for that execution. Correspondence with the abstract models remains an obligation wherever the Blueprint leaves the adapter proof open.

# Protocol coverage
%%%
tag := "check-protocol-coverage"
%%%

Sequence diagrams show a particular exchange or execution. Local session states also include refusals, uncertainty and retries where those are observable.

:::table +header
* * Installed responsibility
  * Checked boundary and remaining premise
* * Browser and trigger registry
  * Confirm the restarted child's exact scoped parent. Recover the original binding on exact submission replay. Page recovery across writers requires the applied prefix to cover the saved upper cursor. {bpref "jobset-command-http-body"}[Command], {bpref "jobset-restart-child"}[Restart] and {bpref "native-registry-owner-reads"}[Page]
* * Evaluator
  * Use the same journal authority for protected Start and subsequent reads. The range caller checks that authority, the source and the requested report ordinal. Reassembly needs the actual invocation and coherent retained data. {bpref "qualified-range-serving"}[Range serving]
* * Planner and grant authority
  * Validate the reply against the original snapshot. Retry an uncertain grant with the same proposal and authority handle. Even an empty plan can validate, so admission and service need independent evidence. {bpref "snapshot-placement-service"}[Planning] and {bpref "reserved-grant-runtime-trace"}[Grant]
* * Worker control
  * Pair a successful scoped Observe with the ordinary named worker. Check its route and independently pinned history identifier in the same ledger domain. Physical quiescence needs separate evidence. {bpref "named-worker-ordinary-observation"}[Observation] and {bpref "worker-retirement-calls"}[Retirement]
* * Executor directory and warm pool
  * Check directory identity and revision on each edit. Require a successful idle gate closure before scaling down. Reopening checks a changed provider version and the instance from the second eligible observation. {bpref "executor-registration-effect"}[Directory], {bpref "warm-pool-zero-commit"}[Scale down] and {bpref "warm-pool-charged-rebind"}[Reopen]
* * Notification and artifact delivery
  * An inbox receipt can survive while sender acknowledgement stays pending. The artifact sender orders its own calls. A valid Install on a local miss can start the receiver's transfer without a Probe. {bpref "notification-acknowledgement-error"}[Inbox], {bpref "named-delivery-session"}[Sender] and {bpref "named-receiver-verified-transfer"}[Receiver]
:::

At `fae03686`, the packaged Lean suite inspected the 13 installed Lean entry points for direct gRPC dispatch that bypasses checked registration. The same suite and the BuildIngress and delivery-route checks exercised the browser-facing HTTP gateway, registry, evaluator, placement, worker, executor directory, warm pool, notifications and artifact delivery. The import check passed on the same revision.

Independent review matched 20 rendered formulas to their Lean declarations and inspected the 35 generated protocol figures and six architecture diagrams. The pinned Chromium check passed at 320, 701, 780 and 1360 pixels. It rejected missing and duplicate figures, reversed arrows, misplaced message labels and hidden or stale text alternatives.

The {bpref "jobset-gateway-transport-refinement"}[jobset gateway], {bpref "grpc-placement-session-refinement"}[placement] and {bpref "completion-session-refinement"}[completion] still require proofs that connect the deployed exchanges to their specified sessions. The scheduler and evaluator RPC adapters enforce framing and transfer budgets. The browser adapter encodes commands and answers over HTTP. The neutral operations specify their own inputs, outputs and conditions.

# Reproduce the checks
%%%
tag := "verification-commands"
%%%

Run from the repository root on x86-64 Linux. Set up the temporary directory once for the commands on this page.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
```

Run `nix build --no-link .#hydra-design-manual.tests.layout` to check formula rendering and horizontal overflow in the packaged manual with Chromium.

The Linux workflow builds the manual and runs the grouped suite below. The runner needs access to KVM for the {ref "integration-test-backends"}[guest failure tests]. A single build job can start several guests concurrently. Allow room for the host in addition to 12 GiB of guest memory for `kubernetes-cluster` or 8 GiB for `kubernetes-managed-builders`.

```
nix build -L --no-link .#hydra-design-manual
bash scripts/test-lean-linux.sh
```

The runner snapshots the Git flake once and evaluates groups of guests separately to limit memory use. Nix can reuse components across groups. The runner includes standalone checks from `lean-tests/`, `packaging/` and `subprojects/nar-transfer/`, plus VM checks from `nixos-tests/`.

```
nix build -L --no-link .#checks.x86_64-linux.build-ingress
nix build -L --no-link .#checks.x86_64-linux.lean-laws.tests.build-notifications
```

At `3e0b66af`, the packaged `build-ingress` and `lean-imports` checks passed on x86-64 Linux. The standard Python gRPC client submitted the build and replayed it after ingress restart. The fixture checked scheduler dispatch, verified `Hello from Hydra!` and observed the released slot. Its final log line identifies a request above the signed 64-bit maximum.

```
Recovered request 9223372036854775808 and verified assignment 0 after restart.
```

The Python client sends no per-call challenge. The native caller’s reply correlation checks run separately in `lean-tests/gateways/BuildIngress.lean`.

The notification fixture compares a lost completion write with a lost reply after commit, then verifies independent subscriber receipts across interrupted acknowledgement and gateway replacement.

Interpreted fixtures can select `hydra-lean-runtime.interpreter`. The `lean-laws` suite uses `hydra-lean-runtime.productionLibrary` to run production executables and import each entry point for the gRPC registration check. The combined `hydra-lean-runtime.lean` package also includes the VM verifier executables and their modules.

Nix prebuilds the patched `vbp` executable and the manual’s external Lean dependencies in `hydra-manual-tools`. Prose and CSS edits can reuse this build. Changing the set of external imports can invalidate it. To render `hydra-design-manual`, Lake uses a writable copy of the tools and builds the local modules reachable from `HydraDocsMain`. It may relink libraries.

The manual package runs the native Blueprint checker, then `scripts/check-blueprint-graph.cjs` against the generated site. The second check follows every claim to its local anchor, verifies the preview association and rejects cycles or missing graph nodes. It also checks that the checklist links each tagged open claim exactly once to its primary statement. Use that index to inspect the prerequisite frontier of a guarantee under review.

The packaged Pages and layout checks passed at `ac4972bb`, and GitHub Actions built and deployed the same revision. The public manual displayed that full commit, and the rendered obligation index matched the 60 primary statement links. [Deployment run](https://github.com/ConnorBaker/hydra/actions/runs/49628829906)

## Reproduce the single-revision release checks
%%%
tag := "verification-release"
%%%

All 63 Nix targets passed for [`9999de8b`](https://github.com/ConnorBaker/hydra/commit/9999de8b812a723c51b7d5934f5f44485a38c972) on x86-64 Linux. From a clean checkout of that revision, use the temporary directory setup above and run the following groups.

* Run `bash scripts/test-lean-linux.sh` for 48 targets, including Lean conformance, the local launcher and the HiGHS and producer-recovery cross-host comparisons.
* Run `nix build --no-link .#checks.x86_64-linux.lean-imports .#checks.x86_64-linux.nixos-ha-routed-headless`.
* Run {ref "check-jobset-commands"}[scheduled competition and repair], {ref "check-comparison-commands"}[`scheduled-evaluator-comparison` and its `-live` variant] and the six {ref "check-loss-commands"}[continued-service cases] below. Select the four `kubernetes-hydra` and two `kubernetes-concurrent-gateways` targets.
* Run `nix build --no-link .#hydra-design-manual .#hydra-design-manual-pages .#hydra-design-manual.tests.layout .#hydra-design-manual-pages.tests.previews`.

At `fae03686` the detached executor fixture mistook SQLite’s batch completion marker for a route. The corrected diagnostic requires one row and the final marker and passes the original output to the client. All seven affected guests and four revision-specific manual targets were rebuilt. The other 52 successful checks had identical Nix derivation and output paths at both revisions.

The driver recorded these intervals from the injected failure to the completed check. They include polling and verification time.

:::table +header
* * Failure
  * Observation
* * Writer power loss
  * Both receipts replayed on the promoted writer within 77.69 seconds. The held attempt settled within 83.71 seconds.
* * Evaluator power loss
  * The rebooted evaluator served both retained prefixes within 100.83 seconds. The open journal remained open.
* * Builder power loss
  * Fresh work reached evaluation within 125.99 seconds. The unresolved attempt still held its slot.
* * Answering gateway scaled to zero
  * The survivor returned the original receipt and admitted a new trigger within 10.00 seconds of the scale request.
* * Writer power loss after answering gateway removal
  * The survivor returned the original receipt and admitted a new trigger within 85.52 seconds of the crash.
:::

{ref "parallel-review"}[Independent review] reproduced the framing failure and rejected missing or duplicated markers. A committed grant survived reply loss. Omitting the commit failed the hold check. The {ref "interface-client-check"}[jobset client] ran with the interface alone, which rejected worker entry, gRPC delivery and SQLite notification imports. Reviewers verified 117 distinct library roots and matched 13 service names to their entry modules.

Both manual outputs linked to the exact revision. The Blueprint manifest used internal schema version 17. Checks covered 1,393 graph nodes, 88,482 local reader links, 52 open obligations, 214 tables, 20 formulas, six diagrams and browser previews. Follow the {ref "completion-checklist"}[completion checklist] for remaining provider variants, the full per-profile fault matrix and open correspondence claims.

## Share a build through the SQLite controller
%%%
tag := "check-shared-subscribers"
%%%

Import `HydraAdmissionSQLite.SharedRealization` and `HydraAdmission.SharedSubscribers`, and open `Hydra.Controller.SharedSubscribers` (with SQLite conformance proofs in `HydraAdmissionSQLiteLaws.Runtime.SubscriberController`). Provision a dedicated pool with `historySQLite`. Save that identity with the initial grant call and complete compatible subscriber roster in a protected `Scope`. On every controller, supply the same terms, an admission credential, a `Policy` and an `Executor` to `openControllerSQLite`. A replacement must compare against the saved identity. Learning it again from the replacement database would trust a different history.

Keep the returned `Service` inside the supervisor. Forward authenticated withdrawal and acknowledgement requests through `request`. Use `advance` to issue or reconcile work, `result` for the accepted decision and `subscribers` for remaining reasons and receipts. The policy authenticates commands and verifies delivery separately. The executor must establish quiescence for the exact attempt, including any delayed starts, before settlement. An uncertain start can require independent investigation.

The direct `SharedRealization.lean` check passed with SQLite and a local Nix store. After a tentative claim, another process withdrew one reason. The remaining subscriber preserved one build. The first receipt survived process replacement before any replay, and retrying it left the sibling unpaid. A further replacement recovered both receipts. This check uses fixture credentials and delivery evidence. It exercises the {bpref "shared-subscriber-commands"}[typed controller]. Gateway withdrawal and the broader {bpref "shared-work-cancellation"}[cancellation obligation] remain open.

A second run uses a fresh store. The builder signals that execution has started and waits. A separate controller process withdraws the first reason, reopens the service and advances without execution evidence. It must see the sibling still waiting, no receipts, a pending result and the original slot held before letting the builder finish. The launching process survives and supplies the final quiescence evidence. This run does not simulate losing the executor.

## Checking a Lean client
%%%
tag := "interface-client-check"
%%%

In the pinned Lean shell, check a client against the compiled {bpref "jobset-service-interface"}[jobset interface] alone.

```
api=$(nix build --no-link --print-out-paths .#hydra-lean-jobset-interface)
LEAN_PATH="$api/lib/lean" lean --stdin <<'LEAN'
import HydraJobsetApi.Service
#check Hydra.Jobset.Service.trigger
LEAN
```

The other `hydra-lean-<domain>-interface` packages provide the evaluator backend and journal (`evaluation`), snapshot and plan types (`placement`), reservation, completion evidence and managed retention (`completion`), and realization and destination capabilities (`store`).

Use `hydra-lean-interfaces` for all five. For a smaller combination, pass `system` and a list of `modules` to the flake’s `lib.mkLeanInterface`, for example `[ "HydraJobsetApi.Service" "HydraEvaluationApi.Backend" ]`. Choosing an adapter also includes its imports.

These packages support checking Lean clients and interpreting Lean code. Native executables require a separate Lake build with object files and any external libraries.

Run `nix build --no-link .#checks.x86_64-linux.hydra-lean-interface-client` to compile and run the example in `packaging/InterfaceClient.lean`. The proof shows that `Build.scheduled` leaves the realized path absent. The example checks that the evaluator’s reported path remains visible.

### Warm pool adapter imports

The warm pool model and caller contracts retain their `HydraElasticity` imports. For a client that selects an adapter, use its current module name in both `lib.mkLeanInterface` and Lean imports. Declaration names and command options are unchanged.

* `HydraElasticity.WarmPool.SQLite` moved to `HydraElasticitySQLite.WarmPool`.
* `HydraElasticity.WarmPool.SQLite.Inspection` moved to `HydraElasticitySQLite.WarmPool.Inspection`.
* `HydraElasticity.WarmPool.Kubernetes` moved to `HydraElasticityKubernetes.WarmPool`.
* `HydraElasticity.WarmPool.Kubernetes.Readiness` moved into `HydraElasticityKubernetes.WarmPool`.
* `HydraElasticity.Planning.Baseline.Relay.File` moved to `HydraElasticityFiles.Planning.Baseline.Relay`.
* `HydraElasticity.WarmPool.Command` moved to `HydraElasticityScheduler.WarmPool.Command`.

For example, select `[ "HydraElasticityScheduler.WarmPool.Config" ]` to read the pinned target with `Hydra.Controller.WarmPool.readTarget` without importing SQLite. The directory command also reads the queue and can bring in its storage adapter. The scheduler executable binds the SQLite ledger and passes its opening and inspection operations to the Kubernetes scaler. The scaler can also read optional file samples. A client supplying its own readings can import `HydraElasticity.WarmPool.Pressure.Observe` for `checkPressure`.

## Service packages
%%%
tag := "service-packages"
%%%

Run Lake from the repository root. The root package owns the manual and fixtures. Its manifest pins the workspace dependencies. Each library or service owns a `lakefile.toml` with its direct requirements and a `package.nix` with its build recipe. Packages are organized across six architectural planes (`foundation`, `substrates`, `storage`, `compute`, `control`, and `gateways`), keeping abstract contracts, cores, semantics, sessions, and laws separate from concrete adapters and service executables. The workspace check (`--check`) builds all workspace libraries, services, the manual, and standalone fixtures.

### Place a module

Use nested modules for concepts that belong together. [Mathlib](https://github.com/leanprover-community/mathlib4/blob/v4.37.1/lakefile.lean) groups mathematical subjects within its main library. [Batteries](https://github.com/leanprover-community/batteries/tree/87486d547af639cb39c01f0d2f8025aa47d7dde1/Batteries) groups data structures, control abstractions and Lean utilities. [CSLib](https://github.com/leanprover/cslib/blob/96d264a41f1584f752bfc3f1542e13349eed8526/ORGANISATION.md) groups foundations, logic, languages and computability. [Lean](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean.lean) has separate library roots such as `Init`, `Std` and `Lean`, with subsystems such as elaboration, metaprogramming and compilation under `Lean`.

Group Hydra packages by responsibility. Keep the model, caller contracts and reusable proofs at the family root. Put concrete adapters under that family’s `implementations/` and group alternatives by role when they implement the same port. Provider-specific proofs belong with their adapter or in a law package that imports it. Service entry points select the adapters and assemble the runnable program.

The registry has two caller contracts. `api` binds a trigger to its original evaluation inputs and attempt. `realization-api` binds a selected evaluation result to its logical realization key. The SQLite and PostgreSQL storage packages each implement both contracts. The gRPC adapter exposes the jobset-run contract and takes an implementation as an argument. The SQLite loopback package composes that adapter with SQLite for the attached gateway. Each leaf has its own Lake and Nix definition. Dependencies follow Lean imports.

### Name a boundary

* Use the responsibility for the family directory, then the role of the leaf. Use `api` for caller contracts, `session` for interaction models, and `laws` for proofs. Under `implementations/`, name a concrete adapter for its technology or role, such as `grpc`, `storage-postgres`, or `sqlite-loopback`.
* Use hyphenated `hydra-lib-*` names for libraries and `hydra-<role>` for service targets under `services/<role>/`. A service entry module uses `Hydra<Role>Main`. Each library owns a distinct Lean module root. Declaration namespaces follow the concept they define, which can span modules and providers.
* Show the public command in its help and examples. Reserve `-unwrapped` selectors for the underlying service build. When a wrapper selects a backend or provisions tools, describe that choice at the selector and keep the service's wire identity available to its callers.
* Treat existing imports, declarations, JSON keys, and protobuf names as compatibility boundaries. Add a canonical name when the owning responsibility changes and migrate callers that use the new name. Keep Blueprint anchors stable and make the visible titles and diagram captions describe the observations established by their evidence.

### Trace a placement proposal
%%%
tag := "placement-source-map"
%%%

The manual groups claims by the question they answer. The source tree groups code by plane, responsibility, and boundary layer. Follow one proposal through `packages/compute/placement/`. Each path below names a package relative to that directory.

:::table +header
* * Question
  * Package and Lean module
* * Semantics — Which allocations are {bpref "placement-feasibility"}[feasible]?
  * `core/` · `HydraPlacement.Model`
* * Interface — What {bpref "placement-snapshot-interface"}[snapshot and plan] can a caller exchange?
  * `api/` · `HydraPlacementApi.Snapshot.Basic`
* * Protocol — When can the {bpref "snapshot-placement-exchange"}[caller accept a reply]?
  * `session/` · `HydraPlacementSession.Protocol.Placement`
* * Implementation — How does {bpref "grpc-snapshot-planner"}[gRPC carry the proposal]?
  * `implementations/grpc/` · `HydraPlacementRpc.Grpc`
* * Conformance — Does {bpref "unary-placement-client"}[client success imply an accepted trace]?
  * `implementations/grpc-laws/` · `HydraPlacementRpcLaws.Grpc.Unary`
:::

For example, the Lake package `hydra-lib-placement-rpc` exposes `Hydra.Scheduler.Grpc.nativeServer` through `HydraPlacementRpc.Grpc`. The entry point `services/scheduler/HydraSchedulerMain.lean` supplies first fit. `services/scheduler-highs/HydraSchedulerHighsMain.lean` supplies the {bpref "highs-snapshot-advice"}[HiGHS planner] from `implementations/highs/` to the same server. The {ref "admission-interface"}[grant authority] decides whether to reserve capacity.

### Find a source directory

:::table +header
* * Task
  * Source directory
* * Define a client contract
  * The `api/` leaf in `packages/gateways/jobset/`, `packages/compute/evaluation/`, `packages/compute/placement/`, `packages/storage/completion/` or `packages/storage/store/`
* * Check Nix receipts and retention
  * `packages/storage/store/implementations/nix/` provides the `HydraStore` modules in `hydra-lib-store`
* * Trace an admission decision
  * `packages/control/admission/core/` for proposals, `packages/control/queue/core/` for queue mechanics, `packages/control/queue/implementations/nix/` for Nix eligibility and locality, and `packages/control/queue/implementations/sqlite/` for the stored queue
* * Trace a shared protocol
  * `packages/substrates/protocol/sessions/` for role interactions and `packages/substrates/protocol/implementations/grpc/` for the shared transport
* * Choose completion storage
  * `packages/storage/completion/implementations/` for SQLite, PostgreSQL and route selection
* * Connect the executor directory and elasticity
  * `packages/control/directory/api/` for membership, `packages/control/directory/session/` for registration, and `packages/control/directory/implementations/{memory,postgres}/` for storage; under `packages/control/elasticity/implementations/`, choose `runtime/` for named queue admission, `kubernetes/` for readiness observations and `scheduler/` for operator commands.
* * Attach a registry to SQLite history
  * `packages/control/registry/implementations/sqlite-loopback/`
* * Compare recovery providers
  * `packages/compute/worker/api-recovery/` for the capability and `packages/compute/worker/implementations/recovery-{postgres,sqlite}/` for PostgreSQL and SQLite
* * Change a service entry point
  * `services/`, for example `services/scheduler/`
* * Read the manual and Blueprint sources
  * `docs/manual/HydraDocs.lean`
:::

```
lake build @hydra-lib-jobset-api
lake build @hydra-scheduler
lake build HydraDocs
```

[Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/) resolves local requirements relative to the package that declares them. `packages/gateways/jobset/implementations/direct/` uses `path = "../../../../compute/evaluation/api"` to require `hydra-lib-evaluation-api`. A Lean source path is relative to its library root. For example, `HydraJobsetApi/Service/Types.lean` in `packages/gateways/jobset/api/` is imported as `HydraJobsetApi.Service.Types` and defines `Hydra.Jobset.Service`. Import `HydraJobsetApi.Service` for the same types with their JSON codecs.

The [pinned Lean implementation](https://github.com/leanprover/lean4/blob/0b77e12952ad39077d80d8bd6b66d601f225c321/src/Lean/Util/Path.lean#L56-L82) selects the first matching root before looking for the rest of a module path. For example, split `Hydra.A`, `Hydra.B` and `Hydra.C` across three packages. Lake can pass explicit artifact paths to the compiler, but a standalone client using `LEAN_PATH` misses imports in all six directory orders. Giving the libraries distinct roots allows the same client to find all three. Separate roots also let the manual locate each source file.

Like [Nix’s store library](https://github.com/NixOS/nix/blob/2.34.0/src/libstore/package.nix), each component keeps its recipe beside its sources. Hydra uses the checked imports in `packaging/lean-imports.json` to select modules and their dependencies. A program can use part of a library. Changing a module outside the selected imports should leave that program’s derivation unchanged.

Each native consumer uses one Batteries provider. A Batteries-only import graph gets a small independent provider. A graph that also uses Mathlib or CSLib gets Batteries from their shared provider so libraries linked into the same process agree on module ownership.

## Check package boundaries

A local Lake `require` resolves its `path` relative to the `lakefile.toml` that declares it. The root file indexes the workspace. Each child file lists the direct packages its modules import. `lean -DwarningAsError=true --run packaging/LeanImports.lean --check-imports` checks the package paths and compares missing or unused child requirements using Lean’s import parser. The Nix workspace also checks the external dependency pins.

Review the module and declaration at each edge. For example, `HydraWorkerLaws.WorkerDispatch.Interval` takes a named reservation interface from `HydraCompletionApi.ResourceReservation`. The SQLite adapter can implement that interface and import the JSON codec separately. Realization eligibility uses the route types directly. Production composition and proofs about a particular adapter can use provider modules when they need the provider’s behavior. Reexported declarations and instances can still pull dependencies into a module’s closure.

* `compute/evaluation/api` owns the journal, authority identity, immutable profile binding, execution evidence, terminal encoding, prelaunch model, and prelaunch requests. It also supplies the provider interface and generic capture and page validation. `HydraIngestion.Remote` (`compute/evaluation/core-ingestion`) advances the cursor over delivered pages.
* Admission and queue core still depend on the Nix report format. `HydraNixApi.Partition` validates the retained inventory marker before projecting its journal authority. Admission rejects a different authority and the ordinary queue reader rejects any such partition. `HydraNixApi.ExecutionPolicy` checks whether command settlement requires a join. A new format would have to supply both observations from the original binding, including refusal of malformed markers. Producer selection, CLI options and path hashing stay in `packages/compute/evaluation/implementations/nix-cache/` and `packages/compute/evaluation/core-journal/`. `scripts/check-isolation.py` checks the full local Lake requirements of all abstract cores and APIs for runtime and implementation dependencies.
* Iets report decoding and retained journal reads live apart from process launch and capture. The named evaluation consumer accepts a payload decoder. The scheduler supplies the Iets profile interpreter for settlement and replacement. The gRPC adapters for admission and shard coordination import `HydraEvaluationRpc.Grpc.Client` for remote page reads and the Start client for remote launch. The evaluator listener supplies page handlers and profile execution.
* `packages/compute/evaluation/implementations/sqlite/` owns SQLite journal storage, launch decisions and publication repair. The gateway's retained Iets reader imports the input artifact and launch binding types. It can reconstruct a past run without importing the evaluator's launch procedure. Direct local jobsets can still launch Iets through their separate controller.
* `compute/evaluation/laws` proves range assembly and delivery over journal observations. The concrete wire and journal proofs live in `compute/evaluation/implementations/grpc-laws` and `compute/evaluation/implementations/sqlite-laws`. `compute/evaluation/core-shards` defines the shard registry interface, while `control/registry/core-shards` defines realization materialization (`HydraRegistryShards.ShardAuthority.Materialize`). `ShardRegistry.lean` injects callbacks to check that replay and reconciliation register the original citation and a conflict registers nothing. `control/registry/implementations/shard-sqlite` provides the registry and coordinates replay checkpoints and sealing. `control/registry/implementations/shard-sqlite-laws` covers the report session and the concrete shard service.
* `packages/control/registry/core` owns allocation and the recovery sweep. In `implementations/`, `storage-common` owns the registry row formats, while `storage-sqlite` and `storage-postgres` own schema, queries and transactions. Shared row decoding can reject malformed provider output.
* `packages/gateways/jobset/laws` proves the gateway caller traces and handler outcomes using only the jobset API among Hydra libraries. `packages/gateways/web/implementations/gateway-laws` and `local-laws` apply these results to HTTP and check gateway compositions.
* `control/registry/laws` checks positive citations against retained reports. The report materialization fixtures in `control/queue/laws` and `control/queue/implementations/nix-laws` check the cited output against a supplied derivation document or query the configured origin.
* `packages/control/registry/implementations/sqlite-loopback` owns the attached route for listeners that share a canonical path and one writable SQLite history. Supporting proofs live in `control/registry/laws` for the registry behavior, `control/registry/implementations/storage-laws` for SQL inventory reads, `control/registry/implementations/grpc-laws` for gRPC calls and `gateways/web/implementations/gateway-laws` for the gateway composition and loopback route.
* `packages/substrates/sql/api/` supplies shared batch execution, byte encoding and bounded identifiers (with process execution in `implementations/process`). It depends on foundation. The SQLite and PostgreSQL clients live under `packages/substrates/sql/implementations/`. Under `packages/storage/completion/implementations/`, `sql` shares completion codecs and route observation decoding between `sqlite` and `postgres`. The promotion coordinator and route contract live in `storage/completion/core`. The route model and decoded resolution laws live in `storage/completion/laws`. The `postgres-laws` package connects the PostgreSQL client to those laws.
* PostgreSQL registry, admission and discovery adapters import `HydraSqlPostgres.Transaction` and use a fixed client configuration for each transaction. Routed completion resolves the writer and holds the promotion gate through the transaction.
* `storage/completion/api` owns evidence-bearing reservations and managed retention. The `hydra-lean-completion-interface` output includes those contracts for external Lean clients.
* `control/queue/core` owns request number ranges, eligibility, consumption and projections for named work. `control/queue/implementations/sqlite` owns the stored cursor, queue and worker-facing selection reads. Workers read the pinned registration and current placement through this adapter. The scheduler separately owns the planning configuration and reconciliation loop.
* Direct build ingress and evaluation materialization share `HydraQueueNix.NamedPlacement.Offer` for validating demand and encoding offers. On Observe, ingress decodes stored placements through `HydraQueue.DurableQueue.Capacity.Placements` and checks the winning assignment against its grant receipt in the pinned ledger. A Submit retry checks the frozen registration. The scheduler composes the queue configuration with its planning and dispatch procedures.
* `storage/notifications/core` owns build-decision messages, subscriber verification and the keyed-update lemma used by receipt refinement. `storage/notifications/implementations/sqlite` implements roster and journal storage. The gateway supplies projection and polling.
* The baseline collector uses measurement and meter types directly. Forecasting and placement are separate consumers of this data. `control/elasticity/implementations/grpc` holds the generated client, transport relay and response decoding. The core relay handles measurements independently of the transport.
* `compute/planning/implementations/files` and `systemd` read native phase profiles and Tribuchet SQLite archives. `compute/planning/core` projects those profiles and reads aligned recording files independently of SQL. Placement imports the advice conversion separately. Registration adapters and proposal journals share bounded SQL decoding. The selected-intent type comes from the registry contract.
* `control/admission/core` owns admission decisions and the grant proposal journal interface. Under `control/admission/implementations/`, `postgres` and `sqlite` implement that journal. The SQLite package also opens shared realization pools.

`compute/worker/core` owns the named authority exchange and its execution projection. `compute/worker/api-recovery` defines worker identity and the direct launch capability. Its provider packages implement SQLite recovery (`implementations/recovery-sqlite`) or PostgreSQL service selection and managed journal access (`implementations/recovery-postgres`).

`HydraCompletionRouting.Provider` opens the route ledger using its SQLite or PostgreSQL adapter. The promotion command imports that provider. Worker recovery uses the same route configuration when it selects a writer for launch and evidence operations.

`compute/worker/implementations/grpc` implements the wire exchange. `compute/worker/implementations/server` connects it to Nix execution and the concrete observation backends. A client can import the codec and route checks independently of the server. Production launch and completion proofs can import the interpreter they describe.

`compute/worker/laws` supplies the dispatch and authority proofs. `compute/worker/implementations/grpc-laws` checks routing, dispatch, revocation and observation against the wire implementation. `compute/worker/implementations/nix-execution-laws` checks Nix execution decisions and retained execution evidence.

`control/delivery/session` proves how the sender checks a reply against the original order and how its calls project onto the receipt handoff. `control/delivery/implementations/nix-laws`, `files-laws`, `postgres-laws`, and `sqlite-laws` check native transfer, publication and worker handover. `storage/store/laws` and `storage/store/implementations/nix-laws` contain the proofs about Nix capture and retention.

The gateway supplies a SQLite reader to `HydraWorkerRpc.NamedObservation` to check a saved observation. A missing observation permits a live query. A ledger or decoding failure leaves the result unavailable. The worker selects the storage adapter when it records observations.

## Trace a flake target

:::table +header
* * Target or input
  * Where to look
* * `hydra-scheduler` or `hydra-scheduler-unwrapped`
  * `flake.nix` selects the wrapper or native executable from `services/scheduler/package.nix`. The wrapper supplies SQLite.
* * Native Lean inputs
  * `packaging/lean/default.nix` reads the workspace and provides the package set. `scope.nix` selects the import closure and `build.nix` builds it. `dependencies.nix` pins external sources, `prebuilt.nix` selects cached artifacts, and `external.nix` links the external shared libraries.
* * `hydra-lean-placement-interface`
  * `packaging/lean/interface.nix` selects Lean modules for clients using the placement API.
* * `nix run .#hydra`
  * `deploy/local/package.nix` launches the configured services. `subprojects/hydra/gateway.nix` connects the Perl UI to the jobset gateway.
* * `hydra-design-manual`
  * `docs/manual/package.nix` builds the manual and includes the Lean sources it references.
* * `hydra-builder`
  * `subprojects/hydra-builder/package.nix` uses the shared Cargo build rules in `subprojects/rust-workspace.nix` through `packaging/scopes.nix`.
:::

Choose the output that matches the consumer.

:::table +header
* * Consumer
  * Example package
  * Contents
* * Operator
  * `hydra-scheduler`
  * Scheduler with its SQLite tool configured
* * Library developer
  * `hydra-lib-jobset-api`
  * Library sources and compiled Lean modules
* * Runtime packager
  * `hydra-lib-jobset-api^runtime`
  * Shared library for native code
* * Service packager
  * `hydra-scheduler-unwrapped`
  * Native executable with its runtime dependencies
* * Lean build
  * `hydra-scheduler-unwrapped^modules`
  * Compiled entry-point modules and interpreter data. Load them with the corresponding library imports.
* * Interface client
  * `hydra-lean-placement-interface`
  * Compiled planning types and their imports
:::

On Linux, executables load the Lean shared library from `hydra-lean-shared`. Programs that use Lake also load its `lake` output. Identical store paths count once across a deployment. Services that use different modules can have different builds of the same library. A single executable may still have a large closure. Compare the runtime paths with `nix path-info -Sh` after building them. The compiler, manual, VM tests and compiled modules have separate outputs.

## Integration test backends
%%%
tag := "integration-test-backends"
%%%

The NixOS test driver runs QEMU guests defined by `nodes` and systemd-nspawn containers defined by `containers`. On Linux, the QEMU fixtures use KVM. Separate guest kernels make a powered-off listener, a crashed data writer, and the Kubernetes container runtime and networking part of the tested failure domain. The ingress fixtures exercise receipt recovery through a stable address while the authoritative history remains available.

An all-container HAProxy run also exercised the application exchange and listener process loss. That fixture used distinct unit names for its listeners. The container backend shares the host kernel and needs a builder with `uid-range` support. It is a faster option for proxy and service-level checks where the host kernel and namespace isolation are outside the claim. The startup and failover of real Kubernetes pods and the whole-guest outage checks use QEMU. [Pinned NixOS test driver manual](https://github.com/NixOS/nixpkgs/blob/c8885d2a398f53541d10ffc942829889bb43c941/nixos/doc/manual/development/writing-nixos-tests.section.md#test-machines-ssec-nixos-test-machines)

## Check one component
%%%
tag := "verification-focused"
%%%

An edit confined to one program should leave unrelated programs’ derivations unchanged. Build the scheduler with `nix build -L --no-link .#hydra-scheduler-unwrapped`. The scheduler app also supplies the SQLite executable. The `hydra-lean-runtime` package collects the production executables available on the target platform.

Nix follows each Lean executable’s imports through `packaging/lean-imports.json` and links it separately. Rust workspace packages have separate Nix builds.

Build the membership contract, registration protocol, in-memory directory and admitted evaluation adapter independently with `nix build --no-link .#hydra-lib-directory-api .#hydra-lib-directory-session .#hydra-lib-directory-memory .#hydra-lib-admission-rpc`. The membership library defines route observations for a reservation identity. The registration protocol adds the shared session vocabulary for conditional changes and retries. The in-memory directory requires only the membership library. All three directory libraries exclude the queue, SQL adapters and worker RPC. The `hydra-lib-admission` library can use a supplied evaluation endpoint without importing the evaluator RPC adapter.

Build the directory and elasticity integrations separately with `nix build --no-link .#hydra-lib-elasticity-runtime .#hydra-lib-directory-postgres .#hydra-lib-elasticity-kubernetes .#hydra-lib-directory-scheduler .#hydra-lib-elasticity-scheduler`. The named queue runtime checks the role and configured destination against a snapshot. The Kubernetes observer can refresh an enrolled worker through either storage provider. The scheduler commands select PostgreSQL and read the queue pins from SQLite. Refresh leaves scaling and launch authorization to the warm pool and worker.

Build the {bpref "direct-jobset-profile"}[direct gateway] alone with `nix build -L --no-link .#hydra-direct-gateway-unwrapped`. If your Lean code relied on transitive imports, add the modules it needs explicitly.

:::table +header
* * Direct gateway imports
  * Additional client import
* * `HydraNix.Direct` for selected builds
  * `HydraNixExecution.Agent` for replica staging
* * `HydraPlacementApi.Snapshot.Basic` for indexed planning and validation
  * `HydraPlacement.Snapshot` for the reference model and the {bpref "snapshot-planner-equivalence"}[planner] and {bpref "snapshot-validation-equivalence"}[validator] proofs
* * `HydraJobsetApi.Protocol.JobsetGateway.Core` for checked replies
  * `HydraJobsetLaws.Protocol.JobsetGateway.Handler` for {bpref "jobset-gateway-substitution"}[caller trace proofs]
:::

The direct pool defaults to `planFast` and checks proposals with `validateFast`. In proofs relating them to the reference operations, rewrite with `Snapshot.plan_eq_fast` and `Snapshot.validate_eq_fast` where `rfl` no longer suffices.

`HydraStoreApi.Evaluation` and `HydraStoreApi.Realization` import `Mathlib.Data.Set.Operations`. Import `Mathlib.Data.Set.Basic` or `Mathlib.Data.Set.Prod` explicitly if you need their additional lemmas.

In the pinned Lean shell, regenerate the graph after changing imports, source paths or Lake targets with `lean -DwarningAsError=true --run packaging/LeanImports.lean --update-imports`. Run `nix build --no-link .#checks.x86_64-linux.lean-imports` to compare it with source headers. Use `--check` in place of `--update-imports` to build the workspace, check visibility and typecheck standalone fixtures. It defers `nixos-tests/lean-denotation.lean` to the Linux VM that supplies SQLite.

With flake inputs cached, run `python3 scripts/check-isolation.py` in the same shell. It compares package paths after edits to temporary copies of tracked files. Build the affected component and run its fixtures to check linking and execution.

At `582701e4`, the Linux isolation check passed for 29 Lean executables and their consumers across 69 variants. The standalone scheduler reads a retained quote through the evaluation interface. The managed warm worker executable uses launch preparation, while footprint measurement stays with the evaluator and regular worker that expose it. The managed warm wrapper passes the regular worker’s executable path for detached execution. The check tracks that package dependency separately from the managed executable’s imports.

At `d5e69b2f`, the Linux isolation check passed for 30 Lean executables and their consumers across 70 variants. The {bpref "managed-warm-worker-service"}[PostgreSQL supervisor] wrapper now passes the path to the {bpref "managed-warm-named-executor"}[dedicated executor]. Neither executable imports Hydra’s SQLite recovery adapter.

The x86-64 Linux packages at `2950dd58` measured 595,354,136 uncompressed NAR bytes for the supervisor’s closure and 325,305,840 for the executor’s. The supervisor closure includes the executor and, through Nix, the SQLite library. The executor closure excludes SQLite. Neither closure contains the regular worker or the `sqlite3` command.

At `9545b0002`, the [isolation check](https://github.com/ConnorBaker/hydra/blob/9545b00021a7d2f54e820216244f5360c4668670/scripts/check-isolation.py) passed for 31 Lean executables and their consumers across 71 variants. On x86-64 Linux, Nix evaluated `hydra-scheduler-postgres` to the same derivation (hash prefix `vaxcxy3n`) at `d04d95e63` and `9545b0002`. The new {bpref "managed-warm-scheduled-evaluator"}[PostgreSQL evaluator reconciler] had a separate derivation (hash prefix `c2fww9y6`). These results cover evaluation only.

At `f669034a0`, the [x86-64 Linux isolation check](https://github.com/ConnorBaker/hydra/blob/f669034a099c2db705e68a1a988f41def2f5d8e0/scripts/check-isolation.py) passed for 32 Lean executables and their consumers across 72 variants. The {bpref "managed-warm-assigned-issuer"}[managed issuer] and {bpref "managed-warm-worker-service"}[supervisor] share the retained Nix transcript reader. Changing `hydra-managed-build` changed the supervisor’s derivation and left the issuer’s unchanged. The issuer excludes the launch helper from its imports. This check covers source selection and derivation evaluation.

At `c0e8a9a0`, the import check validated 116 library roots and 712 direct local requirements. The Linux isolation check covered 26 executables and their consumers across 66 variants. All nine API leaves and nine core leaves excluded implementation packages from their transitive imports. Six sampled Nix outputs matched the exact filtered source sets and bytes.

For each x86-64 Linux output, the Hydra libraries in `ldd -r`, `nix-store -qR` and the Lean imports agreed. Closure sizes count uncompressed NAR bytes. The {ref "interface-client-check"}[combined interface client] ran with 28 local modules and refused imports of the worker entry point, gRPC delivery and SQLite notifications.

:::table +header
* * Output
  * Hydra libraries
  * Closure bytes
* * Scheduler
  * 54
  * 334,399,688
* * Worker
  * 46
  * 333,118,488
* * Web gateway
  * 63
  * 342,007,304
* * HiGHS scheduler
  * 9
  * 320,778,008
* * Jobset API runtime
  * 1
  * 183,317,832
* * Notification JSON runtime
  * 5
  * 308,253,024
:::

Nix evaluation on both Linux targets selected `systemd-run` for the worker and evaluator. The Apple Silicon Darwin configuration omitted those settings and the managed build and phase collector programs. It selected the libproc telemetry check and dynamic libraries with Darwin install names. The Arm targets were checked by evaluation only.

At `fd3689103`, BuildIngress reads route configuration without importing the planning, forecast or placement implementations. The managed setup command imports registration policy without the Nix execution package. The component import check passed after integration. Offline Nix dependency evaluation and the BuildIngress replay fixture passed during review of `d5af5960f`. The service entry points at that revision rejected a mismatched worker endpoint and provisioned PostgreSQL with the expected registration policy.

At `0871956e4`, the full Linux isolation check passed for 35 executables and their consumers across 76 variants. The joint build verifier depends on the packaged managed build helper. The release journal verifier depends on the SQLite registration and recovery adapters used by its fixture.

Run the packaged journal, recovery, allocation and publication checks with this command. It uses pinned Lean and service executables and requires no KVM guest.

```
nix build -L --no-link .#checks.x86_64-linux.lean-laws
```

Build logs name the fixtures as they run. Use the {ref "retained-publication-check"}[retained-publication check] or `nix build -L --no-link .#checks.x86_64-linux.iets-inventory-journal` for focused evidence. For another check listed in `scripts/test-lean-linux.sh`, substitute its target name for `lean-laws`. See {ref "local-injected-checks"}[local fault injection] for examples.

At `d15ac28d`, `lean-laws`, `build-ingress`, `delivery-routes` and `lean-imports` passed on x86-64 Linux. The checks cover protected invocation replay, held grants after missing planner advice, and lost publication receipts recovered from retained state.

At `04c4aebc` on x86-64 Linux, `lean-laws` and `lean-imports` passed. Nix built `hydra-realization-worker`, `hydra-realization-worker-image`, `hydra-scheduler` and `hydra-local`. In `WorkerGzip.lean`, the packaged worker and its detached executor started with an empty `PATH` and decoded gzip replies from a loopback peer. The unwrapped worker failed the same route check.

On Linux, run `python3 nixos-tests/test-lease-gate.py "$TMPDIR"` in the pinned development environment. The temporary filesystem must support file leases and `/proc/sys/fs/lease-break-time` must exceed 15 seconds. The helper's six cases cover both import orders, a lost or replaced reader, a lost lease owner and a timeout.

## Check a joint Nix result across processes

At `fbacc9c0f755427a3b9c8c292278b3829ab79250`, run `nix build -L --no-link --print-out-paths .#checks.x86_64-linux.managed-nix-evidence`. The x86-64 Linux VM passed in 16.09 seconds of test script time and 16.11 seconds through cleanup. The result was `/nix/store/gbl3bm4hybx4ryjdsza41wydi2gp2q47-vm-test-run-hydra-managed-nix-evidence`.

The [guest driver](https://github.com/ConnorBaker/hydra/blob/fbacc9c0f755427a3b9c8c292278b3829ab79250/nixos-tests/managed-nix-evidence-script.nix) ran separate `hydra-check-managed-nix-evidence --joint` processes for the build, completion and replay. The [compiled fixture](https://github.com/ConnorBaker/hydra/blob/fbacc9c0f755427a3b9c8c292278b3829ab79250/nixos-tests/ManagedNixEvidence.lean) called the {bpref "nix-static-terminal"}[local worker session] directly with SQLite. The systemd service ran `hydra-managed-build --run-managed-nix-rooted-build` with Nix 2.35.6. The resulting report covered exactly `dev` and `out` from a derivation that also declared `extra`. The next process recovered the protected record, checked both NAR identities, committed the original reference containing the dispatch identity and ordered rows and released the slot after confirming quiescence. Replay returned the same record.

Before completing a second independent request, the driver removed both provisional roots in each history, deleted all three outputs and rebuilt the input-addressed derivation. Both paths stayed the same. The NAR for `dev` kept its size and changed its hash. The worker refused completion, left the decision pending and kept the slot charged. The first history still replayed its original result. That run exercised gRPC for the scalar worker only.

## Check a joint grant through the packaged worker

At `cfbe8be869413d62ca6a49e4025471eec0068282`, run `nix build -L --no-link --print-out-paths .#checks.x86_64-linux.managed-nix-evidence`. The x86-64 Linux VM passed with result `/nix/store/rppsvkx4dmkv5v7jpb80hqfj38vk8x5p-vm-test-run-hydra-managed-nix-evidence`. The driver reported 39.28 seconds for the entire script and 39.32 seconds through cleanup. These times include guest setup and the earlier direct checks, including the same-path NAR change. They give no per-build performance estimate.

The [guest driver](https://github.com/ConnorBaker/hydra/blob/cfbe8be869413d62ca6a49e4025471eec0068282/nixos-tests/managed-nix-evidence-script.nix) started the packaged `hydra-realization-worker --serve-joint` under systemd on `127.0.0.1:50080`. For each independent SQLite history the [compiled client](https://github.com/ConnorBaker/hydra/blob/cfbe8be869413d62ca6a49e4025471eec0068282/nixos-tests/ManagedNixEvidence.lean) seeded and recovered an exact grant, then used the {bpref "joint-worker-command"}[v2 gRPC listener]. The worker refused a different scope, claimant, assignment, sibling selection or path constraint. The managed helper invoked Nix 2.35.6 for `dev,out` together. After a worker restart, changing the recorded length of `dev` in the proposed reference left the decision pending. The original reference committed byte for byte. Settlement before retention failed and left the slot held.

* In the normal case the worker established a successor binding for both outputs and removed both provisional links.
* To simulate an interrupted handoff, the fixture independently installed the successor, checked rejection of another attachment on the same roots and removed only the provisional `dev` link. A replacement worker confirmed the successor and removed the remaining link.
* With the same link missing and no successor, retention failed. The `out` link survived, no successor appeared and the slot remained charged.

In both successful cases the client compared the returned handle with the registry reference. Settlement released capacity once and a retry released nothing. The fixture then released the successor and deleted the outputs. A new worker returned the same historical bytes and refused to pin them again.

This single-guest run used direct fixture grants. Automatic scheduler submission, cross-host delivery, leader failover and continuous protection between observations require separate evidence.

## Check one registered family through the packaged scheduler
%%%
tag := "check-joint-scheduler"
%%%

At `afddde37524cd054f8bc97a101870ed5fdb8edab`, run `nix build -L --no-link --print-out-paths .#checks.x86_64-linux.managed-nix-evidence`. The x86-64 Linux VM passed with result `/nix/store/c3zsyxn5029z4zjjqb0689mx9jd2jhqg-vm-test-run-hydra-managed-nix-evidence`. The driver reported 52.61 seconds for the script and 52.90 seconds through cleanup. The scheduler case ran from 43.19 to 52.58 seconds, including setup and replay.

The [compiled fixture](https://github.com/ConnorBaker/hydra/blob/afddde37524cd054f8bc97a101870ed5fdb8edab/nixos-tests/ManagedNixEvidence.lean#L168-L219) staged the evaluator grant and appended one report declaring `dev`, `out` and `extra` to the protected SQLite journal. The materializer registered the requested family at `["ci","pkg"]`. No evaluator process ran in this case.

The [guest driver](https://github.com/ConnorBaker/hydra/blob/afddde37524cd054f8bc97a101870ed5fdb8edab/nixos-tests/managed-nix-evidence-script.nix#L234) checked that the realization ledger had no grants. The packaged `hydra-scheduler reconcile CONFIG --joint --once` produced one grant for operation 7 and assignment 0, holding one slot. Separate `hydra-scheduler execute-realizations CONFIG --joint --once` visits reached the packaged `hydra-realization-worker --serve-joint` over loopback gRPC under systemd. The managed helper invoked Nix 2.35.6 for `^dev,out` together.

The visits returned `waiting` then `settled`. The slot was free. The saved child reference matched the successful ledger decision byte for byte. Its ordered rows named only `dev` and `out`, matched the expected paths and agreed with independent `nix path-info` reads of both NAR hashes and sizes. The driver checked the successor key against the original history, request and generation. After restarting the worker, repeating admission and execution returned `historical` with the same single released grant, reference and successor.

This {bpref "joint-scheduler-visit"}[scheduler visit] used one explicit enrollment in one guest. Existing outputs could be reused. These timings give no cold-build estimate. Live evaluation, automatic discovery, cross-host execution, leader failover and continuing artifact protection remain separate obligations.

## Check local launcher profiles
%%%
tag := "check-launcher-profiles"
%%%

From a checkout with cached inputs, compare the launcher derivations without building them. Run the second command on each host to build its three profiles.

```
nix eval --offline --impure --json --file scripts/check-platforms.nix
nix build --no-link .#hydra-local-direct .#hydra-local-web .#hydra-local
```

At `dd8b4871`, all three profiles evaluated for `x86_64-linux`, `aarch64-linux` and `aarch64-darwin`. The check compares wrapper paths and supervisor arguments. All profiles package the Perl UI. The full launcher also packages the evaluator, worker, health probe, scheduler with reference planner and HiGHS planner. The deployment file selects which roles start.

On x86-64 Linux at `dd8b4871`, `nix build --no-link .#checks.x86_64-linux.local-hydra` passed all eight {ref "check-browser-replay"}[launcher VM checks]. The web-only launcher rejected bundled roles and ran a cold build through a separately supervised evaluator and managed worker. The receiving path and bytes matched, with one evaluation and one managed execution. Both providers stayed healthy after web shutdown. The guest also checked direct and bundled operation, exact replay and the charge retained by an ordinary worker.

The [native Arm Linux direct run](https://github.com/ConnorBaker/hydra/actions/runs/49751828121) at `4f61a784` built the same `hydra-local-direct` derivation as `dd8b4871` (`/nix/store/mqnjgs6p74nrsvgfakydzpxd1123cxl7-hydra.drv`). Iets evaluated the marked input submitted through the Perl form. Run 1 reported `greeting.out` at `/nix/store/xn3cl5s9ijr9jxfdc80vd04fyfpdcn9i-hydra-local-greeting`. The Nix daemon’s cgroup peaked at 13,803,409,408 bytes on a 15 GiB runner with no out-of-memory kills.

The [native Arm Linux service run](https://github.com/ConnorBaker/hydra/actions/runs/49755125264) at `dd8b4871` exercised two deployments.

* `hydra-local-web` used separately built `hydra-evaluator-worker` and `hydra-realization-worker` processes. Both original processes answered gRPC health probes at their original endpoints after web shutdown. The output was `/nix/store/7ji19gd5g0sa1p4blmjplwmaslrajpn9-hydra-local-greeting`.
* `hydra-local` started both roles itself. The output was `/nix/store/5g376dd6yhswcbzbph2w4xv0z2rm17yl-hydra-local-greeting`.

In each service deployment, run 1 matched the registration, evaluator report and worker request 0. The ordinary worker’s `retired-claimed` launch still held one slot when sampled. All three Arm host checks verified the derivation and output with the Nix daemon and read the fresh marker and exact greeting bytes.

Apple Silicon Darwin has package evaluation evidence only. The direct profile targets local Iets and Nix. The web-only profile can route managed evaluation and realization to Linux providers with systemd and the required execution authority. The full profile can select local scheduling and planning. For local evaluation omit `managedIets`. Bundling an ordinary worker without `managedNix` requires `allowUnsettledWorker` and leaves the hold charged after a result. Use Linux providers for cgroup accounting, freeze and thaw and phase collection. The separate {ref "check-darwin-telemetry"}[process check] exercises libproc. See {ref "host-capability-deployment"}[host capabilities] before assigning reusable capacity.

## Check Darwin process telemetry
%%%
tag := "check-darwin-telemetry"
%%%

Native verification remains open. GitHub Actions allocated no runner for the attempts on `macos-15` or the [retry on macos-26](https://github.com/ConnorBaker/hydra/actions/runs/49776233983). Neither image ran the test.

On Apple silicon, run this in Bash from the repository root. The check builds the libproc helper, a test worker and the scheduler projection. A local cache hit requires a rebuild for fresh observations.

```
set -eo pipefail
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
test "$(uname -sm)" = "Darwin arm64"
test "$(nix eval --impure --raw --expr builtins.currentSystem)" = aarch64-darwin
check=(nix build -L --no-update-lock-file --no-link --builders '' --max-jobs 1
       .#checks.aarch64-darwin.hydra-darwin-process-telemetry)
"${check[@]}" 2>&1 | tee .lake/telemetry.log
if ! grep -Fq 'Darwin process profile {' .lake/telemetry.log; then
  "${check[@]}" --rebuild 2>&1 | tee .lake/telemetry.log
fi
grep -Fq 'Darwin process profile {' .lake/telemetry.log
grep -Fq 'Darwin departed fixture {' .lake/telemetry.log
nix run --no-update-lock-file --builders '' --max-jobs 1 \
  .#checks.aarch64-darwin.hydra-darwin-process-telemetry.replay -- --log .lake/telemetry.log
```

The scheduler should accept the supervised process’s CPU and physical footprint and reject missing runnable demand, charged memory and a request for the whole population. The worker reports its grandchild’s identity before sampling and reaps it between readings. Positive terminal CPU from `wait4` witnesses work but supplies no live interval.

The workflow runs the pinned population replay after acquisition. Preserve the unmodified log from one run with its Git revision. Replay requires exactly one busy profile and one fork fixture from the same supervised process. It rejects mismatched process identities and checks that reusing the parent’s recording cannot supply the missing member. On Linux, replay that log in a prepared `nix develop .#lean` shell at the recorded revision.

```
set -e
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
lake build @hydra-lib-metering-laws
lake env lean -DwarningAsError=true --run lean-tests/compute/DarwinPopulation.lean --log .lake/telemetry.log
```

The {bpref "meter-population-cpu"}[CPU comparison] accepts the parent alone and requires the two-member total to remain unavailable. A measured zero counts as a reading. Each provider must establish its own roster, common event and disjoint coverage. The {bpref "macos-realization-telemetry"}[open obligation] includes binding a launch to the admitted execution and retiring the meter across retries. The fixture establishes neither delegated coverage nor permission to release capacity.

## Choose an opt-in run

The grouped Linux suite runs the HiGHS and producer-recovery comparisons and the external PostgreSQL route quota check. Use the commands below to rerun those checks or select additional ones. Budget for the host and image layers in addition to guest memory. A Nix cache hit reuses earlier observations.

### Build directly or schedule a jobset
%%%
tag := "check-jobset-commands"
%%%

The {ref "iets-grpc-direct-check"}[direct Iets test] needs two guests with 2 GiB each. The {ref "local-scheduled-checks"}[local launcher] exercises the scheduled web path.

```
nix build -L --no-link .#hydraJobs.nixosTests.iets-grpc-direct.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.local-scheduled-hydra.x86_64-linux
```

Follow {ref "scheduled-web-checks"}[a form submission] or compare {ref "scheduled-host-competition"}[two destinations]. The three competition guests allocate 7 GiB in total.

```
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-two-hosts.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-competition.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-shared-slot.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-repair.x86_64-linux
```

The two-host example checks the producer’s local result while the controller lacks the derivation and output. The following tests use two controllers and one PostgreSQL writer. The second also checks that recovery preserves a planned worker grant when a controller stops.

```
nix build -L --no-link .#checks.x86_64-linux.postgres-headless-reconciliation
nix build -L --no-link .#checks.x86_64-linux.postgres-planned-reconciliation
```

The one-host {bpref "postgres-child-settlement"}[named child check] follows a managed worker through local Nix execution and recovery of the original named charge after lost settlement replies. The {bpref "postgres-realization-command"}[scheduler variants] check the installed command’s first Start and the same occurrence at drain. The replay variant blocks release before it takes effect, then verifies recovery by a replacement scheduler with the worker offline.

The interrupted variant passed at `7549ca41` in 39.73 seconds (39.95 including cleanup). Both charges survived the scheduler’s Start deadline. The original worker committed the delayed claim and became active before scheduler replacement. The check counted one matching claim insertion attempt through retirement and verified offline release of the named charge. The fixture was integrated at `8d215c7c`.

```
nix build -L --no-link .#checks.x86_64-linux.postgres-named-child-scheduler-interrupted
```

### Compare evaluators and transfer the results
%%%
tag := "check-comparison-commands"
%%%

Compare {ref "scheduled-live-comparison"}[evaluation and scheduling] first. For end-to-end delivery choose a {ref "scheduled-cross-host-checks"}[cross-host comparison] below.

```
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-evaluator-comparison.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-evaluator-comparison-overlap.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-evaluator-comparison-live.x86_64-linux
```

Each cross-host comparison defines eight guests. After the input origin shuts down, the providers run in succession alongside the input replica. Allow 5 GiB for the active controller and evaluator, plus memory for the replica. The evaluator shuts down before the receiver starts. At that point allow 4.5 GiB for the controller and receiver, plus memory for the replica.

```
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-comparison.x86_64-linux
nix build -L --no-link .#checks.x86_64-linux.scheduled-jobset-comparison-highs
nix build -L --no-link .#checks.x86_64-linux.scheduled-jobset-comparison-producer-recovery
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-comparison-niks3.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-comparison-shared-slot.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.scheduled-jobset-comparison-live.x86_64-linux
```

### Inspect scheduling decisions and resource samples
%%%
tag := "check-placement-commands"
%%%

Use {ref "check-measurement"}[the scheduler experiment] to compare decisions on the same workload. For the separate tests of process and Pod behavior, see the commands for {ref "check-cpu-arbitration"}[pausing a build] or {ref "check-pod-timing"}[starting a fresh Pod].

```
nix build -L --no-link --print-out-paths .#hydraJobs.nixosTests.scheduler-measurement.x86_64-linux
```

The printed store path for `scheduler-measurement` contains `measurement.json` with the workload, forecast, common result and placement decisions. The adjacent `live-placement.json` records the three live placement decisions, report counts and charges through settlement. The CPU readings appear in `HYDRA_LIVE_PLACEMENT` log entries. Six `HYDRA_MIXED_PLACEMENT` lines give planner and validation replay times and child launch and completion bounds, wrapper rendezvous costs and overlap of the first two waits in nanoseconds for the paired mixed batches. Timing and resource samples for the four forecast benchmark runs appear together on one labeled line in the build log. A cache hit collects no new samples. To extract the JSON if the build log is available, run

```
nix log .#hydraJobs.nixosTests.scheduler-measurement.x86_64-linux \
  | sed -n -e 's/^.*HYDRA_SCHEDULER_MEASUREMENT //p' -e 's/^.*HYDRA_MIXED_PLACEMENT //p'
```

For fresh samples after a cached build, add `--rebuild` to the measurement build command above and read the line in the live `-L` output.

### Compare warm workers

Run the three-guest checks for {ref "warm-worker-checks"}[scaling on demand], {ref "warm-pressure-checks"}[prewarming] or {ref "warm-jobset-checks"}[two live forms] from their individual instructions. For comparable measurements, use {ref "warm-transfer-checks"}[the paired command] to keep the outputs and logs of these two targets.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-transfer.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-warm-transfer-reference.x86_64-linux
```

### Interrupt an active deployment
%%%
tag := "check-loss-commands"
%%%

Run `nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-gateway-api.x86_64-linux` for the opt-in Envoy Gateway reconciliation test.

The PostgreSQL component uses three guests with 12 GiB of memory in total and three 8 GiB virtual disks. Each {ref "kubernetes-failure-checks"}[four-guest failure scenario] allocates 16 GiB of guest memory and four 20 GiB virtual disks.

```
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-postgres-component.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-hydra.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-hydra-evaluator-loss.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-hydra-builder-loss.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-hydra-source-loss.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-concurrent-gateways.x86_64-linux
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-concurrent-gateways-writer-loss.x86_64-linux
```

The six-guest Patroni registry test passed at `3bd9c0df` on x86-64 Linux in 202.25 s. Both standbys had applied the committed registration before the driver powered off the writer. Patroni promoted the synchronous standby. The caller recovered the exact receipt at the original RPC address after losing the reply. In this run 31.78 s elapsed from the start of the crash to the end of the replay and conflict checks. A second host registered a fresh trigger. The former writer rejoined read-only with both rows. This covers one registry authority under power loss. Fencing a partitioned writer and protecting the other authorities remain open.

```
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni
```

The six-guest Patroni jobset test passed at `5e9500f9f` on x86-64 Linux in 247.02 s (247.94 s including cleanup). The browser discarded the redirect after registration committed. Once the first build settled and both standbys applied its publication, the driver powered off `db2`. An open transaction lost its connection. Patroni promoted the synchronous standby `db1`, whose WAL timeline forked at `0/5180098`, beyond the protected position `0/514E000`.

Measured from writer loss, the original form recovered run 1 at the same browser address after 32.76 s. A second jobset went through remote evaluation and a cold build. By 57.63 s the receiver had verified run 34’s output. Both closures survived receiver garbage collection under their original roots. The former writer rejoined read-only with both histories and rejected a write (`25006`). The application hosts and services stayed up. This test leaves partition fencing and application failover open.

```
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-retained
```

The {ref "bare-metal-nixos-ha"}[application host replacement test] passed at `5278991fb` on x86-64 Linux in 194.10 s (195.84 s including cleanup). After both standbys had applied the settled result, the driver cut power to the application host, checked that the VM had exited and confirmed that the browser address was unavailable. It moved only the receiver disk image to a cold spare and checked that the device and inode were unchanged. The three Patroni voters, evaluator and worker stayed up. The PostgreSQL writer, synchronous standby and timelines stayed unchanged.

The spare collected garbage on the receiver before starting the listener. At the original browser address, the same form recovered run 1 after 25.08 s from power loss, before the spare staged any derivations or started reconciliation. Hiding the publication manifest left the build successful but removed the retention claim and output path. Restoring the manifest restored both. The spare then staged only the fresh derivation and started its reconciler. It verified the new output 40.64 s after power loss. Both closures survived another collection under their original roots. The driver performed the disk and address handoff. Automatic takeover and recovery after disk loss remain open.

```
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-application-loss
```

The seven-guest {ref "bare-metal-nixos-ha"}[application replica test] passed at `e2f0333d7` on x86-64 Linux in 187.67 s (188.57 s including cleanup). The browser discarded the redirect after registration committed. The answering host’s reconciler drove the first build. With the worker’s output locked, the second reconciler joined. Both read the same charged dispatch and both PostgreSQL standbys applied the pending launch before the driver powered off the answering host.

Keepalived moved the browser address to the surviving host. By 4.93 s from the start of the crash, the original form had recovered its run, a changed request had returned a conflict and the driver had verified the same charge, executor and build. After the driver released the lock, the original request settled and the surviving host accepted a fresh jobset. The same worker completed its distinct cold build. The browser replayed both forms. The driver checked both native results against the worker’s output bytes, NAR hashes, sizes and references.

The PostgreSQL writer, evaluator and worker stayed up. This run covers one application host loss with a retry at the same address. It leaves continuous availability and automatic takeover of a retained publication destination open.

```
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-replicas
```

The separate six-guest test at `acff0ce4` cut only the writer’s access to etcd’s client endpoints. Both standbys had applied the protected registration. The old host stayed up. Its existing transaction failed and a direct write returned SQLSTATE `25006` before a surviving voter confirmed the original leader key and lease. Demotion checks finished 12.96 s into the scenario. After automatic promotion, exact replay and conflict checks finished at 32.05 s. The old host caught up read-only with both registrations. The script took 176.53 s (177.27 s including cleanup). This run assumes a responsive host and a working etcd majority.

```
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-patroni-dcs-loss
```

The {ref "bare-metal-nixos-ha"}[routed bare-metal fixtures] passed at `5bd69b60` on x86-64 Linux. The independent builder and evaluator tests took 127.5 s and 130.4 s respectively. Each uses eleven guests, with at most seven running at once. After settled host loss the unaffected role stays live and the original browser address recovers the saved receipts and admits fresh work. The builder test also keeps a detached execution charged across a listener restart.

```
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-routed-builder .#checks.x86_64-linux.nixos-ha-routed-evaluator
```

The seven-guest {ref "bare-metal-nixos-ha"}[controller loss test] passed at `42459b731` on x86-64 Linux in 62.60 s (63.17 s including cleanup). The driver powered off the remote reconciler after evaluation settled, while the managed build held the only slot. The same browser address replayed the original trigger and accepted a second jobset. Both gateways agreed on each durable replay receipt. The second registration waited without an evaluator launch until the fixture started `hydra-web-gateway --reconcile` on the surviving execution host.

The second evaluation ran. PostgreSQL committed a refusal of the second build’s reservation while the original build kept the same process, start time and launch occurrence. The second build reused the slot only after the first launch retired with whole-action join evidence. Both runs succeeded. The gateway could report pending while checking retained evaluator reports. The test retried that observation alone. A third, previously authorized jobset produced its first output. The earlier receipts and results still matched, with three evaluation launches and three build invocations in total.

The frontend and database service identities matched before and after the crash. Both PostgreSQL pairs retained their original roles. Automatic controller replacement and recovery during simultaneous authority loss remain open. The result was `/nix/store/k8rhlanwayxcxaqx268h60dq40lss41h-vm-test-run-hydra-nixos-ha-routed-controller-loss`.

```
nix build -L --no-link .#checks.x86_64-linux.nixos-ha-routed-controller-loss
```

The two PostgreSQL route scenarios exercise shared quota and retained publication.

```
nix build -L --no-link .#checks.x86_64-linux.postgres-external-route-gateway .#checks.x86_64-linux.postgres-external-evidenced-worker-gateway
```

### Traverse a full release

For {ref "full-release-streams"}[a comparison of both evaluators], use the release driver. For a full traversal with Iets alone, run the opt-in matrix below. Read `summary.json` under the resulting `result` link for the report counts, runtimes and selected derivations for both revisions.

```
nix build -L .#hydraJobs.nixosTests.nixpkgs-release-matrix.x86_64-linux
```

{include 0 HydraDocs.Verification.Evaluation}

{include 0 HydraDocs.Verification.Replay}

{include 0 HydraDocs.Verification.Registration}

{include 0 HydraDocs.Verification.Jobsets}

{include 0 HydraDocs.Verification.AcrossHosts}

{include 0 HydraDocs.Verification.Releases}

{include 0 HydraDocs.Verification.Completion}

{include 0 HydraDocs.Verification.Dispatch}

{include 0 HydraDocs.Verification.Grpc}

{include 0 HydraDocs.Verification.Injected}

{include 0 HydraDocs.Verification.LibraryReuse}
