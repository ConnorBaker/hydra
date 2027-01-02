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

{ref "verification-commands"}[Run the Linux suite] or {ref "verification-focused"}[select a target]. Full release comparisons and multi-host failure tests run separately. See the {ref "library-reuse-survey"}[library reuse survey] for checked Mathlib/Batteries/CSLib correspondences.

:::table +header
* * Operational question
  * Where to look
* * Open-producer reports / replay
  * {ref "check-open-producer"}[First build], {ref "check-journal-replay"}[journal replay], {ref "check-report-ranges"}[ranges], {ref "check-report-backlog"}[backlog]
* * Evaluator agreement
  * {ref "evaluator-comparison-check"}[Small snapshots], {ref "full-release-streams"}[full Nixpkgs streams]
* * Browser trigger replay
  * {ref "check-browser-replay"}[Trigger receipt], {ref "check-concurrent-gateways"}[gateway replacement]
* * Cold-store workers & Pods
  * {ref "scheduled-cross-host-checks"}[Input transfer], {ref "scheduled-receiver-checks"}[receiver delivery], {ref "warm-jobset-checks"}[warm activation]
* * Placement & locality
  * {ref "check-planner"}[Planner replies], {ref "check-load"}[demand], {ref "worker-locality-checks"}[missing inputs], {ref "warm-transfer-checks"}[cache traffic], {ref "warm-pressure-checks"}[pressure]
* * Settlement & failover
  * {ref "check-managed-settlement"}[Descendant exit], {ref "check-grant-retry"}[reservation recovery], {ref "check-promotion"}[promotion], {ref "kubernetes-failure-checks"}[Kubernetes recovery]
:::

# Protocol coverage
%%%
tag := "check-protocol-coverage"
%%%

Sequence diagrams show a particular exchange; local session states also include refusals, uncertainty, and retries.

:::table +header
* * Responsibility
  * Checked boundary
* * Browser & trigger registry
  * Scoped parent confirmation, exact submission replay, applied-prefix page recovery: {bpref "jobset-gateway-exchange"}[Command], {bpref "native-trigger-registry-refinement"}[Register], {bpref "protected-trigger-page"}[Page]
* * Evaluator
  * Protected Start and range authority/source/ordinal checks: {bpref "qualified-acknowledged-range"}[Range serving]
* * Planner & grant authority
  * Snapshot reply validation and exact grant retry: {bpref "snapshot-placement-service"}[Planning], {bpref "reserved-grant-cut-replay"}[Grant]
* * Worker control
  * Scoped Observe, route/history pinning, and quiescence separation: {bpref "sqlite-held-service"}[Observation], {bpref "worker-cache-start"}[Retirement]
* * Directory & warm pool
  * Identity/revision edits and idle gate closure: {bpref "executor-registration"}[Directory], {bpref "warm-pool-turns"}[Warm pool]
* * Notification & artifact delivery
  * Inbox survival vs. sender ack and receiver Install on miss: {bpref "named-delivery-session"}[Delivery], {bpref "receiving-client-agreement"}[Receiver]
:::

The packaged `lean-laws` suite inspects installed service entry points for unchecked gRPC dispatch and exercises the browser HTTP gateway, registry, evaluator, placement, worker, directory, warm pool, notifications, and artifact delivery.

# Reproduce the checks
%%%
tag := "verification-commands"
%%%

On x86-64 Linux, set `TMPDIR` inside `.lake/tmp` before running Nix:

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build -L --no-link .#hydra-design-manual
bash scripts/test-lean-linux.sh
```

`scripts/test-lean-linux.sh` snapshots the flake once and runs standalone checks (`lean-tests/`, `packaging/`, `subprojects/nar-transfer/`) and NixOS VM checks (`nixos-tests/`). Individual checks include `.#checks.x86_64-linux.build-ingress`, `.#checks.x86_64-linux.lean-laws.tests.build-notifications`, and `.#hydra-design-manual.tests.layout`.

The manual package runs `vbp check`, `scripts/check-blueprint-graph.cjs`, and layout verification, linking every `open-obligation` claim to its primary statement. During elaboration `HydraDocs.Publishing.checkPremises` also tries to derive a contradiction from the outer binders of each cited theorem using bounded `grind` and kernel checking. It skips statements without binders and explicit conclusions of `False`. Failure to derive a contradiction does not establish reachability. In particular, the earlier POST and GET mismatch required unfolding the shared registration history.

Use `lean -DwarningAsError=true --run packaging/LeanImports.lean --check` for the model witnesses. `ProtectedReplay` checks the {bpref "trigger-history-epoch"}[original epoch] with a guarded codec result. `PromotedService` starts the {bpref "deployed-multi-service-conformance"}[read] at the recovered state. `RestartHistory` separately covers a committed, unanswered tail. `PartitionHandoff` checks the independent supervisor. `StandingGrant` exercises the finite {bpref "scheduler-progress"}[live grant] branch, not infinite fairness. `ServiceOpportunity` contrasts an answer with a continuously enabled but unserved request. `ReleaseValidator` transfers both tied selections and `PublicationOrder` contrasts an epoch check with the {bpref "guarded-release-order"}[guarded update]. These model cases are not deployed traces.

For PostgreSQL progress, see the [lock-order register](https://github.com/ConnorBaker/hydra/blob/vibe-coding/denotational-design/docs/plans/postgres-progress.md). Run `python3 -I scripts/check-postgres-progress.py` inside the Lean shell for the upstream SQL schedules. It creates a disposable socket-only cluster. The separate Lean checks exercise schema replay, admission, expansion, pool exhaustion and an unanswered worker claim. A reproduced lock cycle is not an attribution of a live incident.

## Reproduce the single-revision release checks
%%%
tag := "verification-release"
%%%

* `bash scripts/test-lean-linux.sh` for the grouped Linux suite.
* `nix build --no-link .#checks.x86_64-linux.lean-imports .#checks.x86_64-linux.nixos-ha-routed-headless`.
* {ref "check-jobset-commands"}[Scheduled competition and repair], {ref "check-comparison-commands"}[evaluator comparisons], and the six {ref "check-loss-commands"}[continued-service cases].
* `nix build --no-link .#hydra-design-manual .#hydra-design-manual-pages .#hydra-design-manual.tests.layout .#hydra-design-manual-pages.tests.previews`.

Recorded failure-to-check timings in release runs: writer power loss (77.69 s / 83.71 s), evaluator power loss (100.83 s), builder power loss (125.99 s), answering gateway scaled to zero (10.00 s), and writer power loss after gateway removal (85.52 s).

## Share a build through the SQLite controller
%%%
tag := "check-shared-subscribers"
%%%

Import `HydraAdmissionSQLite.SubscriberController`, `HydraAdmissionSQLite.SharedRealization`, and `HydraAdmission.SharedSubscribers`. Provision a pool with `historySQLite`, save that identity in `Scope`, and supply terms, admission credential, `Policy`, and `Executor` to `openControllerSQLite`. Forward authenticated commands through `request`, reconcile via `advance`, and inspect `result` and `subscribers`. `SharedRealization.lean` verifies single-build preservation when one subscriber withdraws before or during a live build, plus receipt recovery across controller replacement ({bpref "standing-policy-reconciliation"}[typed controller]).

## Checking a Lean client
%%%
tag := "interface-client-check"
%%%

Check a client against the compiled {bpref "jobset-service-interface"}[jobset interface] alone:

```
api=$(nix build --no-link --print-out-paths .#hydra-lean-jobset-interface)
LEAN_PATH="$api/lib/lean" lean --stdin <<'LEAN'
import HydraJobsetApi.Service
#check Hydra.Jobset.Service.trigger
LEAN
```

Use `hydra-lean-<domain>-interface` (`evaluation`, `placement`, `completion`, `store`) or `hydra-lean-interfaces` for all five, or `lib.mkLeanInterface` for a subset. Run `nix build --no-link .#checks.x86_64-linux.hydra-lean-interface-client` to verify `packaging/InterfaceClient.lean`.

## Service packages

Packages are organized across six planes (`foundation`, `substrates`, `storage`, `compute`, `control`, `gateways`), keeping abstract contracts, cores, semantics, sessions, and laws separate from `implementations/` adapters and `services/` entry points.

### Name a boundary

* Use the responsibility for the family directory, then the leaf role (`api`, `session`, `laws`, or `implementations/<adapter>`).
* Use hyphenated `hydra-lib-*` names for libraries, `hydra-<role>` for services under `services/<role>/`, and `Hydra<Role>Main` for service entry modules. Each library owns a unique Lean module root.
* Reserve `-unwrapped` for the underlying service build without wrapper-provided tools.
* Prefer one canonical name per responsibility; keep wire formats explicit, Blueprint anchors stable, and captions faithful to observed evidence.

### Trace a placement proposal
%%%
tag := "placement-source-map"
%%%

Under `packages/compute/placement/`: `core/` (`HydraPlacement.Model`) defines {bpref "snapshot-placement-validation"}[feasibility]; `api/` (`HydraPlacementApi.Snapshot.Basic`) defines the {bpref "placement-snapshot-interface"}[interface]; `session/` (`HydraPlacementSession.Protocol.Placement`) defines the {bpref "snapshot-placement-service"}[protocol]; `implementations/grpc/` (`HydraPlacementRpc.Grpc`) carries proposals over gRPC; and `implementations/grpc-laws/` (`HydraPlacementRpcLaws.Grpc`) proves conformance.

```
lake build @hydra-lib-jobset-api
lake build @hydra-scheduler
lake build HydraDocs
```

After changing Lean paths, imports, or Lake targets, regenerate `packaging/lean-imports.json` with `lean -DwarningAsError=true --run packaging/LeanImports.lean --update-imports` and verify with `--check`.

## Integration test backends
%%%
tag := "integration-test-backends"
%%%

NixOS tests support QEMU guests (`nodes`, full kernel/KVM isolation for Kubernetes and power-loss fixtures) and systemd-nspawn containers (`containers`, faster shared-kernel runs requiring `uid-range`).

## Check one component
%%%
tag := "verification-focused"
%%%

Build individual libraries or services with `nix build --no-link .#hydra-<target>` (e.g. `.#hydra-scheduler-unwrapped`, `.#hydra-direct-gateway-unwrapped`, `.#hydra-lib-directory-{api,session,memory,postgres}`). Verify import isolation with `python3 scripts/check-isolation.py` inside the pinned Lean shell, and check `packaging/lean-imports.json` via `.#checks.x86_64-linux.lean-imports`.

## Check launcher profiles
%%%
tag := "check-launcher-profiles"
%%%

Launcher checks evaluate all three host package sets (`x86_64-linux`, `aarch64-linux`, `aarch64-darwin`) via `nix eval --offline --impure --json --file scripts/check-platforms.nix` and exercise direct, split, and bundled Linux VM runs.

## Check Darwin telemetry
%%%
tag := "check-darwin-telemetry"
%%%

Darwin package sets evaluate cleanly; live telemetry helpers cross-compile to arm64 Mach-O. Native macOS execution and live cgroup/systemd equivalents remain open pending CI hardware.

## Scheduled competition and repair commands
%%%
tag := "check-jobset-commands"
%%%

```
nix build -L --no-link .#checks.x86_64-linux.scheduled-jobset \
  .#checks.x86_64-linux.scheduled-jobset-shared-slot \
  .#checks.x86_64-linux.scheduled-jobset-repair \
  .#checks.x86_64-linux.scheduled-jobset-competition
```

## Evaluator and cross-host comparison commands
%%%
tag := "check-comparison-commands"
%%%

```
nix build -L --no-link .#checks.x86_64-linux.evaluator-comparison \
  .#checks.x86_64-linux.scheduled-evaluator-comparison \
  .#checks.x86_64-linux.scheduled-evaluator-comparison-live \
  .#checks.x86_64-linux.scheduled-jobset-comparison-highs \
  .#checks.x86_64-linux.scheduled-jobset-comparison-niks3 \
  .#checks.x86_64-linux.scheduled-jobset-comparison-delivery
```

## Continued-service failure commands
%%%
tag := "check-loss-commands"
%%%

```
nix build -L --no-link .#checks.x86_64-linux.scheduled-jobset-comparison-wake \
  .#checks.x86_64-linux.scheduled-jobset-comparison-producer-recovery \
  .#checks.x86_64-linux.nixos-ha-routed-bridge-loss \
  .#checks.x86_64-linux.nixos-ha-patroni-worker-reboot \
  .#checks.x86_64-linux.kubernetes-hydra \
  .#checks.x86_64-linux.kubernetes-concurrent-gateways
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
