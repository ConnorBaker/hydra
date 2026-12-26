import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Jobset triggers and remote execution" =>

# Allocating invocations across registries

{bpref "native-trigger-registry"}[Disjoint ranges] require a shared allocation plan and exclusive histories. `InvocationRanges.lean` and `PostgresInvocationRanges.lean` verify exhaustion replay, conflict rejection, scope ownership, rollback freeing, and concurrent last-ID races across SQLite and PostgreSQL.

## Change the registration writer during evaluation
%%%
tag := "check-scoped-registry-handoff"
%%%

`nixos-ha-scoped-registry` pauses standby replay, acknowledges invocation 51 while a blocked evaluation holds a slot, powers off the primary, rejects promotion until replay catches up, keeps the old primary inactive on reboot, replays 51 (409 on changed `force`), and allocates 52 after settlement.

# Browser commands and recovery
%%%
tag := "check-browser-replay"
%%%

`JobsetGateway.lean` and `JobsetGateway.t` separate {bpref "jobset-gateway-exchange"}[HTTP reply validation] from {bpref "typed-gateway-registration"}[durable registration]: strict 200/404 (`unknown_jobset`/`unknown_run`) handling, segmented name preservation, `outputPath`/`reportedPath`/`publication` rules, `force` conflict rejection, and lost-reply recovery. `NamedQueueGateway.py` covers restart requests after deleting an open parent journal.

Linux VM checks (`jobset-gateway`, `local-hydra`, `stock-nix-distribution`, `jobset-distribution`, `evaluator-start`, `remote-jobset-gateway`) verify local/direct/remote form submission, build step display, run comparison, lock exclusivity, remote builder isolation, lost reply recovery, and attributed Start replay.

## Recover delivery between stock Nix guests
%%%
tag := "stock-delivery-checks"
%%%

`stock-nix-delivery` compares direct NAR delivery and signed HTTP cache transfer between stock Nix guests, cutting inter-host and local streams mid-body and verifying untrusted signatures send zero bytes. Retries complete and both closures survive GC independently after worker shutdown.

# Admission, binding, and managed evaluation

* *Gateway & shard quotas.* Linux and PostgreSQL fixtures verify single-slot blocking, lost grant/Start replies, supersession, headless release failure recovery, and atomic bootstrap rollback.
* *Producer binding & staging.* `ManagedEvalJobs.lean`, `JobsetRecovery.lean`, `TriggerRegistryGateway.py`, and `StagedInput.lean` verify descriptor matching, 31-byte token rejection, missing-tool sealing, and incomplete-cache refusal before launch.
* *Managed evaluator lifecycle.* `managed-iets-evaluator` checks whole-cgroup drain before release, detached capture survival across gRPC restart, lost manager reply retention, and 40,000-byte unary Start replay.
* *Recording & forecast.* {bpref "recording-settled-cpu"}[Per-reading audit] (`ManagedIetsUsage.lean`) checks 24 CPU increments (175,964 µs) across listener replacement and rejects tampered epochs, missing samples, or changed sources.
* *Proxy & Kubernetes ingress.* `native-ingress-recovery` (HAProxy), `envoy-ingress-recovery` (Envoy), `kubernetes-ingress-recovery` (NodePort), and `kubernetes-gateway-api` (Envoy Gateway) verify exact receipt recovery across listener failure and proxy restart.

## Reading two retained outputs of one native job
%%%
tag := "native-joint-history-check"
%%%

`NativeWorkerGateway.py --published` checks joint historical reads of `dev` and `out` at one receiving store. Removing a dependency, swapping a dispatch binding, failing the combined query, or unlinking one indirect root withholds both paths while preserving both success outcomes.

## Publishing a managed evaluator’s selection before the journal seals
%%%
tag := "managed-publication-checks"
%%%

`managed-iets-evaluator` (`NativeWorkerGateway.py --managed-published`) interrupts the gateway three times (before worker launch, after worker success with lost reply, after publication commit before status query). Each replacement recovers the exact citation, grant, retained path, and closure before seal, hiding only the path after destination root removal.

# Running a local scheduled jobset
%%%
tag := "local-scheduled-checks"
%%%

`local-scheduled-hydra` verifies mismatched planner port refusal, paused-HiGHS timeout deferral, live dispatch before seal, reference-planner switch after kill, route checks (`/machines`), and proposal/grant visibility (`/status?history=1`).

## Restart before evaluator dispatch
%%%
tag := "alpine-scheduled-replay"
%%%

Fresh UID 2142 accounts on Alpine 3.22.2 userspace, a booted Alpine kernel guest, and an untrusted NixOS guest ran the scheduled greeting, preserving the accepted Iets binding across restart and executing `nix-eval-jobs` on a fresh trigger with matching derivation/output paths.

# Placing evaluations and builds independently
%%%
tag := "named-competition-check"
%%%

`NamedQueueCompetition.py` submits four triggers per provider across two evaluator journals and two one-slot workers, verifying inline placement, replay preservation, grant-to-journal matching, and disappearance of worker attribution (not evaluator path) when one worker stops.
