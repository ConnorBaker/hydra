import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal


#doc (Manual) "Local checks with injected dependencies" =>
%%%
tag := "local-injected-checks"
%%%

Fixtures vary injected dependencies to isolate {ref "check-registry-fork"}[registry histories] and {ref "check-notification-inbox"}[notification inboxes] from persistence and transport. `DurableEvaluator.lean` and the {bpref "single-job-controller"}[one-shot controller] verify early dispatch before seal, late-failure preservation, and exact key recovery without producer restart.

# Replay a missing answer against competing registry histories
%%%
tag := "check-registry-fork"
%%%

`RealizationHandoff.lean`, `RealizationRegistryRecovery.lean`, and `ReportMaterialization.lean` run identical histories against SQLite, PostgreSQL, and the Lean oracle: lost reply recovery, idempotent replay, contradiction rejection across page boundaries, interrupted mid-page checkpointing, and `UInt64` exhaustion. `RegistryFork.lean` confirms `Inventory.confirm` detects both rollback and divergent histories even with equal high-water marks.

# Recover evidence and publication across processes

Cross-process SQLite/PostgreSQL fixtures test lost completion replies, concurrent slot contention, retained publication recovery, cold loopback HTTP reads after root unlink, and 18 generated route-authority histories of 20 commands each ({bpref "sqlite-promotion-route-refinement"}[SQLite] and {bpref "postgres-route-provider-refinement"}[PostgreSQL]). `postgres-external-route-gateway` and `postgres-external-evidenced-worker-gateway` lose the route primary before and after publication, verifying replay cutoffs and fencing.

## Retain a published output after gateway replacement
%%%
tag := "retained-publication-check"
%%%

`nix build -L --no-link .#checks.x86_64-linux.lean-laws.tests.retained-publication` runs `NativeWorkerGateway.py --published`. It kills the gateway after SQLite records worker success, confirms the replacement shows the retained path before evaluator seal, deletes source outputs, tests root unlink, and verifies swapped references/receipts withhold the path without corrupting historical success.

# Reconcile a missed notification
%%%
tag := "check-notification-inbox"
%%%

`NotificationInbox.lean` verifies {bpref "notification-inventory-reconciliation"}[inventory reconciliation] with omitted, stale, or reordered hints across lost delivery and acknowledgement replies, keeping inbox admission distinct from downstream subscriber effects.

## Compare durable notification stores
%%%
tag := "check-notification-providers"
%%%

`NotificationProviders.lean` and `BuildNotificationJournals.lean` test all four SQLite/PostgreSQL sender/inbox pairings across immediate PostgreSQL restart, paused workers, conflicting competing writers, and redirected endpoints, verifying exact replay and refusal of altered identities.

## Change only the build notification inbox
%%%
tag := "check-paired-build-notifications"
%%%

`PairedBuildNotifications.py` compares two ordinary gateways (SQLite vs. PostgreSQL inbox) across two revisions with blocked inbox writes and interrupted sender acknowledgements, verifying identical selected outputs and exactly-once admissions/receipts per occurrence.

## Replace the notification and completion writers
%%%
tag := "check-notification-handoff"
%%%

`nix build -L --no-link .#checks.x86_64-linux.notification-handoff` runs three pairings (SQLite/SQLite, SQLite/PostgreSQL, PostgreSQL/PostgreSQL), migrating files or promoting standbys after flushed WAL replay, recovering pending receipts before fresh triggers, and verifying unacknowledged inbox rows remain separate from consumer effects.

# Verify inputs and portable imports

* `nix-cited-publication-bridge` & `nix-exact-publication-selection` fixtures reject corrupted dependency bytes and missing origin witnesses while completing realization from a healthy replica.
* `nixos-tests/lean-denotation.lean` verifies open-producer report exposure and SQLite seal recovery after dropped commit receipt.
* `PortableImports.lean` and `EvaluatorProfileConfig.lean` exclude Linux metering/managed-Nix and concrete producer/staging modules from portable import closures.
