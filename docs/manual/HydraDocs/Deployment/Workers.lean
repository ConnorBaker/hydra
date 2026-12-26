import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Realization workers and outputs" =>
%%%
tag := "realization-worker-deployment"
%%%

Direct gateways use configured {ref "worker-stores-deployment"}[Nix stores]; {ref "named-queue-deployment"}[named queues] share a ledger or use a {ref "named-authority-deployment"}[remote authority]; protected outputs require a managed worker with {ref "named-retention-deployment"}[retention].

# Worker store endpoints
%%%
tag := "worker-stores-deployment"
%%%

`hydra`, `hydra-web`, and `hydra-realization-worker` use stock Nix; evaluator and worker control use native Lean gRPC. Direct placement configures `workers` (`name`, store, `systems`, `slots`) and optional `realizationPlanner` (`host`, `port`, `timeoutMs`) pointing at `hydra-scheduler`. `remote` listeners reject `realizationPlanner` (configure it only on `--reconcile`). For `grpc://` stores run `hydra-web-grpc-store` or `hydra-realization-worker-grpc-store`.

## nix-grpc-store
%%%
tag := "nix-grpc-store-deployment"
%%%

The flake provides `nix-with-grpc-store` and `nix-grpc-store-server`. `derivationCache` accepts trusted signed HTTP(S) read URLs (e.g. niks3); `jobset-distribution` tests direct `grpc://` store RPCs. Input-addressed builds require static output paths; verify destination artifacts and provenance separately from assignments or cached verdicts.

# Realization worker app

`nix run .#hydra-realization-worker -- ./worker.json` serves native Lean gRPC (default `127.0.0.1:50070`). Upgrade controller and worker together (completion reply field 6 echoes derivation, output name, and path). Configure either fixed `profiles` or dynamic `launchScopes` (with `ledger.durableLaunches = true`).

* *Durable permissions.* Enable `ledger.durableLaunches = true` for replicas or restarts; preserve journal, reservation history, and profiles. Production workers use pooled `libsqlite3` FFI (`HydraSqlSQLiteFfi`).
* *Managed builds.* Initialize once with `--init-managed-nix /var/lib/hydra/executions`, set `managedNix.directory` (and optional `retentionDirectory` for GC handover), keep both selectors `local`, and enable `"ca-derivations"` where floating CA outputs are used.
* *Staging.* Set `launchScopes[].derivationCache` to an HTTP(S) or `file://` URL without queries/fragments; provide a writable temp dir for full closure verification before claiming.
* *Static joint worker.* `--serve-joint CONFIG 127.0.0.1:50080` serves one static named selection per grant against an evidenced SQLite pool.
* *Ledger connection.* SQLite uses `ledger.database`; fixed PostgreSQL uses `ledger.backend = "postgres"`, `ledger.postgres.service`, and `serviceFile`. From startup the worker scans held work in bounded pages, keeping active/uncertain attempts charged until whole-attempt quiescence (`RETIRED`).
* *Gateway routes.* Single-evaluator routes configure `remote.reservations` and `remote.realizationWorker` (fixed `profiles`, or `dynamicScope` + `ledger.evidencedResults` + optional `publication`). Set `movableEndpoint = true` and `previousEndpoint` when migrating SQLite worker addresses.

## Routed PostgreSQL gateway and worker
%%%
tag := "routed-realization-deployment"
%%%

Match `remote.registry.postgresRoute` to `ledger.postgresRoute` using either a shared SQLite `database` or an independent PostgreSQL route authority (`service`, `serviceFile`, `database`, `systemId`, `dataSystemId`). Provision and promote via `hydra-postgres-promote -- provision|promote PLAN_JSON`. Both status-only and evidenced dynamic routes require a fresh routed registry/pool, managed durable launches, and preserved execution boundaries through promotion.

# Running a named worker on another host
%%%
tag := "named-authority-deployment"
%%%

Place one listener per claimant beside the {ref "named-queue-deployment"}[scheduled queue]. Inspect pins with `nix run .#hydra-scheduler -- named-pins ./queue.json`, then run `--serve-named-authority ./authority.json 192.0.2.1:50075` on the ledger host and `hydra-realization-worker ./worker.json 192.0.2.2:50070` on the worker host. `namedAuthority.timeoutMs` defaults to 10000 ms; `trustDirectSuccess` defaults to `false`.

## Publish a headless build from a managed remote worker
%%%
tag := "remote-managed-headless"
%%%

Run `hydra-build-ingress`, enable `managedIngress` and `destination` on the controller's authority config, configure `namedAuthority` + `managedNix` (with `derivationCache` and `retentionDirectory`) on the executor, and after settlement issue/deliver via `--issue-direct` and `--deliver-named` ({ref "named-receipt-deployment"}[receiver] and {ref "named-delivery-deployment"}[delivery]).

# Getting the output of a named build
%%%
tag := "named-build-output"
%%%

Lean jobset pages report outputs without legacy channels or log viewers. Check {bpref "headless-named-realization-consumer"}[named queue results], optional `resultWorkers` `outputPath` observations, `--retain-named` local GC roots, and `--receive-named`/`--deliver-named` destination copies separately; multi-output releases require a {bpref "retained-selection-transfer"}[joint destination observation].

# Retaining a named result locally
%%%
tag := "named-retention-deployment"
%%%

For managed `named-sqlite` success (retired and quiescent), run `--retain-named ./worker.json /var/lib/hydra/retention ./grant.json` (`grant.json` holds `request`, `generation`, `operation`, `assignment`, `history`, `scope`). Retry unchanged after reply loss; once known, pass the reference as the final argument. Preserve registry, indirect root, ledger, and boundary together.

# Receiving a named result at another destination
%%%
tag := "named-receipt-deployment"
%%%

With an authenticated `retained.json` and trusted `worker.reference`, run `--receive-named "$registry" "$cache" retained.json "$workerRef"`. Retry uncertain replies identically. Verify offline with `--observe-received` (current registration and closure) or `--recheck-received` (saved report against worker evidence).

# Delivering one retained output
%%%
tag := "named-delivery-deployment"
%%%

Choose {ref "named-receipt-deployment"}[manual import] or one {bpref "nix-retention-registry"}[worker delivery] order per key before import. Protect worker registry, root, bytes, and cleartext gRPC channels externally.

## Issuing an order for a scheduled job
%%%
tag := "named-order-deployment"
%%%

Run `--issue-named ./worker.json /var/lib/hydra/retention "$d/issue.json" "$d/retained.json" "$d/order.json"` on the original managed `named-sqlite` worker with local access to both queue databases (attempt 0, generation 0, positive first citation). The issuer saves `order.json.issuance` before export; after interruption resume via `--resume-named` without `issue.json` or `retained.json`.

# Controlling local CPU pauses
%%%
tag := "cpu-arbitration-deployment"
%%%

On Linux systemd with cgroup v2, configure the opt-in Tribuchet-derived CPU arbiter over two registered leaf cgroups with an independent watchdog controlling pause/resume. Keep reservations held until whole-attempt quiescence confirms settlement regardless of pauses.
