import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Placement and scheduling inputs" =>
%%%
tag := "placement-inputs-deployment"
%%%

The {ref "reconciliation-deployment"}[queue] plans inline unless `remotePlanner` selects the {ref "remote-placement-deployment"}[reference service], {ref "highs-placement-deployment"}[HiGHS], or a compatible planner.

# External placement and restarts
%%%
tag := "remote-placement-deployment"
%%%

Configure `"remotePlanner": {"host":"127.0.0.1","port":50080,"timeoutMs":10000}` and run `hydra-scheduler 127.0.0.1:50080` (implementing `scheduler.proto`). Defaults: `timeoutMs` 10,000 ms (1–60,000 ms across sweep), `requestBytes`/`replyBytes` 256 KiB (1–4,194,304 bytes), `plannerWindowBytes` min(256 KiB, `requestBytes`). Enable `--upload-bytes` for positional snapshot upload (`Begin`, `Append`, `Finish`, `Read`, `Release`) via `Hydra.Scheduler.Grpc.Upload.planBefore`.

# HiGHS placement service
%%%
tag := "highs-placement-deployment"
%%%

`nix run .#hydra-scheduler-highs -- 127.0.0.1:50080` serves the same protobuf interface via pinned HiGHS (`--time-limit-ms`, default 1,000 ms, 1 thread; `--request-bytes`, `--reply-bytes`). Every proposed plan is re-validated against snapshot offers and hard limits ({bpref "validated-placement-candidates"}[validator]).

# Choosing scheduling inputs
%%%
tag := "placement-evidence-deployment"
%%%

Configure at most one comparison field: `forecast` ({ref "prepared-forecast-deployment"}[prepared grid]), `recordingForecast` ({ref "recording-forecast-deployment"}[recording manifest]), `localityForecast` (supplied estimates), or `workerLocality` ({ref "worker-locality-deployment"}[store probes]). Unusable comparisons preserve the first validated plan.

## Use a prepared forecast file
%%%
tag := "prepared-forecast-deployment"
%%%

Supply `resources` (`name`, `limit`, predicted `held`), `offers` (`request/generation`, `alternative`, `charges`, optional `machine`), `kind` (`realization`|`evaluation`), optional `snapshotId`, and `originMs`/`validUntilMs` (`originMs ≤ before ≤ after < validUntilMs`).

# Align a late recording with a proposed start
%%%
tag := "aligned-recordings-deployment"
%%%

Run `nix run .#hydra-phase-forecast -- aligned.json > aligned-forecast.json` to project recorded `elapsed` profiles (`postSpawn` or `launch` reference + `offsetUsec`) onto a planning grid, retaining only metrics and slots fully covered across every eligible alternative (`null` stays unknown).

# Compare placements with current worker load
%%%
tag := "recording-forecast-deployment"
%%%

Set `recordingForecast` in `queue.json` to a {bpref "queue-recording-forecast"}[queue manifest] adding `domain`, `ledger`, `pool`, `coverage` (`common`|`complete`), and either fixed `grid`+`cutMs` or queue-time `baseline` meter bindings. Collect Linux realization profiles via `hydra-phase-collect [--recording] ./collector.json` with an optional `pin` (`stat`, `invocation`, `launchUsec`, `scope` with `GROUP/@BOOT:DEVICE:INODE`). The {bpref "recording-settled-cpu"}[macOS adapter refinement] is proved in Lean under its stated meter assumptions; native macOS verification remains pending CI hardware.

# Choosing a worker by missing input bytes
%%%
tag := "worker-locality-deployment"
%%%

Configure `"workerLocality":{"maxOffers":8,"timeoutMs":5000,"accounting":"perOffer"|"perStore"}` alongside `realizationEligibility`, matching distinct `footprintScope` pins on each worker. `perOffer` sums missing NAR bytes per job; `perStore` also requires a strict decrease via `ObserveGroup` (2–256 proposals, ≤ 32 KiB canonical request, counting shared paths once per destination store). Budget: 2 seconds / 256 distinct paths / 16 source batches / 1 MiB JSON per worker query.
