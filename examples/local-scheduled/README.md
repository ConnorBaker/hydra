# Schedule a greeting with HiGHS

Run the [greeting](../local/jobs.nix) through a separate Iets evaluator,
realization worker and HiGHS planner. The scheduler has one evaluation
slot and one build slot. For just the site and gateway, use the
[direct example](../local/README.md).

Use a trusted Linux checkout with flakes and access to a trusted Nix
daemon. Only trusted clients should have access to the loopback ports.
This example trusts successful returns from Iets and the synchronous Nix
built-in to cover all work. Avoid configurations where delegated work
can outlive either call.

## Start the services

From the checkout root, run the following as a regular user. Leave the
terminal open. The log collects scheduler observations on stdout.

```sh
umask 077
mkdir -p .lake/tmp _out
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra -- ./examples/local-scheduled/deployment.json >> _out/local-scheduled.log
```

The [supervisor](deployment.json) starts HiGHS on port 50113, the
[evaluator](evaluator.json) on 50111 and the [worker](worker.json) on 50112.
Once these services pass gRPC health checks, it starts the site on
3011 and the [gateway](gateway.json) on 8111. Three [scheduler
processes](queue.json) reconcile the queue and dispatch evaluations
and builds.

1. Open [local/hello](http://127.0.0.1:3011/jobset/local/hello) and
   select **Evaluate jobset**. Refresh until the run and build succeed.
2. On **Builds**, select **out** for `greeting`. Look for `claimant 19`
   and **Recorded realization path**. Read `greeting.txt` there to check
   for `Hello from Hydra!`. Nix can reuse an output, so **Build steps**
   can be empty.
3. Open **Status** → **Run history**. Under **Scheduling**, expand
   **Claimant 7** for evaluation (operation `17`) or **Claimant 19**
   for realization (operation `29`) to see the winning assignment.
   The example enables `remote.readGrants` in [gateway.json](gateway.json).
   It defaults to `false`. A reservation can remain **held** after
   completion. A **released** grant no longer reserves units. Neither
   state tells you whether the worker is running.
4. On **Machine status**, check the evaluator
   route and look for `19` under **Scheduler worker routes**.

The example enables `readProposals` in [deployment.json](deployment.json).
This option defaults to `false` and requires the bundled named scheduler
and `remote.readGrants`. In **Run history**, expand **Position** under
**Scheduling** when a grant matches the last recorded nonempty proposal
batch. Compare positions only within the same batch and view. Filtering
can change the numbers. These positions describe proposal order.
They do not predict which job starts next. Restarting the launcher
clears the proposal display while preserving the original grants.

[deployment.json](deployment.json) enables `readSchedulerRoster`.
The launcher takes worker routes from [queue.json](queue.json) at
startup. A listed route can be offline. This option defaults to `false`
and works independently of the capacity display.

The example also sets `remote.namedQueue.readRouteChecks` in
[gateway.json](gateway.json) and `enableRouteCheck` in
[worker.json](worker.json). Both default to `false`. Each operations
read asks the worker to check its ledger identity, reservation scope and
claimant. **Answered** confirms a reply during this read. A timeout, a
mismatch or a disabled worker check can produce **Unconfirmed**.
**Skipped** means the gateway exhausted its check budget. The check
neither starts work nor measures host load.

## Inspect the slots

Open **Machine status** or **Queue Runner Status** and find **Shared
queue capacity**. This example sets `remote.namedQueue.readCapacity`
to `true` in [gateway.json](gateway.json). It defaults to `false`.

Each page samples the entire pool separately. **Charged** can include
completed work awaiting release. **Free** counts uncharged units. A free
slot cannot guarantee a worker is available. A missing reading leaves
the charge unknown.

In a second terminal at the checkout root, use `jq` to inspect
planning events.

```sh
jq -Rc '
fromjson? | objects
| select(.version == 1 and .authority == "local-scheduled"
         and .pool == "local-scheduled" and .event == "planning")
| {session,sweep,batch,mode,readyRequests,status,elapsedMs,selections,
   resources:[.resources[] | {name,capacity:.limit,charged:.held,
                              free:((.limit|tonumber)-(.held|tonumber))}]}
' _out/local-scheduled.log
```

The file accumulates sessions across restarts. Each row describes
one planning batch. Look for `producer` for evaluation and `native` for
realization. Each request has one configured placement.

For `eval` and `build`, `free` subtracts charged
units from the one-slot limit before admission for that batch.
A selection can fail admission. A short hold can fall between
observations. `elapsedMs` measures planning and validation. Use separate
tools for CPU and memory usage.

## Stop and restart

Let work settle before pressing Ctrl+C. Failure or interruption can leave
a slot charged. Keep the registry, evaluator journal and ledger together
in `_out/local-scheduled`. Evaluation uses `--impure`. Keep inputs, profiles
and tools unchanged while work is active or recovering.

Repeat the start command to restart. Refresh while the gateway checks
retained evaluator reports. Reopen the earlier build. The gateway can
show the original claimant, path and steps without a live worker reply.
Check the file separately to see whether it still exists.

This example enables two independent options. Both default to `false`.

* In [worker.json](worker.json), `retainObservations` asks the worker to
  save results in the shared ledger. `recordActivities` enables step capture.
* In [gateway.json](gateway.json), `remote.namedQueue.readRetainedObservations`
  allows historical results for claimants in `resultWorkers`.
  `readActivities` allows step display.

To return to live probes only, turn off the gateway option. To stop new
writes as well, turn off the worker option. Restart after editing.
Neither option deletes existing records.

Recording can fail. A retained result can lack a trace or have an empty
one. With history reads enabled, only a successful lookup with no record
permits a live probe. If the mandatory reads succeed but the observation
table is missing, locked against reads or invalid, the build can still
show its status and **Evaluator-reported path** without worker details.
