import VersoBlueprint
import VersoManual

open Verso.Genre Manual
open Informal

set_option verso.blueprint.project "HydraDocs"
set_option verso.blueprint.autoDeps.expandUntagged false
set_option verso.blueprint.externalCode.strictResolve true

#doc (Manual) "Running a headless admission queue" =>
%%%
tag := "headless-admission-deployment"
%%%

If CI evaluates your flake, choose who owns the build. The Lean scheduler CLI has no general submission command.

Try the fixed greeting as a regular user on a trusted `x86_64-linux` or `aarch64-linux` host. The worker builds *without sandboxing* in a private Nix store. Run from the checkout root with flakes and IPv4 loopback available. Use a writable temporary directory that allows execution and has no `#` or `^` in its path.

```
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-headless-example
```

In `examples/headless/`, the driver evaluates the derivation with Nix and `Register.lean` enrolls it. A separate planner, authority and worker communicate over loopback gRPC. The example trusts the foreground build to finish all charged work before returning. The driver verifies the output and checks that retrying the same request leaves the slot free. On normal exit it removes the store and SQLite files.

A worker on another host also needs access to the inputs and a way to deliver the output. Hydra does not serve the {ref "external-realization-ingress"}[proposed gRPC submission interface].

For an existing queue, go to {ref "reconciliation-deployment"}[reconciliation settings], {ref "named-queue-deployment"}[scheduled jobsets], {ref "scheduler-reports-deployment"}[planning and admission reports] or {ref "named-build-output"}[output delivery].

* *Keep your farm.* The {ref "nix-grpc-store-deployment"}[nix-grpc-store client] submits supported builds for scheduling independently of Hydra’s queue.
* *Request placement advice.* Send work, alternatives, capacity and current load to the {ref "lean-grpc-endpoints"}[`Plan` RPC]. Reserve capacity and dispatch work separately.
* *Run one output.* See `nix run .#hydra-run -- --help`. Give `hydra-run schedule` trusted Iets reports, source attribution and a selection. Pipe its JSON reply to `hydra-run agent NIX NIX-STORE STORE STORE-DIR` with the derivation available there. Require `work.realization.status` equal to `realized`. An unmatched selection can return null work with exit status zero.
* *Queue a realization.* A trusted Lean producer opens the {bpref "sql-realization-registry"}[registry] with `SQLiteRealizationRegistration.openRegistration` and calls `ensure` with a unique intent, placement descriptors and demands. Reuse the exact intent on retry. See `lean-tests/LaunchScope.lean`. Provision inputs and {ref "named-authority-deployment"}[direct workers]. Run `reconcile` and `execute-realizations` separately.
* *Trigger a configured jobset.* Restrict direct access to the {ref "local-scheduled-comparison"}[scheduled example]’s loopback gateway to authorized callers. HTTP 202 acknowledges registration. Reuse the token and body only for retries. Check the outcome separately.

```
curl -i --json '{"force":false,"triggerId":"ci-42"}' http://127.0.0.1:8091/api/v1/jobsets/compare/iets/trigger
```

The experimental Rust `hydra-ad-hoc` socket requires an initialized coordinator, queue runner and builder. Socket users have trusted upstream daemon access. For a derivation already in the coordinator’s store, run

```
nix-store --store unix:///run/hydra-ad-hoc/socket --realise "$drv"
```

# Configuring reconciliation
%%%
tag := "reconciliation-deployment"
%%%

Run `nix run .#hydra-scheduler -- reconcile ./queue.json` for one {bpref "durable-queue-admission"}[durable admission scope]. Add `--once` for a single reconciliation. Nix supplies SQLite.

For a continuous reconciler on a local filesystem with bounded metadata reads, set `"wakeOnRegistrationChange": true` in `queue.json` to let a change in the registration file’s modification time {bpref "registration-wake-bound"}[skip one wait]. The default is off. Single passes and equal registration and ledger path strings disable the check. The reconciler can miss or combine changes and never skips two consecutive waits in one run. Keep the regular polling interval and the separate worker loops.

```
{
  "registrations": "/var/lib/hydra-scheduler/registrations.sqlite",
  "ledger": "/var/lib/hydra-scheduler/ledger.sqlite",
  "pool": "evaluation-and-realization",
  "slots": 2,
  "evaluationScopes": ["ci"],
  "forecast": "/var/lib/hydra-scheduler/forecast.json"
}
```

The example sets a {ref "prepared-forecast-deployment"}[forecast file]. Omit `forecast` to use hard limits alone. For a separate planner or bounded RPC windows, see {ref "remote-placement-deployment"}[remote placement].

## Register work and withdraw offers

The existing trigger and realization registration APIs supply the queue entries. Explicit run bindings and realization evidence carry a `placements` array. The scheduled gateway instead records either a single `evaluationPlacement` or an ordered `evaluationPlacements` array. The reader expands the registration using the invocation allocated by the registry. Each row carries `id`, `worker`, decimal string `operation` and `claimant`, and the worker's exact string `descriptor`. SQLite allocates evaluation invocations in its positive signed range. Open the realization registry using `DurableQueue.firstRealization` through `DurableQueue.lastRealization` so its allocations occupy the upper half of the unsigned range. For unit-slot dispatch, workers use the same logical grant ledger and interpret the retained descriptors. Enrollment expresses compatible work for that scope. Changing live eligibility or revoking an earlier placement requires a separate authority.

Set `"withdrawals": []` to enable or resume {bpref "retiring-live-admission"}[retirement-aware admission]. To authorize withdrawing an exact prepared first grant, supply a record such as `{"request":"17","generation":"0","operation":"41","claimant":"21","descriptor":"original"}` in this array. Use canonical decimal strings for the four identities and the original dispatch descriptor verbatim. The scheduler reads this trusted policy at startup. Deploy the same policy to the active schedulers for the ledger and keep the field present on every subsequent start. An empty array adds no withdrawals and preserves existing fences.

Omitting a scope can defer work until it becomes visible again. Permanent withdrawal requires an explicit record and a confirmed fence from the ledger. An exact policy record also vetoes a matching fresh offer before preparation. The fence preserves an original grant that already won, and running work follows its existing dispatch and settlement.

## Choose slots or named capacity

For named capacity, replace `slots` with a `resourceLimits` array such as `[{"name":"shared-io","maximum":2}]`. Each registered placement supplies an explicit `demand` array such as `[{"name":"shared-io","units":1}]` alongside its work descriptor. An omitted configured dimension has zero charge. Open a separate ledger for this mode and leave `withdrawals` absent.

The scheduled web evaluator requires at least one positive demand. The named queue can also admit a realization with an empty vector or all units set to zero. Such a grant can remain held while consuming zero configured units. To limit every concurrent build, assign a positive demand on the limiting resource to every eligible realization placement.

## Bound scans and preserve the registration history

Set `registrationPageSize` to a value from 1 to 256 for {bpref "bounded-registration-pages"}[bounded SQLite enrollment reads] with either local or remote placement. Each sweep visits one configured evaluation scope or the realization registry, using the turn and per-source keyset positions stored in the ledger. A round fixes each source's last key with an indexed lookup. Later appends wait for the next round, so they cannot keep an older deferred row from getting another turn while successful scans keep advancing. Wire limits can shorten the considered prefix without dropping its unsent tail.

Keep the same set of evaluation scopes and the same ledger across restarts. This controls how many registration rows the queue materializes for fresh work. Row byte sizes and recovery of the existing pending proposal journal have separate costs. Omitting the setting keeps the full mixed-registration observation. This scan guarantee assumes append-only enrollment and the same round protocol at every writer. A grant still requires eligibility, capacity and progress at the authority.

Keep one protected writable registration history for the ledger. On first use the scheduler records the registration database's two retained role identities in the ledger. Relocate the original history with its identities intact. Provision a new ledger for an independent history, and explicitly migrate any existing ledger whose requests or preparations predate the binding.

# Scheduling a browser trigger
%%%
tag := "named-queue-deployment"
%%%

Use a fresh SQLite registry for `remote.registry` and a separate SQLite ledger. The gateway and scheduler share both files. The realization worker can open the ledger locally or reach a {ref "named-authority-deployment"}[remote authority] for direct execution. The evaluator can run on another host with its own durable journal. Protect these histories and preserve them together across restarts. Drain prior untracked holds and fence their launchers before adopting an existing pool.

The scheduled `hydra-web-gateway` process needs SQLite access. It opens no local evaluation or realization runtime. Omit `tools` when each Iets route supplies `iets`, the absolute executable path on the producer host. Otherwise the route uses `tools.iets` or `HYDRA_WEB_IETS`. A profile with `nixEvalJobs` binds that executable instead. The bundled web launcher still supplies local tool defaults for direct execution.

Map the `example/main` jobset to evaluator profile `main` at ordinary evaluator authority `east`. For a protected journal, replace `east` in the gateway, scheduler route and selection rule with the provisioned identity and set `enablePrelaunch` on the scheduler route. The placement's `worker` is a planner label. Add this entry under `remote`. Omit `shards`, `evaluationAdmission`, `reservations`, `realizationWorker` and `publication` there, and omit top-level `workers` and `realizationPlanner`. The gateway registers triggers and displays evaluator progress, launch claims and decisions. A claim means execution may have started.

After success the {bpref "scheduled-report-path"}[scheduled observation] includes `reportedPath` only when exactly one entry matches the selected output name and supplies an absolute path. This is the evaluator's report. By default the gateway leaves `outputPath` and `publication` empty. For a floating output the page shows the derivation, even if a worker has since resolved and retained the result.

```
"namedQueue": {
  "ledger": "/var/lib/hydra-scheduler/ledger.sqlite",
  "pool": "ci",
  "resourceLimits": [{"name":"jobs","maximum":2}],
  "evaluationPlacement": {"worker":"east","operation":"17","claimant":"7",
                          "demand":[{"name":"jobs","units":1}]}
}
```

## Match the queue to the gateway

In a new `queue.json`, set `registrations` to the gateway's absolute registry path and copy `ledger`, `pool` and `resourceLimits` from `namedQueue`. Add the fields below. Each web scope is the compact JSON pair of project and jobset encoded as a string. For each authority and profile, match the complete set of retained jobset selections. Give each placement within a rule a distinct ID and operation. These examples assume the evaluator and worker see the same daemon store. Otherwise provision the worker's access to the evaluator's derivation closure and set the actual origin and target selectors.

```
"evaluationScopes": ["[\"example\",\"main\"]"],
"evaluators": [{"authority":"east","claimant":"7","host":"127.0.0.1","port":50060}],
"materialization": {
  "reportPage": 32,
  "selections": [{
    "authority":"east","profile":"main","name":["ci","job"],"output":"out",
    "originStore":"daemon","storeDir":"/nix/store","placements":[{
      "id":"local","worker":"builder","operation":"42","claimant":"19",
      "profile":"build","targetStore":"daemon","demand":[{"name":"jobs","units":1}]
    }]
  }]
},
"realizationWorkers": [{"claimant":"19","host":"127.0.0.1","port":50070}]
```

## Check worker eligibility before granting
%%%
tag := "queue-eligibility-deployment"
%%%

To withhold incompatible realization offers before placement, add `realizationEligibility` to a named queue's configuration. Include one entry per `realizationWorkers` route and match its claimant, host and port. Use distinct endpoints. Copy the profile key, origin and target store selectors, logical store directory and supported systems from the worker's launch scope. For example, a queue with one worker can use

```
"realizationEligibility": {
  "nix": "/run/current-system/sw/bin/nix",
  "nixStore": "/run/current-system/sw/bin/nix-store",
  "workers": [{
    "claimant": "19", "host": "127.0.0.1", "port": 50070,
    "launchScopes": [{
      "key": "build", "originStore": "daemon", "targetStore": "daemon",
      "storeDir": "/nix/store", "systems": ["x86_64-linux"],
      "metadataStore": "daemon"
    }]
  }]
}
```

Supply absolute tool paths on the scheduler host. Each `metadataStore` must provide a trusted view of the selected derivation through `nix derivation show`. Omitting it or setting it to null uses the scope's origin selector from the scheduler host. Identical selectors such as `local` on two hosts can name different stores. If the scheduler cannot see a worker's private origin, point it at a replica with the same derivation. This check never stages inputs.

Each {bpref "batch-derivation-reads"}[offer batch] can reuse parsed derivation documents. Keep the trusted source and its physical store binding stable for the whole batch. The scheduler retains up to 256 documents totaling at most 8 MiB of original UTF-8 JSON. Larger documents still undergo validation. These limits govern reuse. Bound response size and latency separately.

The {bpref "bounded-registration-pages"}[registration page size] `registrationPageSize` limits new rows per scan. Budget separately for all alternatives and replay. Eligibility checks precede the planner’s capacity decision and the `workerLocality` deadline. Even with a small `workerLocality.maxOffers`, a stalled metadata provider can delay unrelated requests on the same loop.

Enable the policy on every issuer before relying on it. Older binaries can ignore the setting. A failed query or an unsupported system withholds the affected offer. The {bpref "named-realization-eligibility"}[system check] does not replace the worker's own preparation or identify an interchangeable worker after a grant.

## Show the winning worker’s output

To see the {bpref "scheduled-worker-result"}[worker's result] for a successful build, optionally copy the `realizationWorkers` array into the gateway's `remote.namedQueue` under the name `resultWorkers`. Add this field alongside the evaluator placement or roster.

```
"resultWorkers": [{"claimant":"19","host":"127.0.0.1","port":50070,"timeoutMs":500}]
```

Configure one trusted endpoint per claimant you want to observe. Preserve the ledger, worker scope and routing to the same protected worker. For each jobset detail request, optional worker calls share one second across all selections. A route's `timeoutMs` can shorten its call. This budget excludes any guarantee on database or page latency.

The gateway asks the winning worker for the exact assignment. A matching result supplies `outputPath` even if evaluation left the path unknown. The page labels it as a worker observation. The path belongs to that worker's target store. A cached success can outlive the stored bytes. A timeout, inaccessible worker or restart that loses the binding can leave only the original report and successful status. Neither observation establishes live availability or publication.

## Initialize the ledger and run the scheduler loops
%%%
tag := "queue-loops-deployment"
%%%

Initialize the ledger with `nix run .#hydra-scheduler -- reconcile ./queue.json --once`. For a worker with local ledger access set `ledger.backend` to `named-sqlite`, `ledger.database` to the ledger path, `ledger.claimant` to `"19"` and `ledger.durableLaunches` to `true`. Copy the queue's pool and limits into `ledger` and omit `slots`. Configure a `launchScopes` entry with key `build`, both store selectors, the matching store directory and the supported systems. Keep the selected profile, store bindings, charges, routes and claimants available for outstanding grants.

To use `managedNix` and `launchScopes[].derivationCache` in this example, change the selection's `originStore`, the placement's `targetStore` and both worker scope selectors to `local`. The worker configuration selects the cache URL. The {ref "producer-cache-deployment"}[managed evaluator publisher] can populate the corresponding directory on the evaluator host. A cache miss neither releases the charged realization grant nor consumes launch permission. After publication, retry `execute-realizations` for the same grant. Allow for Nix's negative cache lifetime. An interrupted transfer may leave partial inputs, so the worker repeats verification on retry.

For {ref "local-hydra-deployment"}[supervised scheduling], the launcher runs the three commands below. For separate supervision, start the web, evaluator and realization worker apps as above and run these commands independently. For short-lived processes, append `--once` to each command and repeat all three. One pass can end before a newly registered request receives a grant.

```
nix run .#hydra-scheduler -- reconcile ./queue.json
nix run .#hydra-scheduler -- execute-evaluations ./queue.json
nix run .#hydra-scheduler -- execute-realizations ./queue.json
```

The {bpref "headless-named-evaluation-consumer"}[evaluation consumer] advances held attempts and independently reads one report page per visited grant, even after capacity release. It registers each selected positive before checkpointing the page. The ledger fixes the selection rules at first use. Before switching providers, plan for both profiles in the initial rules and provision the corresponding evaluator routes. Retain the journals through consumption. `materialization.reportPage` accepts 1 through 256. The two execution commands accept `evaluationBatch` and `realizationBatch` respectively, each 1 through 32 with default 8. Both route types accept `timeoutMs`.

## Release capacity after execution
%%%
tag := "queue-settlement-deployment"
%%%

Here evaluation and realization each charge one of two units. With a maximum of one, realization waits for evaluator settlement even after registration. A terminal status alone can leave capacity charged.

For direct execution, set `trustDirectSuccess` on an evaluator route or in the realization worker's `ledger` only when a successful return covers all work charged to that occurrence, including descendants and delegated builds. Both switches default to false. With the default settings, even successful direct runs can exhaust this pool. Losing contact after a direct launch claim can leave the charge in place without permission to relaunch. Managed execution requires its own whole-attempt evidence. Omit direct trust with `managedNix` and follow its prepared local store requirements.

By default a managed worker can release capacity after a verified failed command while the request stays pending. Set `ledger.terminalJoinedFailure` to `true` only on a status-only `named-sqlite` worker with `managedNix`, durable launches and the assigned claimant. All workers sharing the protected execution boundary must agree on this policy. The recovery sweep can then mark that claimant's current assignment failed when the retained record confirms that the exact command finished with a nonzero exit code, including infrastructure failures. A timeout, missing reply or evidence of quiescence alone cannot justify failure. An uncertain decision keeps the charge for reconciliation. The RPC timeout sets no deadline for recovery.

## Offering a choice of evaluator journals
%%%
tag := "evaluation-alternatives"
%%%

For each trigger the jobset still chooses one provider. To let the scheduler choose *where* it runs, replace `remote.namedQueue.evaluationPlacement` with a nonempty `evaluationPlacements` array. Each entry adds an `authority` to the single placement fields. Supply a distinct {ref "journal-provisioning"}[provisioned journal identity], worker label and grant operation per entry. Give each a positive demand that fits the pool. Separate resource names and limits let the planner choose another journal when the preferred one is full.

List each endpoint once across `remote.evaluator` and `remote.retainedEvaluators`. Match its authority, host, port and placement claimant in the queue's `evaluators` and set `enablePrelaunch` to `true`. Every offered evaluator must serve the same profile with the same executable, arguments and source binding. Keep inputs stable and available on all of them. Configure the two providers as separate jobset profiles if you want to compare them. The alternatives do not split evaluation into shards or switch providers after registration.

Before the first report sweep, configure `materialization.selections` for every eligible authority and profile. The ledger pins the rules, so adding a journal to an active roster cannot by itself extend that policy. To offer a separate choice of builder, list compatible `placements` in each rule and route their claimants in `realizationWorkers`. All workers must use the same protected ledger, directly or through a {ref "named-authority-deployment"}[claimant's authority]. The {ref "named-competition-check"}[placement check] exercises both choices.

Registration preserves the ordered roster, profile, operation token and selections. The page stays pending until the gateway observes an {bpref "scheduled-evaluator-selection"}[original grant]. That grant selects the {bpref "scheduled-journal-route"}[journal to read], including after release. Keep the original routes, profiles and histories available for outstanding work and replay. Changing preferences cannot move an accepted run to a different journal.

# Scheduler reports
%%%
tag := "scheduler-reports-deployment"
%%%

Set `reportAuthority` to a nonempty label for the logical grant authority to stream {bpref "scheduler-admission-reporting"}[placement and admission events]. This mode replaces the compact grant lines on stdout with versioned JSON Lines. Diagnostics remain on stderr. Keep the authority label stable across schedulers sharing the ledger. Join events by `authority`, `pool`, `request`, `generation`, and `operation`. Each scheduler process also labels its session, sweeps, and planning batches within a sweep. Events omit the raw worker descriptors, claimant identities, and error messages.

A version 1 `planning` event can include the {bpref "phase-advice-effect"}[comparison result] in `phaseAdvice`. Look for `status` equal to `proposed` and a nonempty `selections` array. The field is absent for an empty selection, failed planning or failed binding, and when no comparison is configured. The command accepts a `forecast` file, a `recordingForecast` manifest, {bpref "queue-locality-forecast"}[transfer estimates] in `localityForecast` or {ref "worker-locality-deployment"}[live observations] with `workerLocality`. Callers of the Lean library can instead supply a {bpref "scoped-load-observation"}[live comparison] to the queue. Choose at most one comparison input. Each sets local `mode` to `forecastConfigured`. With no comparison, local planning reports `inline`. The `remote` mode covers external planning with or without a comparison.

* `unavailable` covers a missing input or second plan, incomplete estimates, timeouts and rejected transport replies. A proposed move can also give this result despite complete readings if the sum of the offer scores fails to decrease or `perStore` finds a tie or increase.
* `declined` means a second plan failed validation or restoration, for example by changing the order of work.
* `preserved` means the accepted comparison restored the same placement after removing forecast charges.
* `changed` means the accepted comparison changed at least one placement. A different alternative on the same machine counts. Neither `changed` nor `forecastConfigured` identifies the accounting mode or proves a group call occurred. A move between singletons can pass without one.

The field describes the batch. The event's `elapsedMs` covers planning, any comparison and local validation. The reported selections carry the final proposed placements and original hard charges. Check separate `admission` events for actual grants. A change alone cannot establish that the forecast caused it or that execution became faster.

# Recover an evaluation attempt
%%%
tag := "queue-recovery-deployment"
%%%

First identify the current grant and the journal that owns its attempt. For an unused attempt, check whether a late start can still win. For an interrupted producer, preserve the predecessor’s evidence when authorizing a replacement.

## Sealing an unused evaluator attempt

Use {ref "journal-provisioning"}[a protected evaluator route] and a headless named queue whose designated controllers can supersede an evaluation grant. A scheduled browser run can use the protected route for its original grant. The gateway follows that grant and its citations. It does not support installing a successor for the browser run.

Give one allocator exclusive control of the journal's attempt namespace. Assign a distinct attempt to every grant, including grants under other keys and future replacements. Distinct authority names must identify disjoint journals. All controllers must share one protected ledger with immutable grant receipts and strictly increasing assignments. Preserve the original profile, executable, operation token, journal binding, terminal outcome and receipt provenance through recovery. Fence former writers before replacing either authority.

Run `nix run .#hydra-scheduler -- execute-evaluations ./queue.json` continuously or repeat it with `--once`. The {bpref "prelaunch-dispatch"}[consumer] checks the exact original grant and route. When the attempt is absent or carries the reserved cancellation marker, the ledger checks together that the old assignment remains held and a different operation won a later assignment for the same request and generation. The consumer rejects a winner sharing the old journal attempt.

The worker races a delayed Start by binding and sealing the unused attempt atomically. After a lost reply, retry against the same journal. The consumer requires a created or replayed {bpref "prelaunch-receipt"}[receipt]. It rereads the matching zero-report terminal without a producer join and verifies that the ledger rejects the old assignment as stale before releasing its charge.

An ordinary begin can win even if its producer never launches. A preparation failure can leave the same terminal marker without a winning receipt. Such a hold can remain charged indefinitely. A running producer still needs independent evidence that all its work has stopped.

## Replacing an interrupted headless evaluation

Use the {bpref "evaluation-replacement-command"}[replacement command] when the original grant is still current and charged, its attributed journal is open, and an operator has authorized another producer. An open journal does not prove that the first producer stopped. If both attempts could run, the deployment must tolerate their overlap. Assign positive demand to every resource whose use must be bounded and keep enough capacity for both full demands.

Use the same initialized named queue configuration as `execute-evaluations`, including the absolute `registrations` path linked to this ledger and the {ref "journal-provisioning"}[protected route]. The command refuses a registry pinned to a browser queue or an enrollment containing `evaluationPlacement`, `evaluationPlacements` or `selections`. Omitting the report sweep from the configuration does not remove these restrictions.

Save the following fields together in `replacement.json` before submitting the request.

* Copy `request`, `generation`, `operation`, `claimant`, `expected`, `descriptor` and `assignment` from the exact old grant. Use JSON integers for the identities and `null` for an absent expected assignment. For example, a route configured with `"claimant":"17"` supplies `"claimant":17` in this request. Keep the complete descriptor string, including its outer resource binding.
* Choose a higher unused `nextAttempt` in the same invocation and a fresh grant operation `nextOperation`. Supply both as JSON integers. Allocate a new `nextToken` as an array of 32 byte values. Coordinate these identities across every writer.

```
nix run .#hydra-scheduler -- replace-evaluation ./queue.json ./replacement.json
nix run .#hydra-scheduler -- execute-evaluations ./queue.json --once
```

The first command separately observes the open predecessor and the unused successor. The ledger compares the pending assignment and reserves the new charge. The claimant, authority, profile binding and demand stay fixed. The command prints the successor assignment. After a lost reply, retry the unchanged request to recover that receipt. It may already be historical. The second command advances a bounded page of held grants. Repeat the sweep to drive Start and settlement.

The old reports and hold survive replacement. The automatic report sweep follows first grants only. It does not register builds from successor reports. Use a separate reader for the new attempt. Browser runs cannot use this command to change their producer.

# Proposed ad hoc build RPCs

Hydra does not serve these methods. The schema in `examples/headless/proposal/build_ingress.proto` illustrates a gRPC adapter for the {ref "external-realization-ingress"}[proposed submission interface] with two unary calls. The service would need to enforce message size limits and check that the manifest digest is exactly 32 bytes. See `submit.json` and `observed.json` in the same directory for a submission and a later observation.

* `BuildIngress.Submit` would take a scoped caller token and an immutable build specification. After commitment an exact retry would return the same registration receipt and key. Reusing the token for a different destination would conflict. Registration alone grants no capacity.
* `BuildIngress.Observe` would take that token and an optional expected key, so CI could recover after a lost reply. It would report assignment, decision and charge separately. Even after build success a destination check could confirm a missing output. If the check cannot run, availability remains unknown.

Both calls would require an authorized caller and the same protected registration history. An RPC timeout would establish neither refusal nor absence.

Compare requests by their validated fields, including the presence of optional values. Protobuf encodings of the same request can differ. In this example, `rejected` means the call failed before binding, `exhausted` records a definitive allocation failure for a bound request and `pending` means registration remains unconfirmed. Read failures cannot establish absence. A charge observation covers only the assignment it identifies. Observations can come from different reads.

For example, CI could publish the derivation and its inputs to a configured source, then submit a request for `dev` with a logical cache destination. The service would resolve the allowed worker profiles. The reconciler would ask the planner for a placement and reserve capacity. A worker would obtain launch permission and run Nix. A publisher would then verify delivery independently. Only the references and observations need to cross the submission interface.
