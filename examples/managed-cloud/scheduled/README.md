# Schedule one jobset on an installed managed queue

These optional NixOS roles connect the web gateway, a supervised evaluator
reconciler and a managed realization scheduler to existing authorities.
For `demo/scheduled`, choose cyclic discovery from the protected trigger
registry or a list of trigger IDs maintained by the operator.

## Evaluate the roles

From the repository root, with the pinned inputs already present, run

```sh
nix eval --offline --no-update-lock-file --impure --json --expr '
  let hydra = builtins.getFlake ("git+file://" + toString ./.);
  in import ./examples/managed-cloud/scheduled/check.nix { inherit hydra; }'
```

[check.nix](check.nix) evaluates the three modules together and prints the
packaged commands for the gateway, scheduler and discovery timer. Add
`discover = false;` beside `inherit hydra;` to check two explicit timers.
It compares the gateway and evaluator source bindings, changes the
evaluator’s cache route and checks that the gateway stays unchanged.
It rejects malformed targets, missing input metadata, duplicate histories
and empty or repeated trigger IDs. Its addresses and history pins are
illustrative. This checks configuration only. It starts no services and
provides no evidence of cloud deployment, writer fencing or live failover.

Copy the `settings` shape from that check into a local `settings.nix` with
the actual protected identities, routes and source. Set `triggers = null;`
to discover registrations or use a nonempty list such as
`triggers = [ "ci-1" "ci-2" ];`. Keep passwords out of Nix.
For a host configuration with `hydra` bound to this flake, use

```nix
let
  roles = import (hydra.outPath + "/examples/managed-cloud/scheduled/roles.nix") {
    inherit hydra;
    settings = import ./settings.nix;
  };
in {
  imports = [ roles.gateway roles.reconciler roles.scheduler ];
}
```

The roles can also run on separate hosts using the same settings. Keep
the fixed frontend off these ports. The gateway runs `hydra-web` with the
managed gateway on loopback port 8089 and the site on 3000. The shared
[ingress](../ingress.nix) forwards jobset requests on 8080. Restrict
access to authorized clients and protect private RPC routes separately.

## Retain the source independently

Before registration, publish the complete source closure to a signed HTTPS
Nix cache that survives loss of the evaluator. Keep the closure available
for new attempts, including on a replacement with an empty store. Use a
standalone expression or a store root with a suitable `default.nix`.
On the trusted originating store, set `source` to the exact store root and
read its metadata before publication.

```sh
nix path-info --recursive --json --json-format 2 -- "$source" |
  jq -e --arg root "${source##*/}" '.info[$root] | select(.) | {narHash, narSize}'
```

Set `settings.source` to the literal store path and `settings.inputArtifact`
to that result. Replace any earlier `/srv/hydra/jobs.nix` setting. Interpolating
a derivation would add the source to the role closure. Set
`settings.evaluator.inputCache` to the HTTPS cache URL with a DNS name
and optional path. Install its trusted public key on the evaluator. Protect
the cache’s reference metadata and supply any inputs outside the closure
separately. The example uses impure evaluation.

Render the evaluator fragment separately on the operator’s machine.

```sh
nix eval --offline --impure --json --expr '
  (import ./examples/managed-cloud/scheduled (import ./settings.nix)).evaluatorInput'
```

Merge the printed `iets`, `profiles` and `inputStaging` fields into the
managed evaluator configuration. Ensure `nix` and `nix-store` are installed
under `/run/current-system/sw/bin`. The managed helper appends
`--eval-store daemon`. The gateway binds the path, SHA-256 NAR
hash and size. The evaluator can change cache routes without changing that
binding. Fresh starts verify the supplier even on a local hit, then stage
and check the closure in the evaluator daemon before launch. Keep that copy
available through evaluation. Exact replay reads the original journal.
A recorded staging refusal requires a new attempt after repair.

Upgrade the gateway, evaluator and helpers together before admitting staged
work. Drain existing unstaged work with its original profiles first. Preserve
the protected journal and execution history across replacement. Changing
the source or its identity requires a new binding.

## Install the authorities first

* Provide a single PostgreSQL writer DNS name for databases `source`
  (evaluation registrations), `ledger` (evaluation grants) and `managed`
  (destination registrations and grants). Copy each original pair of
  registration origins and its ledger history into `evaluation` and
  `destination`. Retain the destination's wire history and scope.
* Install the transfer policy from [default.nix](default.nix) before serving.
  Provision the ordinary evaluation and managed warm pools, registration
  intervals, caller and enrollment state, both admission and held cursors,
  and a dedicated evaluator roster. Each pool has one CPU unit. Preserve
  the installed histories across controller replacement.
* Bind `evaluator.authority` to the original protected journal and
  `evaluator.iets` to its executable. Run the managed evaluator with the
  rendered [source configuration](#retain-the-source-independently),
  its managed Iets directory and supervisor. The evaluation worker
  `eval` has claimant 4 and operation 3.
* Select `greeting` output `out` for worker `builder`, claimant 19, operation
  81 and launch profile `ci`. Use a common local Nix store and keep the
  reported derivation and inputs available to that worker. Protect its
  execution directory and provision the one-claimant fleet. A separate
  operator or scaler must advertise and admit the live worker at the
  configured endpoint. The scheduler checks that route on each pass.

Mount the server CA at `/etc/hydra-scheduled/ca.pem` and a mode 0600
`/run/hydra-scheduled/ACTOR.pgpass` owned by each `hydra-scheduled-ACTOR`
service user before startup. Use the exact host, port 5432, database and
`hydra_ACTOR_SERVICE` logins from `/etc/hydra-scheduled/ACTOR.conf`.

| Actor | Read-only services | Services with writes |
| --- | --- | --- |
| gateway | source_ro, ledger_ro, managed_ro | source_rw for fresh trigger registration |
| reconciler | source_ro | ledger_rw for evaluation, managed_rw for transfer |
| scheduler | managed_ro for registrations | managed_rw for the ledger and cursors |

Assign the corresponding database privileges externally, including schema
usage, reads and execution of required checks. Restrict each writer to its
operations. Service names and libpq target selection confer no privileges.
Keep readers on the same current primary as their writers.

## Supervise visits

For discovery, install the trigger cursor **once** after the transfer
policy, before starting the timer. Use the operator's copy of the
reconciler settings with permission to create the table on the original
evaluation ledger. Keep `project`, `jobset`, `managedWarmQueue` and the
same optional `trustDirectSuccess` setting. The installer accepts the
full visit configuration or a copy without `host`, `port` and `deadlineMs`.
Both exact and discovery visits require the evaluator’s IPv4 host
and port. An optional deadline must be positive. From the same checkout run

```sh
nix run .#hydra-evaluation-reconciler-postgres -- --install-roster /absolute/path/to/operator.json
```

Give the running reconciler permission to read and update
`hydra_resource_reserved.trigger_cursor` on that ledger. Keep the original
project, jobset, histories, policy, placement and direct trust setting
across restarts. Never recreate a missing cursor during normal operation.

Save the intent durably. POST `{"force":true,"triggerId":"ci-1"}` to
`/api/v1/jobsets/demo/scheduled/trigger` and keep the returned run
identity. Repeat an uncertain submission with the same body.

* With discovery, the timer runs
  `hydra-evaluation-reconciler-postgres --visit-roster CONFIG`.
  Each pass reads at most one candidate after the saved invocation.
  The first pass of a round fixes its last invocation. Later arrivals
  wait for the next round. An empty registry prints `empty`.
  Competing callers can visit the same trigger. Only a winning cursor
  comparison prints `advanced`. Another winner yields `superseded`.
  A failed visit still exits nonzero after the comparison and can be
  retried next round. An unreadable page or missing identity blocks
  advancement. After interruption, read the cursor again by repeating
  the command. Do not infer completion from cursor movement.
* With an explicit list, each timer runs
  `hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID`.
  The example accepts 1–100 letters, digits, underscores or hyphens
  per listed ID. They appear in public configuration. The gateway can
  accept other IDs that receive no visit.

Timers start at boot and repeat two seconds after each visit ends.
Each visit can advance admission and held work for the
whole dedicated evaluator roster. Only the requested trigger supplies a
report for transfer. Keep visiting after both `pending` and `transferred`.
Transfer confirms the child proposal. The managed producer must join
before its command outcome can release capacity. Direct success remains
untrusted. Retire a timer only after checking settlement and release.

A fresh transfer after seal requires a successful journal with exactly
one report in total. That report must provide the selected output, and
the attempt must have an empty checkpoint and no destination registration.
For longer evaluations, initiate transfer while the producer is still open.
The [managed HTTP fixture](../../../lean-tests/gateways/NamedAdmission.lean) keeps
the producer open until transfer to exercise early realization.
The separate `hydra-scheduler-postgres schedule-managed-warm CONFIG`
process polls for admission and held realization work. Observe the run
through the gateway. A historical result alone proves no current
artifact availability or publication.

## Authorize one replacement after loss of the original evaluator

This optional recovery path needs both protected database histories and
an independently authenticated replacement journal. The old evaluator
can still be running. Authorize that overlap explicitly, reserve spare
capacity and coordinate identity allocation across all writers. Exclude
older writers that could register a child without first accepting a
selection. These commands do not replicate evaluator storage.

Add a `managedSuccessor` object beside `managedWarmQueue` in the protected
operator configuration. Supply the replacement's distinct `authority`,
IPv4 `host`, numeric `port` and `maxConcurrent` from 1 through 256.
Optional `deadlineMs` and `reportReconstructionBytes` apply to this route.
Keep this authority fixed if its address changes.

After installing the original transfer policy, run
`hydra-evaluation-reconciler-postgres --install-managed-successors CONFIG`
once with schema privileges on the evaluator ledger. If the reply is lost,
inspect the migration before proceeding. A second creation fails.
Grant the reservation writer read and insert access to
`hydra_resource_reserved.report_successors` in addition to the required
grant and checkpoint permissions. Visitors only read this receipt table.

Save an operator-approved JSON file REQUESTS before issuing the reservation.

- Set `action` to `reserve-managed-successors`. Copy `project`, `jobset`,
  `evaluatorHistory` and `destinationHistory` from the scheduled jobset
  and its two ledger pins. Set `originalAuthority` and `successorAuthority`
  to the original rule and replacement journal authorities. Copy
  `claimant` and `operation` from the original evaluation placement.
- Supply a nonempty `entries` array. For each trigger set `trigger` to the
  registered ID, `request` to the original invocation, `generation` to
  `"0"` and `frontier` to the number of committed reports, from 1 to 256.
  The prefix must be open, contain no selected job and have no pending
  transfer. Keep the original held grant.
- Allocate a higher `nextAttempt` in that invocation, a fresh grant
  `nextOperation` and a fresh producer `nextToken` as a 64-character
  lowercase hexadecimal string. Use decimal strings for claimant, request, generation, attempts
  and operations. Keep tokens and both files private.

Run `hydra-evaluation-reconciler-postgres --reserve-managed-successors CONFIG REQUESTS`.
The command tries entries in order. A failure can leave some or all
grants committed. Repeat the exact request after an uncertain reply.
`recorded` confirms historical evidence, including after cancellation.
It grants no independent permission to start work.

To dispatch, copy the same file with only `action` changed to
`visit-managed-successors`. Run
`hydra-evaluation-reconciler-postgres --visit-managed-successors CONFIG VISITS`
on that copy. Each visit checks the live grant before Start. Repeat
after `deferred` or `unconfirmed`. A `matched` result confirms the retained
prefix only. Neither command selects a new child or releases a charge.

### Poll existing reservations from the trigger roster

For a **new roster**, set `managedSuccessorPolling` beside
`managedSuccessor` in the protected reconciler configuration before
`--install-roster`. Keep both evaluator routes. The setting is optional.

* `visit` checks recorded successor grants and compares their retained
  reports. A prefix match still reports `pending`.
* `visit-and-repair` also finishes an already accepted child transfer.
  After installing the successor receipt table, run
  `hydra-evaluation-reconciler-postgres --install-managed-successor-selection CONFIG`
  once on the same ledger. Grant the repair role read access to the
  selection and delivery records and permission to record delivery,
  register the exact child and retain its enrollment.

Use the same mode and journal authority for every replica. Omitting the
setting preserves ordinary roster behavior. The cursor keeps the mode and
journal identity across restarts. A changed mode requires a separately
planned migration. Never recreate a cursor to change the mode.

Run `hydra-evaluation-reconciler-postgres --poll-roster CONFIG` under
supervision or repeat `--visit-roster CONFIG`. A new coordinator can
recover the recorded intent without REQUESTS. Both commands still need
the original protected histories. Repair can finish after cancellation,
including after a registration reply was lost. These modes do not
authorize a new attempt, accept a new successor selection or settle
either producer.
