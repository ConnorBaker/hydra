# Schedule one jobset on an installed managed queue

These optional NixOS roles connect the web gateway, a supervised evaluator
reconciler and a managed realization scheduler to existing authorities.
Use this example for an operator-maintained set of trigger IDs on
`demo/scheduled`. The gateway can accept **other IDs that receive no visit**.
The example supplies neither automatic discovery nor a progress guarantee.

## Evaluate the roles

From the repository root, with the pinned inputs already present, run

```sh
nix eval --offline --no-update-lock-file --impure --json --expr '
  let hydra = builtins.getFlake ("git+file://" + toString ./.);
  in import ./examples/managed-cloud/scheduled/check.nix { inherit hydra; }'
```

[check.nix](check.nix) evaluates the three modules together and prints the
packaged commands for the gateway, scheduler and two timers. It checks
the role configurations and rejects malformed targets, duplicate histories
and empty or repeated trigger IDs. Its addresses and history pins are
illustrative. This checks configuration only. It starts no services and
provides no evidence of cloud deployment, writer fencing or live failover.

Copy the `settings` shape from that check into a local `settings.nix` with
the actual protected identities, routes and source. Keep passwords out of
Nix. For a host configuration with `hydra` bound to this flake, use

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
  `evaluator.iets` to its executable. Run the managed evaluator with profile
  `source`, the exact source and evaluation arguments from the rendered
  jobset and `bindingDescriptor = {"managedExecution":"systemd-cgroup-v2"}`.
  Supply its managed Iets directory and supervisor. The evaluation worker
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

## Supervise a trigger

Save the intent durably. POST `{"force":true,"triggerId":"ci-1"}` to
`/api/v1/jobsets/demo/scheduled/trigger` and keep the returned run
identity. Repeat an uncertain submission with the same body. Persist
`ci-1` in the reconciler's `triggers` list and activate the module.
For simple systemd names this example accepts 1–100 letters, digits,
underscores or hyphens per ID. IDs appear in public configuration.

Each timer runs `hydra-evaluation-reconciler-postgres CONFIG TRIGGER_ID`
at boot and again two seconds after each visit ends. A missing registration
fails the visit. Each visit can advance admission and held work for the
whole dedicated evaluator roster. Only the requested trigger supplies a
report for transfer. Keep visiting after both `pending` and `transferred`.
Transfer confirms the child proposal. The managed producer must join
before its command outcome can release capacity. Direct success remains
untrusted. Retire a timer only after checking settlement and release.

**The first positive report must still be open when observed.** A fast
evaluation can seal before the next visit. Once sealed, only an existing
matching transfer can be recovered. For a controlled canary, keep the
producer open after the first positive report until the transfer is
confirmed, as in the [managed HTTP fixture](../../../lean-tests/NamedAdmission.lean).
The separate `hydra-scheduler-postgres schedule-managed-warm CONFIG`
process polls for admission and held realization work. Observe the run
through the gateway. A historical result alone proves no current
artifact availability or publication.
