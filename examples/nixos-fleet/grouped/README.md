# Grouped PostgreSQL roles on NixOS

Import `coordinator` on two separate hosts and `evaluator` on two listener
hosts. Each coordinator polls the same scheduled roster and runs the same
grouped admission and held-work passes. Neither process provisions a
database, writes a local journal or needs a transferred controller disk.
Both listeners serve one protected PostgreSQL journal through a stable
operator-provided gRPC address.

This example covers one project, jobset and selected output with multiple
live worker alternatives. Provide redundant ingress, a grouped gateway,
workers, worker admission and directory refresh, the Nix inputs and
protected PostgreSQL writers separately. Use private trusted networks.
Keep the writers and active producers independent of either coordinator.

## Install once

Use the same pinned Hydra packages on the operator and role hosts.
Protect an evaluator journal database and three fresh databases with
distinct names for the source registry, evaluation ledger and managed
destination. Keep one writable history per authority and exclude rollback.
Use absolute libpq service file paths and route all consumers to those same
histories through writer changes.

1. Provision the journal at epoch zero on an operator host without the
   listener unit installed. The service name, absolute service file path
   and admission limit are part of the journal identity. This example
   uses the systemd credential directory below and no admission limit.
   Give the operator a root-only `journal.conf` containing a `[journal]`
   service with provisioning privileges. Run as root with the packaged
   commands on PATH.

   ```sh
   umask 077
   cat > provision.json <<'JSON'
   {"postgresJournal":{"service":"journal","epoch":0,
     "serviceFile":"/run/credentials/hydra-group-evaluator.service/pg_service.conf"},
    "profiles":[]}
   JSON
   systemd-run --quiet --wait --pipe --collect --unit=hydra-group-evaluator \
     -p "LoadCredential=pg_service.conf:$PWD/journal.conf" \
     "$(command -v hydra-evaluator-worker)" --provision-journal "$PWD/provision.json" > authority
   ```

2. Prepare a grouped setup request. Use the stable evaluator address for
   `host` and `port`, the returned authority for `rule.authority`, and
   distinct worker IDs, operation numbers and claimants in preference
   order. For a starting request use the [single-worker input](../../managed-warm-helm/setup.json),
   remove `issue`, `controlledIntake` and `reserveWhileCold` if present,
   set `groupedManaged` to true and add a second complete placement.
   Match all three service references to the operator's libpq settings.
   Install the roster with the same `trustDirectSuccess` used on both
   coordinators. Only opt into this trust policy when a successful direct
   producer command establishes quiescence.

   ```sh
   hydra-managed-warm-setup-postgres setup.json > receipt.json
   jq '. + {trustDirectSuccess:true}' receipt.json > roster.json
   hydra-evaluation-reconciler-postgres --install-roster roster.json
   ```

   Stop on any failure. Inspect all histories after uncertain installation
   before proceeding. Retain the exact receipt independently of the hosts.
   The receipt contains installation pins and service references. Keep
   passwords, tokens and private keys out of the receipt and Nix evaluation.

## Configure ordinary hosts

Pin Hydra in the fleet flake. Supply a Nix store source containing the
selected job and its relative inputs, with exactly the same path, profile,
Iets executable and arguments on the gateway and both listeners. Match
the worker routes to the receipt in order. This profile requires distinct
worker endpoints. Ensure their names actually reach independent workers.

```nix
let
  roles = import (hydra.outPath + "/examples/nixos-fleet/grouped") {
    inherit hydra;
    receipt = builtins.fromJSON (builtins.readFile ./receipt.json);
    routes = [
      { claimant = "19"; host = "worker-a.internal"; port = 20070; }
      { claimant = "20"; host = "worker-b.internal"; port = 20070; }
    ];
    credentials = {
      scheduler = "/run/keys/scheduler.conf";
      reconciler = "/run/keys/reconciler.conf";
      evaluator = "/run/keys/evaluator.conf";
    };
    source = "${./jobs}/jobs.nix";
    evaluationArgs = [ "--eval-store" "daemon" ];
    journalEpoch = 0;
    trustDirectSuccess = true;
  };
in {
  imports = [ roles.coordinator ]; # Use roles.evaluator on each listener.
}
```

Deliver each host's root-only service files before the units start.
Systemd loads a separate credential for each dynamic service user.
The generated JSON under `/etc/hydra-group` is public. Each unit uses
private temporary storage. Permit the listener user to access the Nix
daemon. Limit access to the listener port on trusted interfaces.

| Service file | libpq entries |
| --- | --- |
| scheduler.conf | source_ro, ledger_ro, managed_rw |
| reconciler.conf | source_ro, ledger_rw, managed_rw |
| evaluator.conf | journal |

Use separate least-privilege principals. Follow the
[protected evaluator profile](../../../docs/manual/HydraDocs/Deployment/Evaluators.lean#L160)
for journal grants, including the column privilege used by the share lock.
Keep epoch changes with the administrator. Both destination references in a
role must use the same managed service. Preserve the evaluator journal
service name and credential path from provisioning. Each listener binds
all IPv4 interfaces on the installed port. Check protected reads on both
listeners before advertising them. A surviving listener can read retained
reports. A lost producer can leave an open attempt requiring recovery.

## Check the module wiring

From the repository root, evaluate two coordinators and two listeners
with illustrative pins. The check compares the packaged commands,
credentials and generated profiles and rejects crossed histories, repeated
workers and invalid credential paths.

```sh
nix eval --offline --no-update-lock-file --impure --json --expr '
  let hydra = builtins.getFlake ("git+file://" + toString ./.);
  in import ./examples/nixos-fleet/grouped/check.nix { inherit hydra; }'
```

Pass `installed = builtins.fromJSON (builtins.readFile ./receipt.json);`
alongside `inherit hydra;` to exercise an actual grouped receipt with
illustrative routes. This evaluates the units without starting services.
For a deployment drill, remove one coordinator after submission, replay
the same trigger and admit a fresh run through independent ingress with
the surviving units unchanged. Repeat with the other coordinator.
