# Two Helm gateways and one managed host

These steps connect two gateway Pods to an existing protected CloudNativePG writer, a managed evaluator and one external systemd worker. The host actuator reconciles explicit operator intent. For demand-driven Pod scaling see the [separate Helm worker profile](../../deploy/helm/hydra/README.md#install-and-bind-the-workers).

## Prepare the endpoints

Use Linux with systemd, cgroup v2 and a local writable Nix store on the builder. Import `(import ./worker.nix { inherit hydra; })` in the builder’s NixOS configuration, with `hydra` bound to this flake. Keep the unit disabled at boot. Give only the host controller authority to change it. Restrict access to the builder’s TCP port 20070 and the evaluator endpoint to trusted callers. Both the controller on the builder and the separate scheduler need to reach the builder’s Service.

From the repository root, copy the example files to a protected working directory and set `work` to its absolute path. Edit the builder hostname and address in `backend.yaml`, both gateway hostname labels in `gateways.yaml`, and the evaluator IPv4 address or DNS name in `setup.json`. Use a fresh namespace. Preload the image on both selected gateway nodes.

```sh
set -eu
umask 077
example=examples/managed-warm-helm
chart=deploy/helm/hydra
image=$(nix build --no-link --print-out-paths --impure --expr '
  let hydra = builtins.getFlake ("git+file://" + toString ./.);
  in import ./examples/managed-warm-helm/gateway-image.nix { inherit hydra; }')
# On each selected K3s node, import the copied image with k3s ctr images import.
helm install hydra-backend "$chart" --create-namespace -n hydra -f "$work/backend.yaml"
kubectl -n hydra get service scheduled-builder -o jsonpath='{.spec.clusterIP}'
```

Set `site.json`’s `builderService` to the returned IP or a DNS name usable from both the controller and scheduler. Keep the same configured name across reconciliation if its address changes. Each call resolves that name and still checks the admitted worker. Set `installation` to a new retained nonce from `openssl rand -hex 32`. Set the exact source, evaluation arguments, Iets path, worker system and signed cache endpoint. Supply the cache public key to the builder. Use a dedicated, already provisioned managed Iets evaluator with the same source, arguments, profile, selection and cache publication policy. Copy its journal authority into the rule. The sample selects `ci.job` output `out`. Keep all operation and claimant IDs as decimal strings. The installer supports one CPU per role and local stores at `/nix/store`.

## Install once under exclusive custody

Provide three distinct fresh databases on the same fenced writer. The setup process needs schema creation rights. Use protected libpq service files with authenticated transport, the writer endpoint and role-specific credentials. Keep credentials out of Nix. Grant access separately for the services in each file.

| File | Required services |
| --- | --- |
| Operator | source, ledger, managed |
| Gateway | source for trigger registration, source_ro, ledger_ro, managed_ro for reads |
| Reconciler | source_ro, ledger, managed |
| Scheduler, host controller and worker | managed, with each role’s own permissions |

Fence all other writers during installation. Never reuse a partial installation. The command checks actual database names and existing Hydra schemas before writing. Transactions commit independently. A failure can leave durable state, even if the reply was lost. Keep all three histories offline and inspect the reported schemas and protected backups before recovery. An unavailable target is unknown. Successful setup verifies the linked transfer, held cursors, closed gate, suspended intake and empty worker route.

```sh
set -C
nix run .#hydra-managed-warm-setup-postgres -- "$work/setup.json" > "$work/pins.json"
jq -esf "$example/render.jq" "$work/setup.json" "$work/pins.json" "$work/site.json" > "$work/roles.json"
for role in gateway worker scheduler host reconciler; do
  jq -e --arg key "$role" '.[$key]' "$work/roles.json" > "$work/$role.json"
done
kubectl -n hydra create secret generic scheduled-gateway \
  --from-file="$work/gateway.json" --from-file=pg_service.conf="$work/gateway.conf"
helm install scheduled "$chart" -n hydra -f "$work/gateways.yaml"
```

Keep the original pins, site settings, policies and role files protected against replacement and rollback. The renderer compares the supplied policy and pin shapes offline. Only the services can verify live database bindings. Install the individual JSON files in `/run/hydra` on their respective hosts, including the configured libpq files. The chart mounts only `gateway.json` and `pg_service.conf` from the Secret. Include any public server CA in the image and set `sslrootcert` accordingly. Keep private keys out of the image. Client certificate authentication needs an additional protected mount. These commands assume the working shell exits on failure.

## Optional publication journal

To read a completed publication after losing its sender, follow the [journal fixture](../../nixos-tests/kubernetes-managed-warm-gateways-journal.py). After setup and before rendering, run `hydra-managed-warm-issuer-postgres --provision-publication SERVICE` once with a protected JSON service target for the managed writer. Retain the returned identity outside the sender. Set `site.json`’s `namedPublication` to the following shape, using your protected receiver route, actual receiving registry directory and journal identity.

```json
{
  "receiver": "scheduled-receiver",
  "host": "receiver.internal",
  "port": 18086,
  "maxBytes": 4194304,
  "deadlineMs": 10000,
  "journal": {
    "postgres": { "service": "managed_ro", "serviceFile": "/run/hydra/pg_service.conf" },
    "identity": "replace-with-provisioned-identity",
    "directory": "/var/lib/scheduled/receiver-pins"
  }
}
```

Grant the gateway reader schema usage and table reads on `hydra_named_publication`. Keep the issuer’s journal writer credentials separate. Follow the [issuer commands](../../docs/manual/HydraDocs/Implementation/Stores.lean) to reserve the original order before delivery and confirm it with `--resume-publication` after installation. Both gateways still need live access to the receiver and its retained closure. Replicating the journal alone does not protect the receiver’s disk.

## Run and retire the worker

As the sole operator on a fresh builder, initialize the execution boundary and journal once. Keep both directories, the lock inode and the unit identity across controller replacement.

```sh
set -euC
host=/run/hydra/host.json
state=/var/lib/hydra-managed-host
install -d -m 0700 "$state" /var/lib/hydra-managed-worker
hydra-realization-worker --init-managed-nix /var/lib/hydra-managed-worker/execution
umask 077
: > "$state/journal.lock"
echo running > "$state/journal.desired"
hydra-scheduler-postgres install-managed-host "$host"
reconcile_host() {
  version=$(hydra-scheduler-postgres inspect-managed-host "$host")
  hydra-scheduler-postgres reconcile-managed-host "$host" "$version" --once
}
reconcile_host
reconcile_host
```

Repeat finite turns on `pending` until `running`. Each turn advances the controller epoch. Give the scheduler a chance to finish admission between turns. Submit a saved trigger to `hydra-managed-warm-gateway:8080/api/v1/jobsets/demo/scheduled/trigger` over the protected route. Retain the token and exact body across retries. Set `token` to that saved trigger ID. Run repeated evaluator visits on the reconciler host and the scheduler separately on its host.

```sh
nix run .#hydra-evaluation-reconciler-postgres -- /run/hydra/reconciler.json "$token"
nix run .#hydra-scheduler-postgres -- schedule-managed-warm /run/hydra/scheduler.json
```

To retire, fence concurrent host controllers, atomically replace `journal.desired` with a protected file containing `stopped` and repeat `reconcile_host`. Suspension bars new grants. Pending turns continue existing assignments through joined settlement. Only an idle turn can withdraw and stop the worker. A lost manager result blocks further effects until an operator resolves it. This protocol covers controller process interruption on a retained host. It assumes no reboot, storage rollback, competing unit management or detached manager jobs. Reuse the existing installation to request `running` again.

The [six-guest test](../../nixos-tests/kubernetes-managed-warm-lifecycle.py) consumes these same role configurations with its own routes and optional publication endpoints. To exercise just installation and rendering, run `bash examples/managed-warm-helm/check.sh "$(nix build --no-link --print-out-paths .#hydra-managed-warm-setup-postgres)/bin/hydra-managed-warm-setup-postgres"` as an unprivileged user with PostgreSQL tools, jq and a short private TMPDIR.

## Optional controller handoff on the same builder

Choose this mode **before initial installation**. Add `issue` to `setup.json` with `installation` equal to the site nonce and `holder` a separate retained `openssl rand -hex 32` value. The renderer puts the issued `controllerTerm` only in the scheduler and host configurations. Keep the original pins. Give each controller its own immutable files. The worker, evaluator and gateway never need the assignment.

Only the trusted operator may install a handoff intent and issue a successor. Restrict both the journal directory and the database clients accordingly. Keep the same authoritative writer, host, lock, worker and supervisor. Fence the previous controller, scheduler, manager commands and any independent writers before changing intent. Verify outstanding external effects have settled. A process exit or timeout cannot establish this. Leave the worker and its execution units serving existing grants.

On the builder, use the predecessor’s host file and a fresh successor identity. Retain the exact intent and keep both controllers fenced until a positive receipt.

```sh
set -euC
umask 077
next=$(openssl rand -hex 32)
jq -e --arg next "$next" '{fromTerm:.controllerTerm,toHolder:$next}' "$host" > "$state/handoff.new"
mv "$state/handoff.new" "$state/journal.desired"
version=$(hydra-scheduler-postgres inspect-managed-host "$host")
hydra-scheduler-postgres transfer-managed-host "$host" "$version" "$next" > "$work/receipt.json"
```

On interruption leave the marker in place. Recover `next` from `journal.desired` and inspect a fresh version. Use `confirm-managed-host` with the same arguments, retaining positive output in a fresh protected file. Only an exact positive readback permits issuance. An earlier SQL client could still commit after a negative observation. Retry only the identical transfer while fenced. Resolve any pending manager journal independently.

Render from the original inputs and authenticated receipt. The renderer checks identity and shape offline. It cannot tell whether an old receipt is still current.

```sh
jq --slurpfile receipt "$work/receipt.json" -esf "$example/render.jq" \
  "$work/setup.json" "$work/pins.json" "$work/site.json" > "$work/successor.json"
for role in host scheduler; do
  jq -e --arg key "$role" '.[$key]' "$work/successor.json" > "$work/$role-next.json"
done
```

Install only those two files for the successor. Atomically replace `journal.desired` with `running` or `stopped`, set `host` to the new host file and resume finite turns under that assignment. Resume scheduling with the new scheduler file after readiness. The handoff suspends intake while preserving existing charges. It has no automatic expiry or cross-host takeover.
