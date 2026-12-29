# Grouped Hydra hosts

Import `hydra.nixosModules.grouped-fleet` on each application host. The
[module](../grouped-fleet.nix) manages processes, not provisioning. It does not
create a journal, choose a writer, issue a receipt or admit a worker. Do not
enable the separate `lean-fleet` services for the same work.

[Example: a worker](example.nix) is a NixOS module factory. Pass the same
pinned `hydra` flake, host-specific `installer` (`hydra-fleet-install`) and
`plan` (`hydra-fleet-plan`) packages used for provisioning. The example uses
private DNS and a restricted second interface; substitute the actual checked
inventory and firewall policy. The installed worker JSON, not its hostname,
selects its slot. The example does **not** start the worker.

- Set `role`, `lanes` (ordered source profiles), `endpoints` (planner,
  evaluators and workers, each endpoint `{ host, port }`) and `staging`
  (`hosts`, `port`, `url`). Only evaluators set `lane`: the physical journal
  key in `endpoints.evaluators`, even with shared initial routing. The planner
  binds loopback; the gateway uses 8080. Only signed inputs belong under
  `/var/lib/staging`. Staging backends may be private addresses; HAProxy health
  is not signature verification. The worker must receive its pinned trust file.
- `packages` defaults to Hydra's package set for this host. Supply the
  `installer` package and `prepareCredentials` executable store path. Put code
  and public paths, **not secret values**, in Nix. The root hook restores
  credentials from the host-bound checkpoint into `/run/hydra-fleet`. On
  non-workers it must also prepare inputs and copy the root-only `pg.conf` to
  `private/pg.conf` (root-only directory mode 0700, file owned by `hydra-fleet`
  mode 0400). Services bind that file read-only over the original path. The
  caller supplies the evaluator's `/etc/hydra-fleet/journal.json`, operator
  tools, network rules and any writer, evaluator-pool or ingress proxy.
- Services require successful credential preparation followed by
  `hydra-fleet-install restore config`. Restoration must check the original
  host identity and installation snapshot; it is not a fresh database
  observation. Control and evaluator boot activation also requires
  `/var/lib/hydra-fleet-install/armed/host` and the installer's identity check
  in `autostart`. Use the provisioning workflow to arm a host, never fabricate
  a marker. `hydra-fleet-ready` separately checks processes and the local
  readiness endpoint or evaluator listener.
- Stopping `hydra-fleet.target` on a controller stops its polling services and
  timer, not an in-flight host-group pass or remote producers. Workers have no
  fleet target or boot activation. Each explicit `hydra-worker` invocation
  needs a new registration challenge and positive admission decision.
