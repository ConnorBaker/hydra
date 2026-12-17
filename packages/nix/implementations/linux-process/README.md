# Local descendant joins for managed warm workers

The opt-in `hydra-managed-warm-worker-postgres-local` package accepts the
same worker configuration and `HYDRA_WORKER_INSTANCE` as the systemd package.
It starts the admission executor as a subprocess with an empty inherited
environment. That executor still reads the original instance-bound grant,
enters the filesystem gate once, and retains the checked result. The
historical `systemdRun` handoff field carries the local manager path in
this profile. The distinct executor command makes an old executor reject
the handoff.

## Before opening admission

* Provision the existing protected PostgreSQL route and a private, persistent
  execution directory with stable locking and atomic hard links. Keep one
  supervisor and one authoritative copy. Give each new supervisor a fresh
  instance identifier, including after a restart within a Pod.
* Use a dedicated writable local Nix store at `/nix/store`, isolated build
  users in `nixbld`, and a working Nix sandbox. Check a real sandboxed
  realization in that deployment. The pinned build command disables remote
  builders, substitutions, plugins and hooks. The deployment must exclude
  delegation outside the process tree, including daemon sockets and
  external services. Protect the executable paths and Nix configuration.
  This manager adds no network, mount or cgroup isolation.
* Before registering the worker or opening the gate, wait for the worker's
  route check. Startup probes the Linux subreaper, no-new-privileges,
  anonymous report file, descriptor closure, fork and wait operations.
  An unavailable operation or incompatible manager reply prevents serving.
  This probe cannot establish store isolation or nondelegation.

The manager buffers the trusted build helper's report and waits until it
has reaped the helper and all remaining descendants, including detached
grandchildren. It forwards the report only after a successful helper exit.
The helper separately reports Nix's exit status. A failed manager or
interrupted executor can leave a permanent charge. Preserve the original
boundary for reconciliation. An admitted occurrence without a joined
record cannot retire on the strength of process exit, Pod deletion or an
idle replacement. Only checked terminal records survive as replay evidence.

This profile has no durable process reattachment, freezer, cgroup telemetry
or guarantee that a build survives supervisor replacement. The direct
Helm worker profile uses the host Nix daemon and cannot supply this local
join. The Linux package tests exercise a detached grandchild, helper failure
and manager loss. The PostgreSQL fixture uses simulated store commands.
A stock Nix build in a container remains a separate deployment check.
