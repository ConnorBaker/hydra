# Grouped control image

From the Hydra repository root, with `hydra` the Hydra flake and `pkgs` its
pinned Linux package set:

```nix
import ./deploy/grouped/image {
  inherit hydra pkgs;
  portable = true;
  # Optional: use your own lane -> Nix file and Iets argument vector.
  # job = lane: ./jobs + "/${lane}.nix";
  # evaluationArgs = hydra.lib.groupedSpec.evaluationArgs;
}
```

The stock demo derives the job platform from the image package set. On ARM set `spec.workerSystems = [ "aarch64-linux" ];` and provision matching workers. The result is a Docker archive, not a registry upload. The default jobs expose
`ci.job` for lanes `a` and `b`. Keep replacement jobs self-contained: the
built-in staging cache publishes their derivations and the pinned Bash and
coreutils closures. `hydra-fleet sources-v2` reports the exact source paths
and arguments to bind to the installation. Do not change an existing
installation's inputs by replacing its image.

With `portable = true`, mount writable, Pod-private `/nix/var` for the local
Nix daemon, roots and store. Otherwise use the host daemon socket at
`/nix/var/nix/daemon-socket`, read-only `/host/nix/store` and writable
`/var/lib/hydra-nix` for the roots. Never mount over the image's `/nix/store`.
Provide writable `/tmp` in either case. Mount the staging signing key only
for `staging-cache`; `recover-cache TRIGGER_ID` consumes a recovery profile
on stdin and uses a separate reader identity. No credentials belong in the
image or job sources.

For a fresh install, check the exact `sources-v2 bootstrap-staged-v1` reply
(and `sources-v2 cloud-store-v1` for portable stores). Only the installer
should dispatch the one-shot writers. It must preserve intent, exact request
bytes, Pod identity, replies and independent observations. The entrypoint
checks the supplied SHA-256 and rejects repeated JSON fields before handing
the file to `hydra-fleet-initialize`. A successful roster also needs the
termination witness from a separate read-only scope observation. Lost replies
are not permission to run a writer again.
