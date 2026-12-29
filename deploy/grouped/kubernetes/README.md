# Grouped Kubernetes workloads

Import [default.nix](default.nix) directly. `constructors { inherit lib namespace; }`
provides the shared Kubernetes object helpers. `privatePostgres` contains the
`volume` and `init` specs for copying an immutable Secret to a private tmpfs.

```nix
(import ./deploy/grouped/kubernetes).mkWorkloads {
  inherit lib cfg portable pooled;
  inherit cacheGateway accountAnnotations spotTolerations ingress;
}
```

Supply Nixpkgs `lib` and one grouped fleet `cfg` (names, ports, Secret names,
ordered slots, warm baseline and service configuration functions). `portable`
selects a Pod-local Nix daemon instead of the node daemon. `pooled` requires
builders to run on distinct nodes. The site supplies four callbacks:

- `cacheGateway { inherit cache image reader; }` returns `volumes` and
  `initContainers` for a pinned loopback cache at `http://127.0.0.1:18082/cache`.
  Validate the image digest and distinct reader/writer identities. Builders pass
  `reader = false`; the site can reuse the callback with `true` for a read-only
  client. Keep gateway identity mounts off the worker and signing keys off the
  gateway.
- `accountAnnotations cache role` returns ServiceAccount annotations or `null`
  for each of `"writer"` and `"reader"`.
- `spotTolerations cache pool` returns extra builder tolerations, normally `[]`.
  Both this and `accountAnnotations` receive `null` for `cache` with direct
  S3-compatible storage, which does not call `cacheGateway`.
- `ingress { inherit hostname certificateArn albVpcCidr; }` returns objects to
  append to the control plane, or `[]`. All three fields default to `null`.
  Supply the same `albVpcCidr` to the foundation; it permits that additional
  source CIDR on the gateway port only.

`mkFoundation`, `mkEvaluators`, `mkBuilders` and `mkControlPlane` each return
an ordered Kubernetes `List`. Use the `items` as release inputs. Supply pinned
images and Secret names, not Secret contents. Pass the same `nativeCache` to
foundation and builders. Its `bucket` and `region` must match the builder inputs;
do not also supply `cacheCredentialsSecret`. Bind the control plane to the actual
builder Deployment UIDs and verified receipts for this installation. Rendering
does not authorize a restart.
