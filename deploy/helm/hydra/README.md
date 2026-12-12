# Hydra on Kubernetes

The NixOS tests install this chart on offline K3s guests. Nix supplies the images, executable paths and job profiles. The driver checks application readiness, submits browser requests and injects failures.

## Try the chart

From the repository root, check both example profiles with Nix. The second command builds the integrated browser and writer failure scenario on x86-64 Linux with KVM. Allow 16 GiB of guest memory plus space for the host and images.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix build -L --no-link .#checks.x86_64-linux.helm-chart
nix build -L --no-link .#hydraJobs.nixosTests.kubernetes-hydra.x86_64-linux
```

To inspect the manifests with Helm, render the releases separately. These examples use placeholder image tags, paths, addresses and profiles.

```sh
chart=deploy/helm/hydra
helm template hydra-backend "$chart" -n hydra -f "$chart/examples/backend.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml"
helm template hydra-web "$chart" -n hydra -f "$chart/examples/web.yaml" --set web.concurrent=true
```

By default `evaluator.enabled` and `web.enabled` are false and `builders` is empty. Select at least one role. Names are fixed. Install each role once per namespace.

## Prepare the two releases

Use a disposable test cluster with the `hydra` namespace. Preload images on the selected hosts for `imagePullPolicy: Never`. Prepare Gateway API resources, Envoy Gateway, the CloudNativePG cluster, writer Service and application Secret separately. The Secret named by `web.databaseSecret` must have `username` and `password` keys. Keep credentials out of values files.

Adapt `examples/backend.yaml` as `backend.yaml`. Set the evaluator hostname and match `evaluator.state` to the journal directory in the image’s `/etc/hydra/evaluator.json`. Prepare that directory, its `tmp` subdirectory and the fixture gates. The evaluator uses the host Nix store and can call the daemon through its mounted socket. Start managed systemd workers on their assigned hosts. Each builder entry advertises one IPv4 address through a selectorless Service and an EndpointSlice. The slice declares readiness. Check each worker separately.

```sh
helm install hydra-backend "$chart" -n hydra -f backend.yaml
kubectl -n hydra get services
```

Adapt `examples/web.yaml` as `web.yaml`. Set `web.evaluator.host` and each lane’s `worker.host` to the corresponding ClusterIPs. Match ports, profiles and worker identities. Each lane binds one jobset hostname to a database, pool and worker. Set the existing Gateway, listener, writer Service and Secret names.

```sh
helm install hydra-web "$chart" -n hydra -f web.yaml
kubectl -n hydra get deployments,httproutes
```

Provision disjoint invocation ranges before submitting work when separate registries share an evaluator journal. Check each route through its public hostname and port.

The web example starts the primary and leaves the replacement at zero replicas. The driver explicitly scales the Deployments and switches Service selectors. With `web.concurrent=true`, both hosts serve the same routes and the proxies log browser traffic for the test. Use synthetic data. Neither mode installs a HorizontalPodAutoscaler.

The evaluator requests one replica on one host. A rolling update can overlap Pods. The tests cover fresh installs and recovery on the original journal disk. Upgrades, fencing competing producers and recovery after losing that disk remain open.
