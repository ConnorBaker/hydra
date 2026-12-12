# Hydra

Hydra is a continuous integration service for Nix projects.
This branch connects the Perl jobset pages to a Lean control plane.
Evaluators discover jobs.
Nix builds selected outputs.
A build can start from an early report while evaluation continues.

The scheduler can place both evaluations and builds on compatible workers.
The reference and HiGHS planners advise on placement.
Separate tools collect worker telemetry, forecast demand and verify artifact transfers.

## Run the web UI

On Linux with flakes enabled and a running Nix daemon, run the [local example](./examples/local/README.md) as a regular user from the checkout root.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra -- ./examples/local/deployment.json
```

1. Open [local/hello](http://127.0.0.1:3000/jobset/local/hello) and choose **Evaluate jobset**.
2. Refresh until the run and the `greeting` build both show `succeeded`.
3. Read `greeting.txt` in the output directory shown on the page.
   Expect `Hello from Hydra!`.

Press Ctrl+C to stop Hydra.
This example uses the local daemon directly and loses run status on restart.

[Compare Iets and `nix-eval-jobs`](./examples/evaluator-comparison/README.md) on the same input, or [queue a build without the web UI](./examples/headless/README.md).
The [deployment guide](./docs/manual/HydraDocs/Deployment.lean) covers scheduling with durable grants, remote evaluators and standalone workers.

## Kubernetes examples

Run `nix build .#hydra-helm-examples` to inspect the rendered manifests in `result/` without a cluster.
The [Helm guide](./deploy/helm/hydra/README.md#example-setups) pairs each setup with prerequisites and tests.

- For the browser setup, pair the [fixed backend](./deploy/helm/hydra/examples/backend.yaml) with the [web gateways](./deploy/helm/hydra/examples/web.yaml).
  Provision Envoy Gateway and CloudNativePG separately.
- For a [reusable worker pool](./deploy/helm/hydra/examples/workers.yaml), start with one warm worker and one standby at zero replicas.
  An external scaler can wake the standby on a grant or under CPU pressure.

## Goals

Compare evaluators on the same inputs and preserve what callers can learn about a job when a scheduler, store or notification engine changes.
Support local use with SQLite on NixOS and other Nix platforms.
Let replicas recover work across hosts without a designated head node.
The [roadmap](./docs/manual/HydraDocs/Roadmap.lean) tracks the remaining work.

The Lean control plane uses Protobuf/gRPC for remote worker calls.
Lean checks selected exchanges through choreographies and session types.
The same contracts can guide changes in upstream Rust.

These candidate deployments illustrate the choices the interfaces should support.

| Responsibility | Local | AWS | On premises |
| --- | --- | --- | --- |
| Web and gRPC ingress | Local listeners | Application Load Balancer | Envoy Gateway or HAProxy |
| Triggers, grants, and outcomes | SQLite | RDS PostgreSQL Multi-AZ | PostgreSQL with Patroni or CloudNativePG |
| Wake-ups and workflow supervision | Periodic reconciliation | SQS, Lambda, or Step Functions | NATS JetStream or Temporal |
| Evaluation and realization | Local `iets` and Nix | EC2 worker pools | VM pools or warm Kubernetes workers |

## Develop

Build the [Verso Blueprint](./docs/manual/HydraDocs.lean) with `nix build .#hydra-design-manual`.
To read it locally, run `python3 -m http.server --bind 127.0.0.1 --directory result 8000` in the [Lean shell](./AGENTS.md) and open [Follow a request](http://127.0.0.1:8000/Request/).
Use **Contracts** for the design, semantics, interfaces and protocols, **Implementations** for available adapters and **Verification** for the [test fixtures](./docs/manual/HydraDocs/Verification.lean).

Follow [AGENTS.md](./AGENTS.md) for the pinned Lean environment and checks.
Start at [Hydra.lean](./lean/Hydra.lean) for the Lean modules.

The [upstream Hydra manual](https://nixos.org/hydra/manual/) and [JSON API schema](./hydra-api.yaml) describe the original implementation.

Hydra is licensed under [GPL-3.0](./COPYING).
Icons are provided by [EmojiOne](http://emojione.com).
