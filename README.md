# Hydra

Hydra is a continuous integration service for Nix projects. This branch connects the jobset pages of the Perl web UI to Lean orchestration over HTTP. Evaluator workers run `iets` or `nix-eval-jobs`, and realization workers run Nix. Standalone reference and HiGHS planners advise on placement. Independent tools collect worker telemetry, forecast demand and verify artifact transfers.

## Goals

Define the observations and guarantees that let Hydra swap evaluators, schedulers, stores, and notification engines independently. Lean checks selected exchanges through choreographies and session types. The runnable Lean control plane exercises the design using Protobuf/gRPC for calls to remote workers. The checked interfaces and protocols can guide equivalent changes in upstream Rust.

- **Compare evaluators.** Benchmark `iets` and alternatives on the same inputs under a common report contract. Start eligible builds as reports arrive, and let a scheduler place both evaluations and builds on compatible local or remote workers.
- **Run locally.** Use `nix run` on NixOS and other Nix-supported systems with bundled tools and local SQLite.
- **Run across hosts.** Let replicas accept and recover work without a designated head node, using replaceable ingress, persistence, and execution services.

These candidate deployments illustrate the choices the interfaces should support.

| Responsibility | Local | AWS | On premises |
| --- | --- | --- | --- |
| Web and gRPC ingress | Local listeners | Application Load Balancer | Envoy Gateway or HAProxy |
| Triggers, grants, and outcomes | SQLite | RDS PostgreSQL Multi-AZ | PostgreSQL with Patroni or CloudNativePG |
| Wake-ups and workflow supervision | Periodic reconciliation | SQS, Lambda, or Step Functions | NATS JetStream or Temporal |
| Evaluation and realization | Local `iets` and Nix | EC2 worker pools | VM pools or warm Kubernetes workers |

The [Verso Blueprint](./docs/manual/HydraDocs.lean) records the semantics, proofs, adapter status, and open obligations. See [Deployment and failover](./docs/manual/HydraDocs/Deployment.lean) for the guarantees each deployment needs and the scenarios tested so far.

## Kubernetes examples

Run `nix build .#hydra-helm-examples` to inspect the rendered manifests in `result/` without a cluster. The [Helm guide](./deploy/helm/hydra/README.md#example-setups) pairs each setup with its prerequisites and NixOS tests.

The browser setup uses two releases.

- [Fixed backend](./deploy/helm/hydra/examples/backend.yaml) runs one evaluator and routes builds to two host-managed workers.
- [Web gateways](./deploy/helm/hydra/examples/web.yaml) use separately provisioned Envoy Gateway and CloudNativePG. Set `web.concurrent=true` to run both web replicas.

[Reusable workers](./deploy/helm/hydra/examples/workers.yaml) form a separate pool with one warm worker and one standby at zero replicas. An external scaler uses one protected ledger to wake the standby on a grant or prewarm it under CPU pressure from a charged worker. With a configured cache, workers can fetch missing inputs on demand.

## Run the web UI

On Linux with flakes and a running Nix daemon, try the [local example](./examples/local/README.md) from the checkout.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra -- ./examples/local/deployment.json
```

Open [local/hello](http://127.0.0.1:3000/jobset/local/hello) and choose **Evaluate jobset**. Refresh until the run and the `greeting` build both show `succeeded`. In the output directory shown in the table, run `cat greeting.txt` to see `Hello from Hydra!`. The example keeps run status in memory and resets it on restart.

The [deployment guide](./docs/manual/HydraDocs/Deployment.lean) covers `nix run .#hydra-web -- ./jobsets.json`, supervised scheduling with durable grants, remote evaluators and standalone workers.

[Compare Iets and `nix-eval-jobs` locally](./examples/evaluator-comparison/README.md) by checking whether both runs report the same output path for the greeting job.

## Develop

Follow [AGENTS.md](./AGENTS.md) for the pinned Lean environment, declaration search, and checks. Start at [Hydra.lean](./lean/Hydra.lean) for the Lean modules. Run `nix build .#hydra-design-manual` for the HTML manual and see [Verification](./docs/manual/HydraDocs/Verification.lean) for NixOS integration fixtures.

The [upstream Hydra manual](https://nixos.org/hydra/manual/) and [JSON API schema](./hydra-api.yaml) describe the original implementation.

Hydra is licensed under [GPL-3.0](./COPYING). Icons are provided by [EmojiOne](http://emojione.com).
