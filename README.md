# Hydra

Hydra is a continuous integration service for Nix projects. This branch connects the Perl web UI to Lean orchestration, evaluator workers running `iets` or `nix-eval-jobs`, and realization workers running Nix. Standalone reference and HiGHS planners advise on placement. Independent tools collect worker telemetry, forecast demand and verify artifact transfers.

## Goals

Define the observations and guarantees that let Hydra swap evaluators, schedulers, stores, and notification engines independently. Lean checks the role exchanges through choreographies and session types. Protobuf/gRPC is the current network adapter for those exchanges. The runnable Lean control plane exercises the design, and the checked interfaces and protocols can guide equivalent changes in upstream Rust.

- **Compare evaluators.** Benchmark `iets` and alternatives on the same inputs under a common report contract. Start eligible builds as reports arrive, and let a scheduler place both evaluations and builds on compatible local or remote workers.
- **Run locally.** Use `nix run` on NixOS and other Nix-supported systems with bundled tools and local SQLite.
- **Run across hosts.** Let replicas accept and recover work without a designated head node, using replaceable ingress, persistence, and execution services.

These examples motivate the interfaces. Each deployment can choose its own combination.

| Responsibility | Local | AWS | On premises |
| --- | --- | --- | --- |
| Web and gRPC ingress | Local listeners | Application Load Balancer | Envoy Gateway or HAProxy |
| Triggers, grants, and outcomes | SQLite | RDS PostgreSQL Multi-AZ | PostgreSQL with Patroni or CloudNativePG |
| Wake-ups and workflow supervision | Periodic reconciliation | SQS, Lambda, or Step Functions | NATS JetStream or Temporal |
| Evaluation and realization | Local `iets` and Nix | EC2 worker pools | VM pools or Kubernetes Jobs |

The [Verso Blueprint](./docs/manual/HydraDocs.lean) records the semantics, proofs, adapter status, and open obligations. See [Deployment and failover](./docs/manual/HydraDocs/Deployment.lean) for the guarantees each deployment needs and the scenarios tested so far.

## Run the web UI

On Linux with flakes and a running Nix daemon, try the [local example](./examples/local/README.md) from the checkout.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra -- ./examples/local/deployment.json
```

Open [local/hello](http://127.0.0.1:3000/jobset/local/hello), choose **Evaluate jobset**, then refresh to see the output. The example keeps run status in memory. The [deployment guide](./docs/manual/HydraDocs/Deployment.lean) covers `nix run .#hydra-web -- ./jobsets.json`, supervised scheduling with durable grants, remote evaluators and standalone workers.

[Compare Iets and `nix-eval-jobs` locally](./examples/evaluator-comparison/README.md) by checking whether both runs report the same output path for the greeting job.

## Develop

Follow [AGENTS.md](./AGENTS.md) for the pinned Lean environment, declaration search, and checks. Start at [Hydra.lean](./lean/Hydra.lean) for the Lean modules. Run `nix build .#hydra-design-manual` for the HTML manual and see [Verification](./docs/manual/HydraDocs/Verification.lean) for NixOS integration fixtures.

The [upstream Hydra manual](https://nixos.org/hydra/manual/) and [JSON API schema](./hydra-api.yaml) describe the original implementation.

Hydra is licensed under [GPL-3.0](./COPYING). Icons are provided by [EmojiOne](http://emojione.com).
