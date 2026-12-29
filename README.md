# Hydra

Hydra is a continuous integration service for Nix projects.
This branch specifies what callers can observe when they request a job, a build or a published result.
A Lean control plane connects the Perl web UI to evaluators, schedulers and Nix workers.
Evaluation and builds can run remotely and overlap.

## Specification

The [Verso Blueprint](./docs/manual/HydraDocs.lean) links each responsibility to its [denotational design](./docs/manual/HydraDocs/Design.lean), [semantics](./docs/manual/HydraDocs/Semantics.lean), [interfaces](./docs/manual/HydraDocs/Interfaces.lean), [protocols](./docs/manual/HydraDocs/Protocols.lean) and [implementations](./docs/manual/HydraDocs/Implementation.lean).
Lean checks selected choreographies, session types and refinement laws.
The [conformance record](./docs/manual/HydraDocs/Roadmap.lean) distinguishes those results from [integration tests](./docs/manual/HydraDocs/Verification.lean) and open obligations.
The completion checklist in the [Verso roadmap](./docs/manual/HydraDocs/Roadmap.lean) tracks the remaining claims, implementation, deployment, and verification work in one place.

Read the [published Blueprint](https://connorbaker.github.io/hydra/) or build it with `nix build .#hydra-design-manual` from the repository root.
From the [Lean shell](./AGENTS.md), run `python3 -m http.server --bind 127.0.0.1 --directory result 8000` and open [the specification](http://127.0.0.1:8000/).

## Goals

```nix
{
  services.hydra = {
    enable = true;
    settings = {
      base_uri = "http://localhost:3000";
      notification_sender = "hydra@localhost";
      use-substitutes = true;
    };
  };
}
```

- Compare evaluators on identical inputs and start eligible builds from early reports.
- Change placement, storage or delivery while preserving the caller's contract. Use the same contracts to guide changes in upstream Rust.
- Support local SQLite deployments on NixOS and other Nix platforms, and replicas that can recover work without a designated head node. Include a self-hosted HA deployment using NixOS services on bare metal.

The current adapters include reference and HiGHS planners, telemetry and forecasting tools, Nix artifact transfer and Protobuf/gRPC for selected remote calls.

The table shows candidate deployments. Cloud and on-premises combinations still require integration and conformance checks.

| Responsibility | Local | AWS | On-premises Kubernetes | Bare-metal NixOS |
| --- | --- | --- | --- | --- |
| Web and gRPC ingress | Local listeners | Application Load Balancer | Envoy Gateway | Redundant HAProxy listeners and a stable address |
| Triggers, grants, and outcomes | SQLite | RDS PostgreSQL Multi-AZ | PostgreSQL with CloudNativePG | Self-hosted replicated PostgreSQL |
| Wake-ups and workflow supervision | Periodic reconciliation | SQS, Lambda, or Step Functions | NATS JetStream or Temporal | systemd services and durable reconciliation |
| Evaluation and realization | Local `iets` and Nix | EC2 worker pools | Warm Kubernetes workers | NixOS evaluator and worker services |

## Run the web UI

On `x86_64-linux` or `aarch64-linux` with flakes enabled and a running Nix daemon, run the [local example](./examples/local/README.md) as a regular user from the checkout root.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-local-direct -- ./examples/local/deployment.json
```

1. Open [Projects](http://127.0.0.1:3000/), select **local** and [hello](http://127.0.0.1:3000/jobset/local/hello), then choose **Evaluate jobset**.
2. Refresh until the run and the `greeting` build both show `succeeded`.
3. On **Builds**, choose **out** for `greeting` and inspect **Build steps**. A cached result can have no recorded steps.
4. Read `greeting.txt` in the output directory shown on the page.
   Expect `Hello from Hydra!`.

Press Ctrl+C to stop Hydra.
This example uses the local daemon directly. **Evaluation history** lasts until the gateway restarts.
Use `nix run .#hydra-local-web -- ./examples/local/deployment.json` for the same job through the general gateway, which can also connect to separately run services.
The dot selects this checkout. A bare `nix run hydra` uses the flake registry and can select upstream Hydra.
Use `nix run . -- ./deployment.json` (equivalent to `nix run .#hydra -- ./deployment.json`) for deployments that also start an evaluator service, worker, planner or scheduler.

To run the same job with SQLite, a scheduler, a HiGHS planner and separate evaluator and worker services, use the [scheduled example](./examples/local-scheduled/README.md).

```sh
nix run .#hydra -- ./examples/local-scheduled/deployment.json
```

Open [local/hello on port 3011](http://127.0.0.1:3011/jobset/local/hello). The scheduler limits evaluation and builds to one slot each. Its logs show placement proposals, admission decisions and slot charges.

On x86-64 Linux, use `nix run .#hydra-nixpkgs-release` to [schedule seven packages from each of two pinned Nixpkgs revisions](./examples/nixpkgs-release/README.md).

[Run on two machines](./examples/two-hosts/README.md) to keep the UI and scheduler on one host and evaluate and build on the other.
For a two-jobset PostgreSQL installation, use the [grouped deployment interface](deploy/grouped/README.md) for initialization and recovery, NixOS service roles, container archives and checked Helm 4 releases.
The [NixOS fleet example](./examples/nixos-fleet/README.md) manages the same roles with systemd and verifies provisioning and restart in two VMs.
The [bare-metal NixOS examples](./examples/nixos-ha/README.md) cover registry ingress replacement and operator-fenced PostgreSQL promotion, plus a [browser failover fixture](./examples/nixos-ha/browser/README.md) with a fixed control plane.
The [managed-cloud example](./examples/managed-cloud/README.md) supplies NixOS roles for a fixed PostgreSQL writer and a private jobset API.
The [Verso roadmap](./docs/manual/HydraDocs/Roadmap.lean) tracks full deployment acceptance.
[Compare Iets and `nix-eval-jobs`](./examples/evaluator-comparison/README.md) on the same input, or [submit a configured build over local gRPC](./examples/headless/README.md#grpc-submission).
The [operator guide](./docs/manual/HydraDocs/Deployment.lean) covers durable grants and remote execution.

## Build one component

[Lean libraries](./packages/) and [services](./services/) keep their Lake requirements and Nix recipes beside their sources. A service’s `package.nix` also defines its runtime wrapper where needed. [Shared Lean build rules](./packaging/lean/default.nix) select imports and link each program. The [local launcher](./deploy/local/package.nix) composes the services selected in a deployment. Rust applications under `subprojects/` share a Cargo lock file and have local Nix recipes.

Packages are grouped by responsibility across six planes (`foundation`, `substrates`, `storage`, `compute`, `control`, and `gateways`). For example, [Placement](./packages/compute/placement/) includes independent builds for the API, session types and gRPC adapter, and [Notifications](./packages/storage/notifications/) separates its core from its SQLite, PostgreSQL, and JSON adapters.

- `nix build .#hydra-scheduler` provides `result/bin/hydra-scheduler` with SQLite configured.
- `nix build .#hydra-scheduler-unwrapped` builds the native executable.
- `nix build .#hydra-lean-placement-interface` gives Lean clients the planning types and their imports.

See the [package map and client checks](./docs/manual/HydraDocs/Verification.lean).
To build the launcher used by `nix run .` and `nix run .#hydra`, use `nix build .#hydra-local`.
`nix build .#hydra` builds the original web app and administration tools and `nix build .` builds the test suite.

## Kubernetes examples

Run `nix build .#hydra-helm-examples` to inspect the rendered manifests in `result/` without a cluster.
The [Helm guide](./deploy/helm/hydra/README.md#example-setups) pairs each setup with prerequisites and tests.

- For the browser setup, pair the [fixed backend](./deploy/helm/hydra/examples/backend.yaml) with the [web gateways](./deploy/helm/hydra/examples/web.yaml).
  Provision Envoy Gateway and CloudNativePG separately.
- For a [reusable worker pool](./deploy/helm/hydra/examples/workers.yaml), start with one warm worker and one standby at zero replicas.
  An external scaler can wake the standby on a grant or under CPU pressure.

## Develop

See [AGENTS.md](./AGENTS.md) for the pinned Lean environment and checks. Individual library targets live under `packages/` and are checked together via [LeanImports.lean](./packaging/LeanImports.lean).
The [upstream Hydra manual](https://nixos.org/hydra/manual/) and [JSON API schema](./hydra-api.yaml) describe the original implementation.

Then, you can run the Perl tests and perlcritic together with:

```
$ nix develop
$ meson test -C build
```

You can run a single Perl test, given relative to `subprojects/hydra-tests`, with:

```
$ nix develop
$ cd build
$ meson test --test-args=Hydra/Event.t hydra-tests:testsuite
```

And run just perlcritic with:

```
$ nix develop
$ cd build
$ meson test run-perl-linters:perlcritic
```

And run the Rust tests with:

```
$ nix develop
$ cargo test
```

### JSON API

You can also interface with Hydra through a JSON API.
The API is defined in [hydra-api.yaml](./hydra-api.yaml) and you can test and explore via the [swagger editor](https://editor.swagger.io/?url=https://raw.githubusercontent.com/NixOS/hydra/master/hydra-api.yaml)

## Additional Resources

- [Hydra User's Guide](https://nixos.org/hydra/manual/)
- [Hydra on the NixOS Wiki](https://wiki.nixos.org/wiki/Hydra)
- [hydra-cli](https://github.com/nlewo/hydra-cli)
- [Peter Simons - Hydra: Setting up your own build farm (NixOS)](https://www.youtube.com/watch?v=RXV0Y5Bn-QQ)

## License

Hydra is licensed under [GPL-3.0](./COPYING).
Icons are provided by [EmojiOne](http://emojione.com).
