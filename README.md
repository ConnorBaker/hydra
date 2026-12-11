# Hydra

Hydra is a continuous integration service for Nix projects. The Lean control plane evaluates jobsets through pinned `iets` and dispatches eligible outputs to Nix workers while evaluation is still running. The Perl web UI uses Hydra's jobset command and status interfaces.

The design defines caller-visible guarantees independently of backend choices. It supports remote evaluation and realization and specifies what a deployment must preserve when controllers or backends are replaced. The [Verso Blueprint](./docs/manual/HydraDocs.lean) records the semantics, proofs, protocols, implementation boundaries, and open obligations.

## Run the web UI

Create a jobset configuration using the [deployment guide](./docs/manual/HydraDocs/Deployment.lean), then run these commands from the checkout.

```sh
mkdir -p .lake/tmp
export TMPDIR="$PWD/.lake/tmp"
nix run .#hydra-web -- ./jobsets.json
```

Open http://127.0.0.1:3000. The guide covers local and remote evaluators, gRPC stores, and the standalone workers.

## Develop

Follow [AGENTS.md](./AGENTS.md) for the pinned Lean environment, declaration search, and checks. Start at [Hydra.lean](./lean/Hydra.lean) for the Lean modules. Run `nix build .#hydra-design-manual` for the HTML manual and see [Verification](./docs/manual/HydraDocs/Verification.lean) for NixOS integration fixtures.

The [upstream Hydra manual](https://nixos.org/hydra/manual/) and [JSON API schema](./hydra-api.yaml) describe the original implementation.

Hydra is licensed under [GPL-3.0](./COPYING). Icons are provided by [EmojiOne](http://emojione.com).
