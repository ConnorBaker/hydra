# Contributing to Hydra

## Find the relevant design

Start with the [Blueprint](./docs/manual/HydraDocs.lean) for current interfaces, proofs and open questions.
Follow the [review process](./docs/manual/HydraDocs/Review.lean) when changing a component and [AGENTS.md](./AGENTS.md) for the pinned Lean tools and checks.

## Historical background

The [architecture study](./docs/history/hydra-architecture.md) describes upstream Hydra at revision `2485b9e7`.
The [V2 notes](./docs/history/hydra-v2-notes.md) explain the [second design prototype](./docs/history/HydraV2.lean).
The prototype is outside the Lake build and fails to compile with the current pinned toolchain.

## Formatting Markdown

Use [semantic line breaks](https://sembr.org/) in all Markdown files.
Start each sentence or independent clause on its own line so reviewers can see what changed without reflowing the paragraph.
