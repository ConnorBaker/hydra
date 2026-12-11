# Hydra V2 — semantic coverage and review notes

## Design

- A demand is a monotone finitely witnessed map `Set F → Set A`; `Demand.scottEquiv` gives proof scripts for equivalence with Mathlib's `ScottContinuous` maps on powersets. `supports`, `minimalSupports`, `entails`, `residual` expose the finite evidence semantics. These support alternatives, independent and dependent conjunction, partial satisfaction and reuse, not a sequence of execution commands.
- `deductionOperator` and `referenceClosureOperator` instantiate Mathlib `ClosureOperator`. `Derivable` requires grounded finite inference, not only graph reachability; mutually dependent ungrounded facts cannot justify themselves.
- `Witness` represents correlated input/output bundles; `Interpretation` selects compatible witnesses locally. Execution may extend an interpretation after observing an outcome. Evidence is distinct from trust and current availability. Freshness and reproducibility refer to independent attempts, not logical build counts.
- `CI`, `InputObservation`, `Evaluation`, `Discovery`, `Membership`, `Standing`, `Selection`, `standingGoals` describe evaluation and standing CI interests. Unknown discovery does not mean absent. `Patch` models configuration edits. `Judgment` preserves conflicts. `releases` expresses compatibility, not only single-evaluation grouping.
- `Operation` and `Effect` describe prerequisites and possible outcome bundles. `Plan` describes optimistic finite fulfillment, not a guarantee. `Game`, `Strategy`, `guarantee`, `robust` describe causal control under nondeterministic external responses. Strategies see observation prefixes, not the underlying world. Policies compose by intersection; there is a proof script for existence of legal infinite plays from initial states under safe nonblocking strategies.
- `Frame` distinguishes request identity, cancellation, admission, actual execution outcomes, accepted evidence, terminal occurrences and retention obligations. `hydraGame` separates hidden world history from observable state.
- Availability and temporal retention are separate from computation; execution inputs are protected across decision intervals. Resource usage is a Mathlib measure; shares, charges and fairness are separate policy interpretations. `subscription`, `replay`, and `notificationIntent` separate domain occurrences and delivery.

## Mathlib API references

- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Closure.html — `ClosureOperator`, `ofPred`, `mk'`.
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/ScottContinuity.html — `ScottContinuous`, `monotone`.
- https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/ScottContinuity/Complete.html — directed sup characterization, `of_map_sSup`, `map_sSup`.
- Other imports used via `import Mathlib`: `Set`, `Finset`, `Monotone`, `OrderHom`, `DirectedOn`, `Relation.ReflTransGen`, `WellFounded`, `ENNReal`, `MeasureTheory.Measure`, real numbers and tactics.

## Verification and remaining work

- Both Lean MCP endpoints returned tunnel-disconnected errors; no Lean executable is available locally. The code and proofs are unverified. No `sorry`, `admit`, or new explicit axioms were inserted. Documentation establishes API availability in the documented version, not the user's installed Mathlib revision.
- No exhaustive Mathlib reuse audit or compiler-driven refactoring has been possible. The mathematical core should ultimately use the standard bundled structures directly where that simplifies the model.
- A complete integration of time-varying planning, relevance/attribution of shared operations, resource occupancy and fair-service guarantees into the Hydra game remains necessary. The optimistic plan algebra is fixed-context; it must not be interpreted as a proof of dynamic scheduling feasibility. Liveness is a specified objective, not a theorem that any concrete scheduler wins the game. The input-protection contract conservatively protects for an entire decision interval. Exact-time availability evidence is deliberately conservative and needs an explicit lease/validity contract to support less restrictive observation policies.
- The prototype models generic authorization, configuration, input selection, CI and delivery but not every concrete Hydra policy (e.g. all jobset input plugins, channel selection rules, retry classifications, build modes, log limits, and permission scopes). Some remain explicit parameters; others need more concrete instantiations. Artifact and computation semantics are delegated to Nix. Retention is a temporal availability obligation, not a promise of permanent historical records.
- Semantic contracts have not been proved to refine or be refined by existing Hydra at the pinned revision. A concrete nontrivial instantiation should show that its obligations are satisfiable and the model is not vacuous. This is specification work, not an executable scheduler.
