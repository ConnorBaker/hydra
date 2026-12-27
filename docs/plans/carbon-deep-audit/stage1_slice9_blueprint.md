# Stage 1 Deep Denotational & Exposure Audit — Slice 9: Blueprint & Manual (`docs/manual/`)

**Auditor:** Stage 1 Slice 9 Subagent
**Scope:** All 59 files in `docs/manual/` (`17,365` LOC, `1.60 MB`) cross-referenced against `laws_exposure_index.txt` (`4,538` public law declarations across `329` law files; `1,617` `NO_BP`; `865` `NO_BP`+`NO_EXT_PKG`) and `reasoning-and-design-guidance.md` (Conal Elliott Rules 1–15).

## Audit Rubric & Chapter Organization

1. **Chapter Group 1 — Root & Core Narrative Chapters (11 files):** `HydraDocs.lean`, `Background.lean`, `Terminology.lean`, `Design.lean`, `Semantics.lean`, `Interfaces.lean`, `Protocols.lean`, `DistributionStudy.lean`, `Guide.lean`, `Review.lean`, `Roadmap.lean`.
2. **Chapter Group 2 — Publishing & Blueprint Infrastructure (`HydraDocs/Publishing/`, 8 files):** `Exchanges.lean`, `Formula.lean`, `FormulaTeX.lean`, `FormulaTests.lean`, `Generator.lean`, `Metadata.lean`, `OpenObligations.lean`, `SourcePages.lean`.
3. **Chapter Group 3 — Diagrams & Session/Choreography Renderers (`HydraDocs/Diagrams/`, 12 files):** `ChoreographyData.lean`, `Flow.lean`, `FlowData.lean`, `Identity.lean`, `JobsetFlow.lean`, `Local.lean`, `RangeData.lean`, `Render.lean`, `Replicated.lean`, `Scheduled.lean`, `SessionData.lean`, `Shared.lean`.
4. **Chapter Group 4 — Implementation Chapter (`HydraDocs/Implementation.lean` + `HydraDocs/Implementation/`, 9 files):** `Implementation.lean`, `Architecture.lean`, `Completion.lean`, `Controllers.lean`, `Evaluation.lean`, `Placement.lean`, `Stores.lean`, `Transports.lean`, `Workers.lean`.
5. **Chapter Group 5 — Verification Chapter (`HydraDocs/Verification.lean` + `HydraDocs/Verification/`, 12 files):** `Verification.lean`, `AcrossHosts.lean`, `Completion.lean`, `Dispatch.lean`, `Evaluation.lean`, `Grpc.lean`, `Injected.lean`, `Jobsets.lean`, `LibraryReuse.lean`, `Registration.lean`, `Releases.lean`, `Replay.lean`.
6. **Chapter Group 6 — Deployment Chapter (`HydraDocs/Deployment.lean` + `HydraDocs/Deployment/`, 7 files):** `Deployment.lean`, `Autoscaling.lean`, `Evaluators.lean`, `Placement.lean`, `Queue.lean`, `Web.lean`, `Workers.lean`.

---

## Chapter Group 1 — Root & Core Narrative Chapters (11 files, `4,356` LOC)

### Files Audited in Full
1. `docs/manual/HydraDocs.lean` (`1–163`, `163` LOC): `0` Blueprint claims, `1` `{flow_chart}`, `{blueprint_graph}`, `{blueprint_summary}`.
2. `docs/manual/HydraDocs/Background.lean` (`1–133`, `133` LOC): `0` Blueprint claims (upstream Rust/Perl Hydra & Nix backend survey).
3. `docs/manual/HydraDocs/Terminology.lean` (`1–77`, `77` LOC): `0` Blueprint claims (`13` `{deftech}` glossary rows).
4. `docs/manual/HydraDocs/Design.lean` (`1–283`, `283` LOC): `3` `:::definition`, `5` `:::theorem`, `20` `{formula}`/`{inlineFormula}`, `1` `{flow_chart}`.
5. `docs/manual/HydraDocs/Semantics.lean` (`1–1003`, `1,003` LOC): `35` `:::definition`, `79` `:::theorem` (`114` claims), `9` `:::proof`, `1` `{flow_chart}`.
6. `docs/manual/HydraDocs/Interfaces.lean` (`1–725`, `725` LOC): `27` `:::definition`, `19` `:::theorem` (`46` claims), `2` `:::proof`.
7. `docs/manual/HydraDocs/Protocols.lean` (`1–1157`, `1,157` LOC): `37` `:::definition`, `62` `:::theorem` (`99` claims), `3` `:::proof`, `15` `{session_fsm}`, `1` `{worker_control_fsm}`, `15` `{choreography_sequence}`, `1` `{session_sequence}`.
8. `docs/manual/HydraDocs/DistributionStudy.lean` (`1–184`, `184` LOC): `0` Blueprint claims (comparative survey of Iets, Gradient, Evix, Evanix, Tribuchet).
9. `docs/manual/HydraDocs/Guide.lean` (`1–36`, `36` LOC): `0` Blueprint claims (operator walkthrough).
10. `docs/manual/HydraDocs/Review.lean` (`1–145`, `145` LOC): `0` Blueprint claims (upstream failure comparison & review checklist).
11. `docs/manual/HydraDocs/Roadmap.lean` (`1–490`, `490` LOC): `1` `:::definition`, `14` `:::theorem` (`15` claims), `4` `:::proof`, `{open_obligations}`.

---

### 1. Incorrectly Exposed Claims / Pins Locking in Bloat (Conal Rules 1–4, 7, 9)

- **Toy documentation fixture leaked into `HydraAuthorityLaws` (`Design.lean:114–116`):**
  - `:::theorem "shared-prerequisites"` pins `Hydra.Demand.Shared.edge_iff`, `Hydra.Demand.Shared.after_compiler`, and `Hydra.Demand.Shared.library_only`.
  - Cross-referencing `laws_exposure_index.txt:1409–1413`, those declarations (plus `inductive Package`) live in `packages/storage/authority/laws/HydraAuthorityLaws/ExecutionAdmission.lean:121–146` (`ext=0`, `NO_EXT_PKG,NO_OTHER_FILE`)! A 5-node toy example (`compiler`, `library`, `A`, `B`, `C`) for a prose diagram does not belong in a production authority-laws package or as a Blueprint theorem; it is an immediate consequence of `Hydra.Demand.residual_bind`.
- **Six-layer Completion Store / State duplication locked in across 15 Blueprint claims (`Semantics.lean:554–610, 792–806` + `Interfaces.lean:457–556`):**
  - `Interfaces.lean` separately pins six concrete store structures: `Hydra.Completion.Store` (`completion-store-interface`, L457), `Hydra.Completion.GuardedStore` (`guarded-completion-store`, L461), `Hydra.Completion.RecoverableStore` + `DispatchDiscovery` (`recoverable-completion-store`, L468), `Hydra.Completion.ReservedStore` (`unit-reserved-completion-store`, L479), and `Hydra.Completion.EvidenceStore` + `ReservedEvidenceStore` (`evidenced-completion-store`, L535).
  - `Semantics.lean` mirrors every single layer with separate state types and property-by-property replay theorems: `sequential-completion-history` (L554), `completion-preserves-decisions` (L558), `guarded-completion-history` (L562), `guarded-completion-preserves-decisions` (L566), `grant-receipt` (L585), `grant-receipt-replay` (L589), `evidenced-terminal-history` (L595), `current-dispatch-recovery` (L599), `current-dispatch-keys` (L603), and `atomic-reservation-and-grant` (L802, pinning `ReservedGrant.State` and `ReservedEvidence.State`).
  - **Conal Rule 8 & 9 violation:** Generalize once to a single parameterized completion algebra `Completion.State Assignment Evidence Charge` (with `Unit` / `PUnit` recovering unguarded, unevidenced, and uncharged views via forgetful monoid/state homomorphisms). Collapsing the 6 store records + 6 state models into 1 parameterized model + 1 homomorphism theorem eliminates 12 Blueprint nodes and unlocks collapsing `HydraCompletionApi` and `HydraAuthorityLaws/Execution/Grant*`.
- **Concrete SQLite, PostgreSQL, HTTP, Nix, and Linux cgroup adapter laws leaked into `Semantics.lean` and `Interfaces.lean` (Conal Rule 3 violation — "Keep the story and the implementation apart"):**
  - `Semantics.lean:1–57` imports **18 concrete adapter/system law modules** (`HydraRegistryShardSQLiteLaws.*`, `HydraSystemLaws.Delivery.*`, `HydraSystemLaws.Store.PublicationRefinement`, `HydraSystemLaws.Queue.*`, `HydraSystemLaws.Placement.Pause`, `HydraQueue.NamedEvaluationMaterialization.Successor.Selection`).
  - `distributed-evaluator-refinement` (`Semantics.lean:217`) and `durable-shard-delegation` (`Semantics.lean:237`) pin `HydraRegistryShardSQLiteLaws` (`Hydra.Controller.ShardAuthority.*`) inside the abstract discovery semantics section.
  - `evaluation-replacement-reports` (`Semantics.lean:308`) pins queue controller internals `Hydra.Controller.NamedEvaluationMaterialization.SuccessorSelection.proposed` and `.registered_iff`.
  - `publication-acknowledgment-refinement` (`Semantics.lean:423–485`) pins `NativePublication.publish_exact` and `NamedDelivery.Publication.Subscriber.published`, followed by a **58-line `:::proof` block** discussing PostgreSQL grouped readers, SQLite issuance, and literal HTTP UI strings (`“Current retention verified for this read”`).
  - `retention-release-authority-refinement` (`Semantics.lean:493–550`) pins `Hydra.Controller.ManagedPublication.nix_reclaim_guard` and `multi_history_collection_iff`, followed by a **52-line `:::proof` block** narrating file locks and cache-publisher subprocesses.
  - `request-policy-refinement` (`Semantics.lean:536`) pins `Hydra.Web.Jobsets.NativeAttribution.recovered_completion` (HTTP web gateway attribution!).
  - `release-policy-correspondence` (`Semantics.lean:641–714`) includes a **70-line `:::proof` block** that is not a mathematical proof at all, but an operational log of a two-guest NixOS VM run (`56.59 seconds`, `hello`, `coreutils`, `tarball`, `120-second command timeout`)!
  - `worker-execution-refinement` (`Semantics.lean:863`) pins Linux cgroup watchdog `Hydra.Usage.Pause.Watchdog.Spent.resume` in the abstract worker semantics section.
  - `Interfaces.lean:20, 247` (`report-materialization-runtime`) imports `HydraQueueSQLiteLaws.ReportMaterializationRuntime` and pins SQLite-specific runtime lemmas (`open_run_selected_and_frontier`, `history_drained_replays_all`, `ready_acknowledged_advances`) in the abstract interface specification.
  - `Interfaces.lean:610` (`guarded-outcome-refinement`) pins PostgreSQL-specific `Hydra.Completion.GrantRecovery.postgres_resolve_refines` in the completion interface chapter.
- **Cloned per-RPC `Phase`/`Message` inductives and `{session_fsm}` pins in `Protocols.lean`:**
  - `Protocols.lean` pins **15 `{session_fsm}` diagrams** and **37 `:::definition` session nodes** across **12 cloned unary/request-reply protocol wrappers**:
    - `AuthorityCall` (L181, FSM L490), `AuthorityCall.Dep` (L206), `AsyncAuthorityCall` / `AsyncEvaluationStart` (L401, FSM L413), `RequestReply` / `Placement` (L618, FSM L631), `Placement.Scope` (L635), `JobsetGateway` (L239, FSM L259), `EvaluationStart` (L385, FSM L393), `EvaluationPrelaunch` (L429, FSM L435), `ReservationGrant` (L690, FSM L697), `ExecutorRegistration` (L214), `NamedAuthority` (L923), `JointObservation` (L1127).
  - Every single one of those unary request–reply sessions has the exact same 3- or 4-state finite automaton (`ready → pending → done / failed / cut`), duplicated with custom `Phase` and `Message` inductives solely so `{session_fsm}` can reflect constructor names and `Exchanges.check` can tick off per-package `Hydra.Protocol.*` LTS definitions!
  - `Protocols.lean` also embeds concrete transport/SQLite/gRPC adapter refinement theorems (`jobset-gateway-transport-refinement` L286, `ordered-runtime-retry` L595, `open-report-pass` L599, `open-report-membership` L603, `named-report-visit` L613, `grpc-placement-session-refinement` L675, `completion-session-refinement` L820, `worker-instance-check-exchange` L878, `replay-unacknowledged-delivery` L1068), pulling 11 concrete `*-laws` adapter packages into the protocol specification chapter.

---

### 2. Stale / Duplicated / Misaligned Blueprint Claims

- **Exact duplicate theorem attachment pretending to compose end-to-end service (`Roadmap.lean:227–234`):**
  - `deployed-multi-service-conformance` (L227) pins `lean := "Hydra.Execution.DeployedConformance.end_to_end_conformance, Hydra.Execution.DeployedConformance.surviving_service_fences_and_progresses"`.
  - Four lines later, `replicated-jobset-service` (L231) pins **the exact same two Lean declarations** (`end_to_end_conformance, surviving_service_fences_and_progresses`) while adding `(uses := "deployed-multi-service-conformance, replicated-web-jobset-publication, scheduler-progress, replay-unacknowledged-delivery, trace-equivalence-allows-deadlock")`! The prose admits that web publication, scheduler progress, and delivery replay "remain stated separately", meaning `replicated-jobset-service` adds zero Lean proof content and fabricates Blueprint dependency edges (Conal Rule 10 & Rule 12).
- **Duplicate pin of `Hydra.Controller.HeldService.Admission.first_fit` (`Semantics.lean:972` vs `Semantics.lean:994`):**
  - `maximal-first-fit-dispatch` (L972) pins `Hydra.Controller.HeldService.Admission.first_fit`, and `scheduler-progress` (L994) pins `first_fit` a second time alongside `class_resolution_or_fulfillment` and `Serial.covered`.
- **Duplicate exposure of `Discovery.lookup` case-splits (`Design.lean:127–135` vs `Semantics.lean:169–176`):**
  - All four `iff` projections of `Hydra.Evaluation.Discovery.lookup` (`lookup_present_iff`, `lookup_error_iff`, `lookup_absent_iff`, `lookup_unknown_iff`) are displayed via `{formula}` in `Design.lean:127–135` and then re-pinned across two separate theorem blocks (`absence-requires-coverage` and `absence-requires-coverage-errors`) in `Semantics.lean:169–176`.
- **Duplicate exposure of `Demand`, `Capacity`, `BackendSubstitution`, and `Service` formulas (`Design.lean` vs `Semantics.lean` & `Interfaces.lean`):**
  - `Hydra.Demand.mem_bind`, `Hydra.Demand.residual_apply`, `Hydra.Capacity.withinCapacity_iff`, `Hydra.EvaluationCost.cpuTotal_union_add_inter`, `Hydra.JobsetObservation.allRequired_succeeded_iff`, `Hydra.Joint.run_append`, `Hydra.BackendSubstitution.contract`, and `Hydra.BackendSubstitution.refinesBy_sound_iff` are rendered in full via `{formula}` in `Design.lean` and then restated and re-pinned as separate `:::definition`/`:::theorem` blocks in `Semantics.lean` and `Interfaces.lean`.
- **Duplicate / split publication definitions (`Semantics.lean:392–421` vs `Roadmap.lean:135–158`):**
  - `publication-observation` (`Hydra.Publication.published`), `resolved-store-observation` (`Hydra.StoreObservation.published`), `artifact-publication` (`Hydra.JobPublication.directResults`), and `attributed-job-publication` (`Roadmap.lean:135`, `Hydra.JobPublication.mem_directResults_iff, mem_cited_publication_iff`) restate the same three-witness publication predicate across four types (`Publication`, `StoreObservation`, `AddressedClosure`, `JobPublication`).

---

### 3. Unlocked Collapses in Implementation & `*Laws` Packages

1. **Pruning the 5 intermediate Completion Store/State pins (`Semantics.lean` + `Interfaces.lean`)** unlocks collapsing `Store` / `GuardedStore` / `RecoverableStore` / `ReservedStore` / `EvidenceStore` / `ReservedEvidenceStore` in `HydraCompletionApi` and their parallel state machines in `HydraAuthorityLaws/Execution/{GrantRecovery,GrantAuthorization,ExecutionAuthority}` + `HydraCompletionLaws/Execution/ReservedEvidence` into **one parameterized `CompletionStore` & `Completion.State`** (**est. -900 to -1,300 LOC** across `completion/api` and `authority/laws`).
2. **Pruning the 12 per-RPC cloned `{session_fsm}` / unary session definitions (`Protocols.lean`)** unlocks collapsing `HydraJobsetSession`, `HydraDirectorySession`, `HydraPlacementSession` (unary), `HydraEvaluationSession` (`EvaluationStart`, `EvaluationPrelaunch`, `AsyncEvaluationStart`), `HydraAuthoritySession` (`ReservationGrant`), and `HydraSessions` (`AuthorityCall`, `AuthorityCall.Dep`, `RequestReply`, `AsyncAuthorityCall`, `JointObservation`) into **one parameterized `UnarySession` + `AsyncRetryTransport` in `HydraSessions`** (**est. -1,500 to -2,200 LOC** across `*Session` and `*Laws/Protocol/*`).
3. **Removing `shared-prerequisites` (`Design.lean:114`)** unlocks deleting `Hydra.Demand.Shared` (`Package`, `edge_iff`, `after_compiler`, `library_only`) from `HydraAuthorityLaws/ExecutionAdmission.lean:121–150` (**-35 LOC** of misplaced dead law code).
4. **Unifying the 4 publication/closure predicates (`Availability`, `AddressedClosure`, `Publication`, `StoreObservation`, `JobPublication`)** into one `ClosureOperator` / Galois connection over Mathlib's `ClosureOperator` (`Mathlib.Order.Closure`) unlocks deleting ~350 LOC of bespoke closure/union boilerplate in `HydraStoreApi` and `HydraStoreLaws`.

---

## Chapter Group 2 — Publishing & Blueprint Infrastructure (`HydraDocs/Publishing/`, 8 files, `654` LOC)

### Files Audited in Full
1. `docs/manual/HydraDocs/Publishing/Exchanges.lean` (`1–85`, `85` LOC)
2. `docs/manual/HydraDocs/Publishing/Formula.lean` (`1–54`, `54` LOC)
3. `docs/manual/HydraDocs/Publishing/FormulaTeX.lean` (`1–165`, `165` LOC)
4. `docs/manual/HydraDocs/Publishing/FormulaTests.lean` (`1–28`, `28` LOC)
5. `docs/manual/HydraDocs/Publishing/Generator.lean` (`1–81`, `81` LOC)
6. `docs/manual/HydraDocs/Publishing/Metadata.lean` (`1–52`, `52` LOC)
7. `docs/manual/HydraDocs/Publishing/OpenObligations.lean` (`1–38`, `38` LOC)
8. `docs/manual/HydraDocs/Publishing/SourcePages.lean` (`1–151`, `151` LOC)

---

### 1. Structural Infrastructure Findings Locking in Codebase-Wide Bloat

- **`Exchanges.check` (`Publishing/Exchanges.lean:55–83`) mechanically forces Blueprint bloat for every `Hydra.Protocol.*` LTS or Choreography:**
  - `producers` (L55–72) scans every public `def`/`opaque` in the manual's import closure under `Hydra.Protocol` whose return type head reduces to `Cslib.LTS` or `Cslib.Languages.Mech.Choreography`.
  - `check` (L76–83) **fails the manual build** (`Missing Blueprint declaration link for protocol {name}`) if *any* such declaration lacks a direct Blueprint `lean :=` pin!
  - **Consequence:** Every auxiliary transport LTS, specialized projection, or counterexample transition system in `Hydra.Protocol.*` (`AuthorityCall.Dep.*`, `AsyncAuthorityCall.transport`, `PagedReportDelivery.{inbox,transport}`, `Placement.Scope.caller`, `NamedAuthority.network`, `WorkerControl.Managed.Stale.session`, `Progress.exchange`) had to be promoted to a dedicated `:::definition` claim in `Protocols.lean` just to appease `Exchanges.check`! Worse, `Exchanges.lean:1–49` manually duplicates 48 protocol/law imports from `Protocols.lean`.
  - **Fix:** Replace the namespace-wide `(`Hydra.Protocol).isPrefixOf` mandate with either an explicit `@[blueprint_protocol]` attribute on the canonical parametric protocols or a check on the ~6 core parametric protocol combinators, allowing specialized instantiations to be plain `abbrev`s or unpinned helpers (-48 duplicate imports in `Exchanges.lean`, -15 lint-appeasement definitions in `Protocols.lean`).
- **`FormulaTeX.lean` (`Publishing/FormulaTeX.lean:59–74, 146–163`) shapes semantic types around a restrictive 165-LOC custom TeX printer (Conal Rule 2 & Rule 7 violation):**
  - `symbol` (L59–74) hardcodes a 37-constant allowlist and rejects all standard Mathlib structures (`ClosureOperator`, `GaloisConnection`, `MonoidHom`, `OrderHom`, `ScottContinuous`, `CompleteLattice`, `Kleisli`).
  - `formulaTeX` (L150–159) **explicitly throws an error** on `Subtype`, `Fin` (`Restricted formula parameter {n} needs its domain`), any dependent parameter (`Dependent formula parameter {n}`), and any typeclass instance other than `[DecidableEq X]`, `[AddCommMonoid X]`, or `[LE X]` on a bare variable!
  - **Consequence:** Any core declaration displayed with `{formula}` in `Design.lean` is **forbidden from using dependent types (`Subtype`, `Fin`), Mathlib bundled homomorphisms (`MonoidHom`, `ClosureOperator`, `OrderHom`), or rich typeclasses**! The documentation tool is literally dictating weaker, unbundled types in `HydraSemantics`, `HydraFoundation`, and `HydraCompletionApi` ("the instrument shaping the model", Rule 2).
  - **Fix:** Either extend `FormulaTeX.lean` to render subtypes (`\{x : T \mid P(x)\}`), `Fin n`, bundled morphism coercions (`DFunLike.coe`), and standard Mathlib algebraic typeclasses, or render signatures via Lean's pretty-printer / Verso code links so `HydraSemantics` can use Mathlib's `ClosureOperator`, `GaloisConnection`, and `MonoidHom` directly.
- **`OpenObligations.lean` (`Publishing/OpenObligations.lean:10–15`):**
  - `openLabels` scans for nodes tagged `"open-obligation"`. We must verify in `Implementation/` and `Verification/` whether remaining correspondence gaps use `"open-obligation"` tags honestly or whether prose caveats ("remains open", "deployment must establish...") were moved out of tags into prose so `{open_obligations}` appears empty while real correspondence obligations remain open in prose (Conal Rule 12!). Note that across `Semantics.lean`, `Interfaces.lean`, `Protocols.lean`, and `Roadmap.lean`, **zero** claims carry `(tag := "open-obligation")` even though `Protocols.lean:488` explicitly writes *"Asynchronous delivery, durable settlement and replacement authority remain open"* and `Protocols.lean:908` writes *"The open `controller-worker-trace-refinement` native correspondence must tie..."*!

---

## Chapter Group 3 — Diagrams & Session/Choreography Renderers (`HydraDocs/Diagrams/`, 12 files, `1,326` LOC)

### Files Audited in Full
1. `docs/manual/HydraDocs/Diagrams/ChoreographyData.lean` (`1–288`, `288` LOC)
2. `docs/manual/HydraDocs/Diagrams/Flow.lean` (`1–188`, `188` LOC)
3. `docs/manual/HydraDocs/Diagrams/FlowData.lean` (`1–68`, `68` LOC)
4. `docs/manual/HydraDocs/Diagrams/Identity.lean` (`1–78`, `78` LOC)
5. `docs/manual/HydraDocs/Diagrams/JobsetFlow.lean` (`1–41`, `41` LOC)
6. `docs/manual/HydraDocs/Diagrams/Local.lean` (`1–41`, `41` LOC)
7. `docs/manual/HydraDocs/Diagrams/RangeData.lean` (`1–52`, `52` LOC)
8. `docs/manual/HydraDocs/Diagrams/Render.lean` (`1–319`, `319` LOC)
9. `docs/manual/HydraDocs/Diagrams/Replicated.lean` (`1–59`, `59` LOC)
10. `docs/manual/HydraDocs/Diagrams/Scheduled.lean` (`1–95`, `95` LOC)
11. `docs/manual/HydraDocs/Diagrams/SessionData.lean` (`1–60`, `60` LOC)
12. `docs/manual/HydraDocs/Diagrams/Shared.lean` (`1–37`, `37` LOC)

*(0 `:::definition` / `:::theorem` blocks; supplies `{flow_chart}`, `{session_fsm}`, `{worker_control_fsm}`, `{choreography_sequence}`, and `{session_sequence}` elaborators and diagram data.)*

---

### 1. Root-Cause Findings: How Diagram Elaborators Lock In Codebase Bloat

- **`SessionDiagramData.extract` (`Diagrams/SessionData.lean:31–58`) + `{session_fsm}` (`Diagrams/Render.lean:193–202`) is the mechanical driver of cloned `*Session` GADT packages:**
  - `SessionData.extract` calls `getConstInfoInduct phase` and `getConstInfoInduct message` (L32–33), throws an error unless `phase` is an unindexed concrete `inductive` and `message` is a 2- or 3-index concrete GADT `inductive` (L34–35), and `Render.lean:31–33, 199–201` uses the **raw Lean constructor names** of `Phase` and `Message` as the rendered SVG state and edge labels!
  - Furthermore, because `extract` erases guards and turns any polymorphic `source == target` FVar constructor into a self-loop on *every* state (`SessionData.lean:52–53`), it could not even render `WorkerControl.Step`, forcing a bespoke 74-LOC `{worker_control_fsm}` command in `Render.lean:204–277`.
  - **Contrast within the same directory:** `ChoreographyDiagramData.lean:88–186` (`requestReply`) already renders **9 different sequence diagrams** (`receiptHandoff`, `namedDelivery`, `jointObservation`, `prelaunch`, `placement`, `executorRegistration`, `namedAuthority`, `baselinePoll`, `registry`) from **a single shared parametric choreography** (`Hydra.Protocol.AuthorityCall.exchange`) by passing display labels!
  - **Unlocked collapse:** Refactor `{session_fsm}` to accept a value-level finite transition table (or a parameterized `IndexedSession` with explicit state/edge label functions, unifying `{session_fsm}` and `{worker_control_fsm}` into one value-level renderer). Combined with relaxing `Exchanges.check`, this eliminates the need for 12 cloned `inductive Phase` / `inductive Message` GADT modules across `Hydra*Session`.
- **Silent, discarded compile-time declaration pins in `FlowData.lean` and `Scheduled.lean`:**
  - `Diagrams/FlowData.lean:45–60`: `private def entry : Contribution → Role × Role × String × Lean.Name` pins 10 Lean declarations (including `Hydra.Completion.GrantRecovery.State.pending_dispatch_candidate_iff`, which per `laws_exposure_index.txt:1656` has `ext=0`, `NO_EXT_PKG,NO_OTHER_FILE` — `FlowData.lean` is its *only* external reference in the entire repository!), and then lines 58–60 (`source`, `target`, `contribution`) **project `.1`, `.2.1`, `.2.2.1` and silently discard `.2.2.2` (`Lean.Name`)** without rendering or linking it anywhere!
  - `Diagrams/Scheduled.lean:2–13, 49–87`: Imports **12 concrete implementation and adapter-law modules** (`HydraWebLocal.Http`, `HydraWeb.Jobsets.Remote`, `HydraNixExecution.NamedAuthority`, `HydraWorkerRpc.NamedAuthority.Grpc`, `HydraWorkerRpcLaws.NamedAuthority.Resolve`, `HydraAdmissionRpc.RemoteEvaluationWork.Grpc`, `HydraQueueSQLite.DurableQueue`, `HydraWorkerRpc.WorkerDispatch.Grpc`, `HydraEvaluationSQLite.Journal`, `HydraWorkerRpcLaws.WorkerDispatch.Grpc`, `HydraNixExecutionLaws.Authority.Protocol.NamedAuthority.Staging`, `HydraWebGatewayLaws.Jobsets.Remote`) solely to populate the 4th tuple component of `def wiring`, and then `diagram` (L85: `let (source, target, route, _) := wiring call`) **throws away `_`!** Those 12 concrete adapter imports and 15 implementation constant pins (`openDirectNamedSQLite`, `openRegistration`, `openProtected`, `viaGrpc`, etc.) produce zero HTML/TeX output while coupling `HydraDocs` directly to concrete SQLite/gRPC internals.
- **`import all` encapsulation bypass (`Diagrams/ChoreographyData.lean:5`):**
  - `ChoreographyData.lean:5` uses `import all HydraDeliveryApi.NamedDelivery.Core` (bypassing `private` visibility on the pure `Init`-only client probe module) just to replay `deliveryTrace` (L111–127) for a 4-arrow diagram.
- **Misplaced toy model dependency (`Diagrams/Shared.lean:1`):**
  - Imports `HydraAuthorityLaws.ExecutionAdmission` only for `open Hydra.Demand.Shared` (`Compiler`, `Library`, `Package A/B/C`). Moving those 10 lines of diagram node/edge data locally into `Diagrams/Shared.lean` (matching `Identity.lean`, `Local.lean`, `Replicated.lean`) decouples `HydraAuthorityLaws` from manual-only toy fixtures.

---

## Chapter Group 4 — Implementation Chapter (`HydraDocs/Implementation.lean` + `HydraDocs/Implementation/`, 9 files, `2,133` LOC)

### Files Audited in Full
1. `docs/manual/HydraDocs/Implementation.lean` (`1–88`, `88` LOC): `0` claims (summary table + `8` `{include}`s).
2. `docs/manual/HydraDocs/Implementation/Architecture.lean` (`1–160`, `160` LOC): `0` claims, `3` `{flow_chart}` (`Local`, `Scheduled`, `Replicated`).
3. `docs/manual/HydraDocs/Implementation/Completion.lean` (`1–131`, `131` LOC): `3` `:::definition`, `3` `:::theorem` (`6` claims), `2` `:::proof`.
4. `docs/manual/HydraDocs/Implementation/Controllers.lean` (`1–336`, `336` LOC): `9` `:::definition`, `16` `:::theorem` (`25` claims).
5. `docs/manual/HydraDocs/Implementation/Evaluation.lean` (`1–330`, `330` LOC): `7` `:::definition`, `17` `:::theorem` (`24` claims), `1` `:::proof`.
6. `docs/manual/HydraDocs/Implementation/Placement.lean` (`1–246`, `246` LOC): `4` `:::definition`, `9` `:::theorem` (`13` claims).
7. `docs/manual/HydraDocs/Implementation/Stores.lean` (`1–189`, `189` LOC): `3` `:::definition`, `7` `:::theorem` (`10` claims), `1` `:::proof`.
8. `docs/manual/HydraDocs/Implementation/Transports.lean` (`1–91`, `91` LOC): `1` `:::definition`, `2` `:::theorem` (`3` claims).
9. `docs/manual/HydraDocs/Implementation/Workers.lean` (`1–362`, `362` LOC): `8` `:::definition`, `25` `:::theorem` (`33` claims), `1` `:::proof`.

*(Chapter Group 4 Subtotal: `35` `:::definition`, `79` `:::theorem` = `114` claims, `5` `:::proof`, `3` `{flow_chart}`.)*

---

### 1. Incorrectly Exposed Claims / Pins Locking in Bloat (Conal Rules 1–4, 8, 9)

- **Misnamed, misplaced standalone `Batch*.lean` law islands (`Implementation/Workers.lean:334–337`):**
  - `:::theorem "batched-sql-equivalence" (parent := "warm-pool-implementation")` pins `Hydra.Evaluator.Journal.Batch.appendBatch_eq_appendSeq`, `Hydra.Realization.Registration.Batch.ensureBatch_append`, and `Hydra.Controller.Notifications.Batch.recordBatch_append`.
  - Its own body text admits: *"These theorems prove abstract list-append homomorphism laws, not SQL adapter execution"*! Yet its Blueprint label claims `batched-sql-equivalence`, it is parented under `"warm-pool-implementation"` at the end of `Workers.lean`, and cross-referencing `laws_exposure_index.txt` (`48–54`, `839–847`, `1875–1878`) shows that **three entire law files** (`HydraEvaluationLaws/BatchAppend.lean`, `HydraRegistryLaws/BatchEnsure.lean`, `HydraNotificationsLaws/Batch.lean`) have `ext=0` (`NO_EXT_PKG,NO_OTHER_FILE`) on almost every declaration and exist *solely* to feed this single misnamed Blueprint node! Furthermore, `List.foldl_append` in `Init`/`Batteries` makes list-append decomposition of `foldl`/`StateM` automatic.
- **Grab-bag conjunctive Blueprint node stapling unrelated subsystems together (`Implementation/Workers.lean:352–355`):**
  - `:::theorem "host-group-registration-and-iets-determinism" (parent := "warm-pool-implementation")` bundles `PostgresHostGroup.reopen_admits_verified_worker` + `unconfirmed_live_never_reopens` (PostgreSQL warm-pool host-group gates) together with `Hydra.Evaluator.IetsStats.canonicalizeReportJson_ignores_stats` (Iets JSON `stats` field stripping from `HydraEvaluationLaws/IetsStats.lean:73`, `ext=0`)!
  - Cross-referencing `laws_exposure_index.txt:486–503`, `PostgresHostGroup.lean` simultaneously has **14 `NO_BP,NO_EXT_PKG,NO_OTHER_FILE` declarations** (`LegacyRecoveryRow`, `PrejoinIncidentRow`, `evalPrejoinReplayGuard`, `activateGroupMemberCore_refines`, etc.) completely unreferenced anywhere else.
- **Parallel SQLite / PostgreSQL / Singleton / Grouped / Direct / Managed adapter claim explosion instead of parameterized adapter refinement:**
  - **Report materialization & admission** is split across `sqlite-report-admission` (`Evaluation.lean:321`), `postgres-first-report-admission` (`Workers.lean:162`), `managed-warm-selection-recovery` (`Controllers.lean:172`), `postgres-evaluation-turnover` (`Evaluation.lean:297`), `report-materialization-runtime` (`Interfaces.lean:247`), `ordered-runtime-retry` (`Protocols.lean:595`), `open-report-pass` (`Protocols.lean:599`), `open-report-membership` (`Protocols.lean:603`), and `named-report-visit` (`Protocols.lean:613`) — **9 overlapping Blueprint theorems across 4 files** locking in separate SQLite, PostgreSQL, singleton, and `AnyGroup` (`GroupAssociated`, `GroupAssociatedFetched`, `AnyGroupAssociated`, `RepairedGroup` in `laws_exposure_index.txt:395–420`) proof trees!
  - **Gateway realization & publication** is split across `jobset-web-gateway` (`Controllers.lean:126`), `web-named-queue` (`Controllers.lean:241`), `managed-warm-scheduled-gateway` (`Controllers.lean:164`), `web-native-worker-realization` (`Controllers.lean:273`), `managed-warm-scheduled-publication` (`Controllers.lean:180`), `native-http-historical-publication` (`Controllers.lean:281`), `scheduled-evaluator-selection` (`Controllers.lean:249`), and `scheduled-successor-evaluation` (`Controllers.lean:257`) — **8 separate gateway claims** locking in parallel `Direct` / `Shared` / `Reserved` / `NamedQueue` / `ManagedWarm` / `ManagedGroup` gateway codepaths instead of one parameterized `Jobset.Service` backed by composable `Evaluator`, `Completion`, and `Publication` interfaces.
  - **Build ingress, trigger registry, evaluation RPC, placement RPC, worker RPC** each re-prove unary gRPC transport framing & replay separately: `build-ingress-native-handle-refinement` + `build-ingress-transport-refinement` (`Controllers.lean:324, 328`), `native-trigger-registry-refinement` + `native-registration-transfer` (`Controllers.lean:207, 223`), `managed-start-recovery` + `evaluation-start-transport-refinement` + `grpc-evaluation-large-record-transport` (`Evaluation.lean:169, 179, 206`), `placement-upload-page-origins` + `grpc-placement-session-refinement` (`Placement.lean:139`, `Protocols.lean:675`), `unary-reply-observation` + `grpc-method-lookup` (`Transports.lean:65, 71`), `worker-cache-start` + `worker-native-completion` + `worker-retirement-calls` + `controller-worker-trace-refinement` (`Workers.lean:234, 246, 250, 254`). Each of those pins concrete per-service `Paired` / `Observation` / `Delivered` wrappers rather than instantiating ONE generic `TypedUnaryRpc` transport homomorphism (`HydraTransportLaws/Grpc/Unary.lean:511`, which is currently `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`, `ext=0`!).
- **Wire-serialization helper pinned as a standalone Blueprint theorem (`Implementation/Workers.lean:285–288`):**
  - `worker-termination-evidence` pins `TerminationEvidence.parse_render`, `parseFor_boundActor`, `parse_rejects_nonTermination` (`HydraWorkerLaws/TerminationEvidence.lean`, `ext=0`), exposing string roundtrip trivia (`parse_render`, `render_injective`) as a top-level architectural Blueprint theorem.

---

### 2. Stale / Duplicated / Misaligned Blueprint Claims & Half-Merged Prose Scars

- **Triple pin of `Delegation.Joint.protected_recovery` across two chapters:**
  1. `Semantics.lean:237` (`durable-shard-delegation`)
  2. `Implementation/Evaluation.lean:226` (`durable-shard-runtime-refinement`)
  3. `Implementation/Evaluation.lean:243` (`web-shard-runtime-refinement`)
- **Adjacent duplicate pins in `Implementation/Stores.lean:74 vs 91`:**
  - `nix-static-terminal` (L74) pins `Bundle.accepted_output_iff, Hydra.Agent.NixInvocation.realized, Hydra.Agent.NixExecutionBoundary.NamedDemand.completed`.
  - `nix-realization-refinement` (L91) re-pins `Hydra.Agent.NixInvocation.realized` and `Hydra.Agent.NixExecutionBoundary.NamedDemand.completed` (2 of 3 pins identical, 17 lines apart!).
- **Adjacent duplicate pins in `Implementation/Evaluation.lean:288, 297 vs 308`:**
  - `managed-evaluator-execution-boundary` (L308) re-pins `Hydra.Evaluator.ManagedIets.Detached.Authority.two_owners` (already pinned on `managed-replacement-settlement` at L288) AND `Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.transferred` (already pinned on `postgres-evaluation-turnover` at L297)!
- **16 empty `##` markdown headings with zero body text left behind from an incomplete claim-consolidation pass:**
  - `Implementation/Placement.lean:77–79` (`## Snapshot planning service`, `## When may advice change a plan?`, `## Choosing and checking a planner`), `L136–137` (`## Recovering an interrupted upload`, `## Validating inputs and finishing the upload`), `L173–176` (`## Projecting historical demand`, `## Aligning partial recordings`, `## What can recorded CPU usage establish?`, `## Checking live readings and historical forecasts`), `L224–227` (`## Comparing individual offers`, `## What does a worker measure?`, `## Counting shared inputs once per store`, `## Relating an estimate to staging`).
  - `Implementation/Stores.lean:113–115` (`## What does the destination check establish?`, `## Estimating and staging build inputs`, `## Transferring selected outputs`).
- **~75 dead Blueprint claim slugs left inline as raw backticked identifiers + bloating top-of-file imports:**
  - `Controllers.lean:245–249, 265, 276–278, 300–304` and `Workers.lean:152–194, 211–227, 295–318` contain ~75 parenthetical backticked strings like ``(`sqlite-held-first-page`, `sqlite-held-submission`, `sqlite-held-service`, `sqlite-held-roster`, `sqlite-held-pairs`)`` and ``(`warm-pool-history`, `warm-pool-commit-safety`, `warm-pool-zero-commit`, `warm-pool-zero-fence`, `warm-pool-deployment-takeover`)`` — remnants of deleted Blueprint labels!
  - Because the old top-of-file `import` blocks were never pruned when those ~80 micro-claims were collapsed into prose bullets, `Workers.lean:1–82` still carries **82 imports**, `Evaluation.lean:1–66` carries **66 imports**, and `Controllers.lean:1–48` carries **48 imports**, many unused by any `lean :=` attribute!

---

### 3. Exposure Drift Against `laws_exposure_index.txt` & Unlocked Collapses

- **Why `865` `NO_BP`+`NO_EXT_PKG` public declarations sit orphaned in `*-laws`:**
  - When `Implementation/*.lean` collapsed ~80 former micro-theorems into 3-declaration `lean := "A, B, C"` summary blocks (with the remaining old claim names pasted into prose in backticks), the underlying `*-laws` files were **never consolidated**!
  - Concrete examples verified directly in `laws_exposure_index.txt`:
    - `HydraTransportLaws/Grpc/Unary.lean:511`: `structure TypedUnaryRpc` is `NO_BP,NO_EXT_PKG,NO_OTHER_FILE` (`ext=0`) — a generic typed unary RPC spec was written and then left unused while every service (`WorkerRpcLaws`, `RegistryRpcLaws`, `QueueRpcLaws`, `PlacementRpcLaws`, `EvaluationRpcLaws`) kept bespoke `MethodCallback` / `Paired` / `Ran` / `Roundtrip` theorems (~400+ `NO_BP,NO_EXT_PKG` declarations across `*-rpc-laws`!).
    - `HydraTransportLaws/Proto/{ProtoSchema,MessageIso,Strict,WireRoundtrip}.lean`: **60+ public declarations** (`CanonicalCodec.xmap`, `MessageIso.decodeStrict_encode`, etc.) are `NO_BP` (and ~35 `NO_BP,NO_EXT_PKG`) while `WorkerRpcLaws/Grpc/{Roundtrip,FootprintRoundtrip}` and `WorkerRpcLaws/NamedAuthority/Roundtrip` re-prove manual field-by-field roundtrips (`NO_BP,NO_EXT_PKG,NO_OTHER_FILE`).
    - `HydraQueueLaws/GroupEvaluationBudget.lean:76–360`: **ALL 15 public theorems** in the entire file are `NO_BP,NO_EXT_PKG,NO_OTHER_FILE` (`ext=0`) — a 370-LOC law module with zero references in Blueprint or any other package!
    - `HydraElasticitySchedulerPostgresLaws/WarmPool/PostgresHostGroup.lean:100–574`: **14 of 18 public declarations** (`LegacyRecoveryRow`, `evalPrejoinReplayGuard`, `activateGroupMemberCore_refines`, etc.) are `NO_BP,NO_EXT_PKG,NO_OTHER_FILE` (`ext=0`).
    - `HydraCompletionPostgresLaws/Promotion.lean:130–191` & `Store.lean:243–311`: **17 public theorems** (`fenced_rejects_*`, `FenceAttestation.*_eq`, `Position.before_*`) are `NO_BP,NO_EXT_PKG,NO_OTHER_FILE` (`ext=0`).
- **Quantified collapses unlocked by cleaning up `Implementation/*.lean` pins:**
  1. Delete `batched-sql-equivalence` (`Workers.lean:334`) → delete `BatchAppend.lean`, `BatchEnsure.lean`, `NotificationsLaws/Batch.lean` (**-330 LOC**).
  2. Replace per-service gRPC `*-transport-refinement` / `*-native-handle-refinement` pins with one `TypedUnaryRpc` + `MessageIso` conformance theorem in `Transports.lean` → collapse `WorkerRpcLaws`, `QueueRpcLaws`, `RegistryRpcLaws`, `EvaluationRpcLaws`, `PlacementRpcLaws` boilerplate (**est. -2,500 to -3,500 LOC**).
  3. Unify SQLite/PostgreSQL/Singleton/Grouped report-materialization & queue-consumer claims (`Evaluation.lean`, `Workers.lean`, `Controllers.lean`) around the polymorphic `Port` / `Transaction` homomorphism → collapse parallel `SQLiteLaws` / `PostgresLaws` / `Successor` / `AnyGroup` duplicates (**est. -2,000 to -3,000 LOC**).

---

## Chapter Group 5 — Verification Chapter (`HydraDocs/Verification.lean` + `HydraDocs/Verification/`, 12 files, `5,136` LOC)

### Files Audited in Full
1. `docs/manual/HydraDocs/Verification.lean` (`1–795`, `795` LOC): `0` claims.
2. `docs/manual/HydraDocs/Verification/AcrossHosts.lean` (`1–560`, `560` LOC): `0` claims.
3. `docs/manual/HydraDocs/Verification/Completion.lean` (`1–767`, `767` LOC): `0` claims.
4. `docs/manual/HydraDocs/Verification/Dispatch.lean` (`1–1148`, `1,148` LOC): `0` claims.
5. `docs/manual/HydraDocs/Verification/Evaluation.lean` (`1–138`, `138` LOC): `0` claims.
6. `docs/manual/HydraDocs/Verification/Grpc.lean` (`1–21`, `21` LOC): `0` claims.
7. `docs/manual/HydraDocs/Verification/Injected.lean` (`1–255`, `255` LOC): `0` claims.
8. `docs/manual/HydraDocs/Verification/Jobsets.lean` (`1–473`, `473` LOC): `0` claims.
9. `docs/manual/HydraDocs/Verification/LibraryReuse.lean` (`1–257`, `257` LOC): `0` claims.
10. `docs/manual/HydraDocs/Verification/Registration.lean` (`1–44`, `44` LOC): `0` claims.
11. `docs/manual/HydraDocs/Verification/Releases.lean` (`1–512`, `512` LOC): `0` claims.
12. `docs/manual/HydraDocs/Verification/Replay.lean` (`1–166`, `166` LOC): `0` claims.

*(Chapter Group 5 Subtotal: `0` Blueprint claims across `5,136` LOC — nearly 30% of the entire manual!)*

---

### 1. Stale Policy Claims & Self-Imposed Bloat Documented in `Verification/`

- **Stale / false Mathlib & `TreeMap` prohibition in `LibraryReuse.lean:234–240` locking in sorted-array boilerplate:**
  - `LibraryReuse.lean:234–236` asserts: *"As a verified negative boundary, `HydraCompletionApi/ResourceReservation` and `HydraPlacementApi/Snapshot` intentionally keep discrete sorted arrays rather than `Cslib.FinFun`/`Std.HashMap` because `isRuntime = true` packages prohibit `Cslib`, omitted keys (`NULL` / `limit + 1`) differ from `0`, and `HydraPlacementLaws` relies on `[DecidableEq]`."*
  - `LibraryReuse.lean:240` (`Queue B`) repeats: *"kept zero `Mathlib`/`Cslib` imports in runtime `implementations/` and `services/`"*.
  - **Fact check:** First, `Mathlib`, `Batteries`, `Cslib`, and `Std` (`Std.TreeMap`, `Std.DTreeMap`) ARE pinned and prebuilt/linked for runtime packages (`hydra-lib-placement` and `hydra-direct-gateway` already link Mathlib/Batteries in production!). Second, `Std.TreeMap` (in `Std`, needing neither `Cslib` nor `Mathlib`!) provides canonical sorted representation (`Ord`), distinguishes omitted keys (`get? = none` vs `some 0`), supports decidable equality via `toList`, and eliminates manual sortedness/uniqueness/binary-search invariants across `ResourceReservation` and `Snapshot`!
- **Explicit admission that `HydraSystemLaws` pins blocked runtime decoder cleanup (`LibraryReuse.lean:242`):**
  - `Queue D` (`L242`) explicitly records: *"keeping `Baseline.generate`, `RecordingFile`, and `BuildIngress` `getObjValAs?` where `HydraSystemLaws` signatures expose them"*.
  - Re-targeting those three `HydraSystemLaws` refinement theorems to state conformance on decoded domain values (rather than raw `Lean.Json.getObjValAs?` terms) immediately unlocks migrating `Baseline.generate`, `RecordingFile`, and `BuildIngress` onto `HydraFoundation.Config`.
- **Compatibility-alias accumulation rule (`Verification.lean:337–340`):**
  - *"Treat existing imports, declarations, JSON keys, and protobuf names as compatibility boundaries. Add a canonical name when the owning responsibility changes and migrate callers..."*
  - Enforcing non-breaking declaration retention during internal architectural splits directly produced the `865` `NO_BP`+`NO_EXT_PKG` orphaned declarations in `laws_exposure_index.txt`. Allowing breaking cleanups removes the need for compatibility shims.
- **Missed Mathlib/CSLib opportunities *already proved equivalent in standalone probes* (`LibraryReuse.lean:16–198`) but never applied to the codebase:**
  - `LibraryReuse.lean` itself documents checked equivalences that were left as prose notes instead of replacing bespoke code:
    1. `ClosureOperator` + `GaloisConnection` (`L165–170`) for `Hydra.Availability.referenceClosure` and `usable` (currently hand-rolled in `HydraStoreApi` / `HydraStoreLaws`).
    2. `SetRel.image` / `SetRel.core` + `GaloisConnection.compose` (`L77–81`) for `Hydra.BackendSubstitution.contract` and contextual observation (currently hand-rolled in `HydraSemantics.BackendContract` and `HydraAuthorityLaws.Execution.BackendSubstitution`).
    3. `Finset.range n` + `Std.HashMap.nodup_keys` + `Finset.eq_of_subset_of_card_le` (`L131–135`) for `Reports.Complete` in `HydraIngestion.ReportStream`.
    4. `Function.FactorsThrough` + `Setoid.ker` (`L47, 102–104`) for `BackendSubstitution.RefinesBy` (`observation-key-soundness`) and `AuthorityCall.acceptsBy_sound_iff`.
    5. `Cslib.LTS.OmegaExecution` (`L154–156`) for `Hydra.SchedulerProgress.Follows`.
    6. `WithTop Nat` (`L88–90, 191`) for footprint sums (`DerivationFootprint`) and optional `pageCeiling` (`JobsetRunRegistry`).

---

### 2. Massive Narrative / Lab-Notebook Bloat Violating Conal Rule 12 ("Intermediate states are not part of the true image")

- **5,136 LOC of chronological test-run diaries, bug postmortems, and internal sprint changelogs:**
  - **Stale census contradiction:** `LibraryReuse.lean:14` cites `"878 package modules in 108 libraries and 13 service roots"`, contradicting `Verification.lean:251` (`"170 library packages under packages/ and 22 service entry points under services/"`).
  - **Internal sprint/wave tracker embedded in user manual (`LibraryReuse.lean:220–245`):** Tickets `M-01`–`M-16`, `G90`, `Phase 2 Waves 1–3`, `Phase 3 Waves 4–5`, `Queue A`–`Queue E` belong in commit history, not the reference manual.
  - **Module-rename changelog (`Verification.lean:286–298`):** `"HydraElasticity.WarmPool.SQLite moved to HydraElasticitySQLite.WarmPool..."` (6 bullet items of old-to-new module renames).
  - **Debugging diaries & superseded trial logs:**
    - `Completion.lean:388–404`: Four consecutive paragraphs narrating an earlier failed three-guest IPv4/IPv6 test assertion, a local reproduction, a two-guest workaround, a corrected three-guest run (`337.48 seconds`), and a still-pending variant.
    - `Releases.lean:55–345`: Six overlapping dated diary entries (`14 December 2026`, `15 December 2026`, `16 December 2026`) repeating the exact same Nixpkgs `83,739` / `79,331` / `4,408` / `38,515,480` / `8,165,496` counts across `pilot`, `batched`, `matrix`, and `cache-matrix`, plus duplicated prose from `Semantics.lean:645–714` (`:::proof "release-policy-correspondence"`).
    - `Roadmap.lean:330–490` vs `Verification/{Completion,AcrossHosts,Dispatch,Jobsets}.lean`: Over 20 NixOS VM test summaries (`nixos-ha-*`, `kubernetes-managed-warm-*`, `scheduled-jobset-*`) are narrated *twice* — once in `Roadmap.lean` ("Completion checklist" & "Next refinements") and again in `Verification/*.lean`!
  - **Quantified prose consolidation opportunity:** Distilling each verification subpage from chronological diary format into one structured **Fixture × Injected Fault × Checked Invariant × Open Assumptions** table per domain (and deleting sprint/rename changelogs and `Roadmap.lean` duplicates) cuts `Verification/` from `5,136` LOC to **~1,600 LOC (-3,536 LOC)** without losing a single reproduction command, counterexample, or open assumption!

---

## Chapter Group 6 — Deployment Chapter (`HydraDocs/Deployment.lean` + `HydraDocs/Deployment/`, 7 files, `3,920` LOC)

### Files Audited in Full
1. `docs/manual/HydraDocs/Deployment.lean` (`1–543`, `543` LOC): `5` `:::definition`, `12` `:::theorem` (`17` claims), `5` `:::proof`.
2. `docs/manual/HydraDocs/Deployment/Autoscaling.lean` (`1–635`, `635` LOC): `0` claims.
3. `docs/manual/HydraDocs/Deployment/Evaluators.lean` (`1–543`, `543` LOC): `0` `:::definition`, `3` `:::theorem` (`3` claims), `3` `:::proof`.
4. `docs/manual/HydraDocs/Deployment/Placement.lean` (`1–444`, `444` LOC): `0` claims.
5. `docs/manual/HydraDocs/Deployment/Queue.lean` (`1–473`, `473` LOC): `0` claims.
6. `docs/manual/HydraDocs/Deployment/Web.lean` (`1–588`, `588` LOC): `0` claims.
7. `docs/manual/HydraDocs/Deployment/Workers.lean` (`1–694`, `694` LOC): `0` claims.

*(Chapter Group 6 Subtotal: `5` `:::definition`, `15` `:::theorem` = `20` claims, `8` `:::proof`.)*

---

### 1. Incorrectly Exposed Claims / Pins Locking in Bloat (Conal Rules 1–4, 8, 9)

- **Core abstract authority-promotion and destination-fencing semantics buried inside the Operator Runbook (`Deployment.lean:218–239, 440–446`):**
  - `protected-authority-promotion-history` (`Deployment.lean:218`, pinning `Hydra.AuthorityPromotion.State.{served_prefix_of_steps,old_epoch_fenced}` and `terminal_read_survives`), `authority-handoff-history` (`L224`, pinning `Hydra.AuthorityHandoff.State.{refines,cached_route_fenced,authorized_reply_survives}`), `promotion-route-authority` (`L232`, pinning `Hydra.Completion.PromotionRoute.Store`), and `destination-publication-authority` (`L440`, pinning `Hydra.Semantics.FencedCell.Cell.{install,publish}`) are **abstract semantic specifications and store interfaces**, yet they live 200–440 lines inside the Helm/NixOS/AWS operator deployment guide!
  - **Inverted dependency arrow (Conal Rule 3 violation):** `:::definition "promotion-route-authority"` (`Deployment.lean:232`) defines the abstract `Hydra.Completion.PromotionRoute.Store` interface with `(uses := "sqlite-promotion-route-refinement")` — making the abstract interface definition depend backwards on its concrete SQLite adapter refinement theorem in `Implementation/Completion.lean`!
- **13-node authority-promotion / database-failover claim explosion exposing PostgreSQL DDL and lock-statement helpers (`Deployment.lean:218–350` + `Implementation/Completion.lean`):**
  - Rather than stating **one** abstract Epoch-Fenced Prefix Promotion law (an epoch-monotone Kleisli guard over an append-only journal prefix poset) in `Semantics.lean` and **one** parameterized SQL route/gate adapter conformance theorem in `Implementation/Completion.lean`, Blueprint locks in 13 separate claims:
    `protected-authority-promotion-history` (`L218`), `authority-handoff-history` (`L224`), `promotion-route-authority` (`L232`), `fenced-route-refinement` (`L236`), `shared-writer-activation` (`L244`), `shared-writer-deployment-refinement` (`L258`), `partition-promotion-provider-refinement` (`L268`), `cooperative-completion-handoff` (`L278`), `database-failover-refinement` (`L294`), `postgres-routed-transaction` (`L321`), `postgres-route-authority` (`L326`), `postgres-route-provider-refinement` (`L330`), and `postgres-dedicated-gate` (`L342`), alongside `sqlite-promotion-route-refinement` (`Implementation/Completion.lean`).
  - `postgres-routed-transaction` (`L321`) directly pins `Hydra.Completion.Postgres.Gate.admissionStatement` (a SQL statement builder!), `postgres-route-authority` (`L326`) pins `PromotionRoute.Postgres.{openNamed,observeNamed}`, and `postgres-dedicated-gate` (`L342`) pins `Gate.{provisionDedicated,dedicated}` while narrating schema-migration trivia (installing a unique index on a constant over legacy single-row tables).
- **Unintegrated local-rename pointer model wired into the top-level replicated-controller theorem (`Deployment.lean:447–472`):**
  - `mutable-publication-refinement` (`L447`) pins `Hydra.Store.MutablePublication.Change.Occurs.refines` and `Commit.at_rename`, and `replicated-controller-refinement` (`L465`) pins `MutablePublication.Installed.fences` alongside `Hydra.Controller.Replicated.{safety_refinement,progress_under_failover}`.
  - Yet line `461` (`:::proof "mutable-publication-refinement"`) explicitly admits: *"No deployed jobset service uses this pointer. Native publication records a retained reference for a request and generation. Its publication evidence has a separate interpretation."*
  - Pinning `MutablePublication` on `replicated-controller-refinement` keeps an unused local-directory atomic-rename publication subsystem alive while failing to compose the `NativePublication` path that deployed jobset gateways actually run.
- **Three more overlapping SQLite report-visit theorems hidden at the bottom of `Deployment/Evaluators.lean:515–543`:**
  - `named-open-range-recovery` (`L515`, pinning `NamedEvaluationMaterialization.Visit.OpenVisit.calls`, `OpenRun.{history,selected}`), `named-report-checkpoint-membership` (`L525`, pinning `Visit.History.{polled_origin,admitted_origin,saved_iff}`), and `remote-discovery-refinement` (`L535`, pinning `ReportDelivery.State.exact_retention_iff`, `Visit.{checkpoint_delivery_refines,open_dispatch_usable}`) restate the same SQLite paged-report materialization contract already pinned across `Interfaces.lean:247` (`report-materialization-runtime`), `Protocols.lean:580–616` (`report-delivery-refinement`, `ordered-runtime-retry`, `open-report-pass`, `open-report-membership`, `named-report-visit`), `Implementation/Evaluation.lean:321` (`sqlite-report-admission`), `Implementation/Workers.lean:162` (`postgres-first-report-admission`), and `Implementation/Controllers.lean:172` (`managed-warm-selection-recovery`) — **12 overlapping Blueprint theorems across 5 chapters**.

---

### 2. Dead Imports, Duplicated Prose & Deprecated-Flag Changelog Lore (Conal Rule 12)

- **Dead `*Laws` imports in `Deployment.lean` and `Deployment/Evaluators.lean`:**
  - `Deployment.lean:1–2` imports `HydraAuthorityLaws.Execution.BackendSubstitution` and `HydraSystemLaws.Store.PublicationRefinement.Joint`, neither of which is referenced by any `lean :=` attribute in `Deployment.lean`.
  - `Deployment/Evaluators.lean:5` imports `HydraStoreNixLaws.Retention`, which has zero declarations pinned in `Deployment/Evaluators.lean`.
- **Deprecated/removed CLI & schema migration changelogs enshrined in operator reference prose (`Deployment/Autoscaling.lean:560–618`):**
  - Instead of documenting only the clean target system (Conal Rule 12: *"Intermediate states are not part of the true image"*), `Autoscaling.lean` devotes ~120 lines of dense operational lore to removed flags and legacy schema versions: `"replacing the legacy \"managedSuccessorPolling\" mode strings"` (`L560`), `"Pre-registration-v2 bound histories (registration-v1 or managedSuccessorPolling)..."` (`L568–574`), `"both WarmPool.Postgres.Managed.expandRoster and --expand-roster have been removed"` (`L576`), and `"unconditional fencing and the --if-unclaimed flag have been removed... inspect hydra-scheduler-postgres --help: the current binary omits the removed --if-unclaimed flag"` (`L580–590`).
- **Cross-chapter operational prose & fixture duplication:**
  - `Deployment.lean:533–536` and `Deployment/Evaluators.lean:33–36` both explain `--deterministic-reports` and `--stats-file PATH` for `hydra-iets`.
  - `Deployment.lean:365–385` (`managed-cloud-profile`, `0.763 seconds`), `Deployment/Placement.lean:28–38` (`SchedulerPlannerResolution.lean`, `ManagedWarmWorkerService.lean`), and `Deployment/Evaluators.lean:39–41, 452–455` (`evaluator-start`, `remote-jobset-gateway`) duplicate VM test narratives from `Verification/` and `Roadmap.lean`.

---

### 3. Unlocked Collapses & Exposure Drift

1. **Move all formal Blueprint claims out of `Deployment/` (`20 → 0` claims) and collapse the 13 promotion/failover nodes into 1 abstract epoch-fenced prefix law (`Semantics.lean`) + 1 parameterized SQL fenced-authority adapter theorem (`Implementation/Completion.lean`):**
   - Unlocks merging `HydraAuthorityLaws/Execution/{AuthorityPromotion,AuthorityHandoff}`, `HydraCompletionLaws/Promotion*`, `HydraCompletionPostgresLaws/Promotion` (where `17` public lemmas in `Promotion.lean` and `Store.lean` are already orphaned `NO_BP,NO_EXT_PKG` in `laws_exposure_index.txt`), and `HydraSystemLaws/Execution/{DatabaseFailover,Promotion/*}` (**est. -1,100 to -1,600 LOC** across `impl` and `*Laws`).
2. **Fold `Deployment/Evaluators.lean:515–543` (`Visit.{OpenVisit,OpenRun,History}`) into the single paged-report stream homomorphism:**
   - Unlocks collapsing `HydraQueueSQLiteLaws/NamedEvaluationMaterialization/{History,Recovery}` and `HydraSystemLaws/Queue/NamedEvaluationMaterialization/Recovery` (**est. -450 LOC** in addition to the cross-backend report-materialization unification).
3. **Prune or unify `MutablePublication` (`Deployment.lean:447–465`):**
   - Either delete the unused local-rename pointer adapter (`HydraStoreNix/MutablePublication` + `HydraSystemLaws/Store/PublicationRefinement` dead glue) or unify destination fencing directly with `NativePublication` over `FencedCell` (**est. -400 to -650 LOC**).

---

## Cross-Manual Exposure Drift Against `laws_exposure_index.txt`

Cross-referencing all `416` Blueprint claims (`143` `:::definition` + `273` `:::theorem`) across `docs/manual/` against `laws_exposure_index.txt` (`4,538` public declarations across `329` `*-laws` files) explains both halves of the exposure drift (`1,617` `NO_BP` declarations = `35.6%`; `865` `NO_BP`+`NO_EXT_PKG` declarations = `19.1%`):

1. **Half-consolidated `Implementation/` claims left `*-laws` trees unpruned (~320 orphaned `NO_BP,NO_EXT_PKG` decls):**
   - When `Implementation/{Controllers,Workers,Evaluation,Placement,Stores}.lean` collapsed ~80 former micro-claims into 3-pin summary nodes (leaving ~75 raw backticked old slugs like `` `sqlite-held-first-page` `` and `16` empty `##` headings in prose, plus 48–82 unpruned top-of-file imports), the underlying fine-grained helper/wrapper lemmas in `HydraQueueSQLiteLaws`, `HydraElasticityLaws`, `HydraElasticitySchedulerPostgresLaws` (`PostgresHostGroup.lean`: 14/18 orphaned), `HydraCompletionPostgresLaws` (`Promotion.lean` & `Store.lean`: 17 orphaned), and `HydraWebGatewayLaws` were left public and dead.
2. **Generic transport/codec abstractions built in `HydraTransportLaws` were never adopted by Blueprint or service laws (~410 orphaned `NO_BP,NO_EXT_PKG` decls):**
   - `HydraTransportLaws/Grpc/Unary.lean:511` defines `TypedUnaryRpc` (`NO_BP,NO_EXT_PKG,NO_OTHER_FILE`, `ext=0`), and `HydraTransportLaws/Proto/{ProtoSchema,MessageIso,Strict,WireRoundtrip}.lean` defines `60+` generic wire-isomorphism declarations (`NO_BP`). Because Blueprint instead pinned per-service concrete RPC wrappers (`build-ingress-transport-refinement`, `native-trigger-registry-refinement`, `evaluation-start-transport-refinement`, `grpc-placement-session-refinement`, `worker-cache-start`, `worker-native-completion`), all 5 `*-rpc-laws` packages retained hundreds of bespoke per-message roundtrip and callback lemmas (`ext=0`).
3. **Entire law modules completely disconnected from both Blueprint and every external package (~135 orphaned `NO_BP,NO_EXT_PKG` decls):**
   - E.g., `HydraQueueLaws/GroupEvaluationBudget.lean` (`15 / 15` public theorems `NO_BP,NO_EXT_PKG,NO_OTHER_FILE`), plus manual-only law islands like `Hydra.Demand.Shared` (`HydraAuthorityLaws/ExecutionAdmission.lean:121–146`, pinned only by `Design.lean:114` and `Diagrams/Shared.lean:1`), `BatchAppend.lean` / `BatchEnsure.lean` / `NotificationsLaws/Batch.lean` (pinned only by misnamed `batched-sql-equivalence` in `Workers.lean:334`), and `GrantRecovery.State.pending_dispatch_candidate_iff` (referenced *only* in a discarded `._4` tuple field of `Diagrams/FlowData.lean:45`!).
4. **High-value Mathlib/CSLib semantic homomorphisms proven only in prose notes (`Verification/LibraryReuse.lean:16–198`), omitted from Blueprint:**
   - `ClosureOperator` + `GaloisConnection` for store reachability/usability, `SetRel` + `GaloisConnection.compose` for `BackendSubstitution`, `Function.FactorsThrough` + `Setoid.ker` for observation-key soundness, `Finset.range` cardinality for `Reports.Complete`, and `Cslib.LTS.OmegaExecution` for `SchedulerProgress` were verified in throwaway probes and logged in `LibraryReuse.lean`, while `Design.lean` / `Semantics.lean` kept hand-rolled definitions constrained by `FormulaTeX.lean`'s 37-symbol allowlist!

---

## Quantified Blueprint Cleanup Table (`docs/manual/`)

> **LOC Subtotal Reconciliation Note:** Every individual file LOC reported in Chapter Groups 1–6 matches the exact file lengths (`sum = 17,365` LOC across `59` files). Two earlier section-heading summary labels had arithmetic typos (`Chapter Group 1` heading wrote `4,356` instead of exact `4,396`; `Chapter Group 4` heading wrote `2,133` instead of exact `1,933`). The table below uses the exact verified sums (`4,396 + 654 + 1,326 + 1,933 + 5,136 + 3,920 = 17,365` LOC). Unlocked `impl` + `*Laws` LOC collapses are partitioned strictly by owning subsystem so no savings are double-counted across rows.

| Chapter / Directory | Files | Current Claims (`def`+`thm`) | Target Claims (`def`+`thm`) | Current Code/Diagram Pins | Target Code/Diagram Pins | Current Manual LOC | Target Manual LOC | Manual LOC Delta | Unlocked Non-Overlapping `impl` + `*Laws` Collapse |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **Group 1a:** Root narrative (`HydraDocs`, `Background`, `Terminology`, `DistributionStudy`, `Guide`, `Review`) | 6 | `0` (`0`+`0`) | `0` (`0`+`0`) | `1` `{flow_chart}` | `1` `{flow_chart}` | `738` | `620` | `-118` | `0` |
| **Group 1b:** `Design.lean` | 1 | `8` (`3`+`5`) | `6` (`2`+`4`) | `14` `lean:=` + `20` `{formula}` | `10` `lean:=` + `10` `{formula}` | `283` | `210` | `-73` | `-35` (`Demand.Shared` toy fixture in `HydraAuthorityLaws`) |
| **Group 1c:** `Semantics.lean` | 1 | `114` (`35`+`79`) | `46` (`15`+`31`) | `~185` `lean:=` | `~65` `lean:=` (Mathlib/CSLib homs; 0 adapter imports) | `1,003` | `520` | `-483` | `-1,250` (6-layer Completion Store/State tower + 4-way Store/Publication closure unification) |
| **Group 1d:** `Interfaces.lean` | 1 | `46` (`27`+`19`) | `18` (`10`+`8`) | `~78` `lean:=` | `~25` `lean:=` (pure boundary algebras) | `725` | `360` | `-365` | *(counted in `Semantics` & `Implementation` collapses)* |
| **Group 1e:** `Protocols.lean` | 1 | `99` (`37`+`62`) | `28` (`10`+`18`) | `~155` `lean:=` + `16` FSM + `16` seq | `~40` `lean:=` + `4` parametric FSM + `10` seq | `1,157` | `480` | `-677` | `-1,850` (collapse 12 cloned `*Session` `Phase`/`Message` GADTs & `*Laws/Protocol/*` wrappers) |
| **Group 1f:** `Roadmap.lean` | 1 | `15` (`1`+`14`) | `7` (`1`+`6`) | `~29` `lean:=` | `~12` `lean:=` (+ honest `"open-obligation"` tags) | `490` | `210` | `-280` | `-120` (deduplicate fake-composed conformance wrappers) |
| **Group 2:** `HydraDocs/Publishing/*` | 8 | `0` (`0`+`0`) | `0` (`0`+`0`) | `48` duplicated protocol imports | `@[blueprint_protocol]` attr + Mathlib-capable `FormulaTeX` | `654` | `460` | `-194` | *(enables `Protocols` & `Semantics` Mathlib/dependent-type collapses)* |
| **Group 3:** `HydraDocs/Diagrams/*` | 12 | `0` (`0`+`0`) | `0` (`0`+`0`) | `25` silent discarded pins + GADT `SessionData` + `import all` | `0` adapter imports; value-level FSM renderer | `1,326` | `840` | `-486` | *(enables deleting `GrantRecovery` / `Demand.Shared` / GADT `Session` pins)* |
| **Group 4:** `Implementation.lean` + `Implementation/*` | 9 | `114` (`35`+`79`) | `60` (`10`+`50`) | `~210` `lean:=` + `16` empty `##` + `~75` dead slugs | `~88` `lean:=` (1 conformance thm per adapter/port) | `1,933` | `1,150` | `-783` | `-6,200` (`TypedUnaryRpc` + `MessageIso` across 5 `*-rpc-laws`: `-2,800`; unified SQLite/PG/Group report & queue laws: `-2,500`; `Batch*.lean` + `TerminationEvidence` + orphaned `GroupEvaluationBudget`/`PostgresHostGroup`: `-900`) |
| **Group 5:** `Verification.lean` + `Verification/*` | 12 | `0` (`0`+`0`) | `0` (`0`+`0`) | `0` (prose pins blocking `Config` cleanup) | Structured invariant/fault tables; unlock `Std.TreeMap` & `Config` | `5,136` | `1,600` | `-3,536` | `-450` (`Std.TreeMap` in `ResourceReservation`/`Snapshot` + `HydraFoundation.Config` in `Baseline`/`RecordingFile`/`BuildIngress`) |
| **Group 6:** `Deployment.lean` + `Deployment/*` | 7 | `20` (`5`+`15`) | `0` (`0`+`0`) | `~51` `lean:=` | `0` formal claims in operator guide (moved to `Semantics`/`Impl`) | `3,920` | `1,400` | `-2,520` | `-2,000` (13→2 authority-promotion/failover collapse: `-1,350`; `Visit.*` merge: `-250`; unused `MutablePublication` pointer removal/unification: `-400`) |
| **TOTAL (`docs/manual/`)** | **59** | **416** (`143`+`273`) | **165** (`48`+`117`) | **~721 `lean:=` + 20 `{formula}` + 25 silent + 16 FSM** | **~240 `lean:=` + 10 `{formula}` + 0 silent + 4 FSM** | **17,365** | **7,850** | **-9,515 (-54.8%)** | **~ -11,905 LOC unlocked across `impl` & `*Laws`** |

---

## Verified 59 / 59 Manifest File & LOC Checklist

Every single file in `manifest_slice9_blueprint.txt` (`59 / 59` files, `17,365 / 17,365` LOC) was read **in full from line 1 to EOF** (including all `StartLine` and `ByteOffset: 46080` continuations for large files), with zero files skipped or sampled:

| # | File Path (`docs/manual/...`) | Lines Read | Verified LOC | `:::definition` | `:::theorem` | Total Claims |
| ---: | :--- | :---: | ---: | ---: | ---: | ---: |
| 1 | `HydraDocs.lean` | `1–163` | 163 | 0 | 0 | 0 |
| 2 | `HydraDocs/Background.lean` | `1–133` | 133 | 0 | 0 | 0 |
| 3 | `HydraDocs/Deployment.lean` | `1–543` (bytes `0–58907`) | 543 | 5 | 12 | 17 |
| 4 | `HydraDocs/Deployment/Autoscaling.lean` | `1–635` (bytes `0–62459`) | 635 | 0 | 0 | 0 |
| 5 | `HydraDocs/Deployment/Evaluators.lean` | `1–543` (bytes `0–62062`) | 543 | 0 | 3 | 3 |
| 6 | `HydraDocs/Deployment/Placement.lean` | `1–444` | 444 | 0 | 0 | 0 |
| 7 | `HydraDocs/Deployment/Queue.lean` | `1–473` | 473 | 0 | 0 | 0 |
| 8 | `HydraDocs/Deployment/Web.lean` | `1–588` (bytes `0–47815`) | 588 | 0 | 0 | 0 |
| 9 | `HydraDocs/Deployment/Workers.lean` | `1–694` (bytes `0–58692`) | 694 | 0 | 0 | 0 |
| 10 | `HydraDocs/Design.lean` | `1–283` | 283 | 3 | 5 | 8 |
| 11 | `HydraDocs/Diagrams/ChoreographyData.lean` | `1–288` | 288 | 0 | 0 | 0 |
| 12 | `HydraDocs/Diagrams/Flow.lean` | `1–188` | 188 | 0 | 0 | 0 |
| 13 | `HydraDocs/Diagrams/FlowData.lean` | `1–68` | 68 | 0 | 0 | 0 |
| 14 | `HydraDocs/Diagrams/Identity.lean` | `1–78` | 78 | 0 | 0 | 0 |
| 15 | `HydraDocs/Diagrams/JobsetFlow.lean` | `1–41` | 41 | 0 | 0 | 0 |
| 16 | `HydraDocs/Diagrams/Local.lean` | `1–41` | 41 | 0 | 0 | 0 |
| 17 | `HydraDocs/Diagrams/RangeData.lean` | `1–52` | 52 | 0 | 0 | 0 |
| 18 | `HydraDocs/Diagrams/Render.lean` | `1–319` | 319 | 0 | 0 | 0 |
| 19 | `HydraDocs/Diagrams/Replicated.lean` | `1–59` | 59 | 0 | 0 | 0 |
| 20 | `HydraDocs/Diagrams/Scheduled.lean` | `1–95` | 95 | 0 | 0 | 0 |
| 21 | `HydraDocs/Diagrams/SessionData.lean` | `1–60` | 60 | 0 | 0 | 0 |
| 22 | `HydraDocs/Diagrams/Shared.lean` | `1–37` | 37 | 0 | 0 | 0 |
| 23 | `HydraDocs/DistributionStudy.lean` | `1–184` | 184 | 0 | 0 | 0 |
| 24 | `HydraDocs/Guide.lean` | `1–36` | 36 | 0 | 0 | 0 |
| 25 | `HydraDocs/Implementation.lean` | `1–88` | 88 | 0 | 0 | 0 |
| 26 | `HydraDocs/Implementation/Architecture.lean` | `1–160` | 160 | 0 | 0 | 0 |
| 27 | `HydraDocs/Implementation/Completion.lean` | `1–131` | 131 | 3 | 3 | 6 |
| 28 | `HydraDocs/Implementation/Controllers.lean` | `1–336` | 336 | 9 | 16 | 25 |
| 29 | `HydraDocs/Implementation/Evaluation.lean` | `1–330` | 330 | 7 | 17 | 24 |
| 30 | `HydraDocs/Implementation/Placement.lean` | `1–246` | 246 | 4 | 9 | 13 |
| 31 | `HydraDocs/Implementation/Stores.lean` | `1–189` | 189 | 3 | 7 | 10 |
| 32 | `HydraDocs/Implementation/Transports.lean` | `1–91` | 91 | 1 | 2 | 3 |
| 33 | `HydraDocs/Implementation/Workers.lean` | `1–362` | 362 | 8 | 25 | 33 |
| 34 | `HydraDocs/Interfaces.lean` | `1–725` | 725 | 27 | 19 | 46 |
| 35 | `HydraDocs/Protocols.lean` | `1–1157` (`1–800`, `801–1157`) | 1,157 | 37 | 62 | 99 |
| 36 | `HydraDocs/Publishing/Exchanges.lean` | `1–85` | 85 | 0 | 0 | 0 |
| 37 | `HydraDocs/Publishing/Formula.lean` | `1–54` | 54 | 0 | 0 | 0 |
| 38 | `HydraDocs/Publishing/FormulaTeX.lean` | `1–165` | 165 | 0 | 0 | 0 |
| 39 | `HydraDocs/Publishing/FormulaTests.lean` | `1–28` | 28 | 0 | 0 | 0 |
| 40 | `HydraDocs/Publishing/Generator.lean` | `1–81` | 81 | 0 | 0 | 0 |
| 41 | `HydraDocs/Publishing/Metadata.lean` | `1–52` | 52 | 0 | 0 | 0 |
| 42 | `HydraDocs/Publishing/OpenObligations.lean` | `1–38` | 38 | 0 | 0 | 0 |
| 43 | `HydraDocs/Publishing/SourcePages.lean` | `1–151` | 151 | 0 | 0 | 0 |
| 44 | `HydraDocs/Review.lean` | `1–145` | 145 | 0 | 0 | 0 |
| 45 | `HydraDocs/Roadmap.lean` | `1–490` | 490 | 1 | 14 | 15 |
| 46 | `HydraDocs/Semantics.lean` | `1–1003` (`1–800`, `801–1003`) | 1,003 | 35 | 79 | 114 |
| 47 | `HydraDocs/Terminology.lean` | `1–77` | 77 | 0 | 0 | 0 |
| 48 | `HydraDocs/Verification.lean` | `1–795` (bytes `0–67152`) | 795 | 0 | 0 | 0 |
| 49 | `HydraDocs/Verification/AcrossHosts.lean` | `1–560` (bytes `0–54765`) | 560 | 0 | 0 | 0 |
| 50 | `HydraDocs/Verification/Completion.lean` | `1–767` (bytes `0–63560`) | 767 | 0 | 0 | 0 |
| 51 | `HydraDocs/Verification/Dispatch.lean` | `1–1148` (`1–800` + byte cont., `801–1148`) | 1,148 | 0 | 0 | 0 |
| 52 | `HydraDocs/Verification/Evaluation.lean` | `1–138` | 138 | 0 | 0 | 0 |
| 53 | `HydraDocs/Verification/Grpc.lean` | `1–21` | 21 | 0 | 0 | 0 |
| 54 | `HydraDocs/Verification/Injected.lean` | `1–255` | 255 | 0 | 0 | 0 |
| 55 | `HydraDocs/Verification/Jobsets.lean` | `1–473` (bytes `0–46186`) | 473 | 0 | 0 | 0 |
| 56 | `HydraDocs/Verification/LibraryReuse.lean` | `1–257` | 257 | 0 | 0 | 0 |
| 57 | `HydraDocs/Verification/Registration.lean` | `1–44` | 44 | 0 | 0 | 0 |
| 58 | `HydraDocs/Verification/Releases.lean` | `1–512` | 512 | 0 | 0 | 0 |
| 59 | `HydraDocs/Verification/Replay.lean` | `1–166` | 166 | 0 | 0 | 0 |
| **TOTAL** | **`59 / 59` Manifest Files Read (`100%`)** | **Line `1–EOF` & Byte `0–EOF`** | **17,365** | **143** | **273** | **416** |

---

## Top 10 Highest-Leverage Blueprint Re-Targets & Exposure Prunings

1. **Replace per-service gRPC `*-transport-refinement` / `*-roundtrip` pins across `Implementation/{Controllers,Evaluation,Placement,Transports,Workers}.lean` and `Protocols.lean` with ONE `TypedUnaryRpc` + `MessageIso` transport homomorphism (`Transports.lean:65–75`):**
   - **What is locked in today:** `11+` per-service RPC claims (`build-ingress-transport-refinement`, `native-trigger-registry-refinement`, `evaluation-start-transport-refinement`, `grpc-evaluation-large-record-transport`, `grpc-placement-session-refinement`, `worker-cache-start`, `worker-native-completion`, `worker-retirement-calls`, etc.) keep ~410 `NO_BP,NO_EXT_PKG` declarations alive across 5 `*-rpc-laws` packages while `HydraTransportLaws/Grpc/Unary.lean:511` (`TypedUnaryRpc`) sits at `ext=0`.
   - **Unlocked collapse:** **~ -2,800 LOC** across `WorkerRpcLaws`, `QueueRpcLaws`, `RegistryRpcLaws`, `EvaluationRpcLaws`, and `PlacementRpcLaws`.

2. **Unify the 12 overlapping Report-Materialization & Queue-Consumer claims (`Interfaces.lean:247`, `Protocols.lean:580–616`, `Implementation/Evaluation.lean:321`, `Implementation/Workers.lean:162`, `Implementation/Controllers.lean:172`, `Deployment/Evaluators.lean:515–543`) around one polymorphic `PagedReportStream` homomorphism:**
   - **What is locked in today:** Parallel SQLite (`Visit.{OpenVisit,OpenRun,History}`, `ReportMaterializationRuntime`), PostgreSQL (`FirstReport`, `Postgres.Retry`), Singleton, and `AnyGroup` (`GroupAssociated`, `GroupAssociatedFetched`, `AnyGroupAssociated`, `RepairedGroup`) proof trees all prove the same monotone prefix-scan & idempotent registration law separately.
   - **Unlocked collapse:** **~ -2,750 LOC** (`-2,500` across SQLite/Postgres/Group report & queue law duplicates + `-250` from `Visit.*` split recovery files) and `-10` duplicate Blueprint theorems.

3. **Refactor `{session_fsm}` (`Diagrams/SessionData.lean:31–58`, `Render.lean:193–277`) + `Exchanges.check` (`Publishing/Exchanges.lean:55–83`) to render value-level transition tables instead of reflecting concrete GADT `Phase`/`Message` constructor names (`Protocols.lean`):**
   - **What is locked in today:** `SessionData.extract` requires concrete unindexed `inductive Phase` + 2/3-index GADT `inductive Message`, and `Exchanges.check` fails the build if any `Hydra.Protocol.*` `LTS`/`Choreography` lacks a Blueprint `lean :=` pin — forcing 12 cloned unary request–reply session modules, 15 `{session_fsm}` calls, a separate 74-LOC `{worker_control_fsm}` workaround, 48 duplicated imports in `Exchanges.lean`, and ~15 lint-appeasement definitions in `Protocols.lean`.
   - **Unlocked collapse:** **~ -1,850 LOC** across `Hydra*Session` and `*Laws/Protocol/*` + **-750 LOC** in `Protocols.lean`, `Exchanges.lean`, and `Diagrams/`.

4. **Move all 17 formal claims out of `Deployment.lean` (`218–472`) and collapse the 13 authority-promotion / database-failover nodes into 1 abstract Epoch-Fenced Prefix Promotion law + 1 SQL fenced-gate adapter refinement:**
   - **What is locked in today:** Abstract models (`AuthorityPromotion`, `AuthorityHandoff`, `PromotionRoute.Store` with its backwards `uses := "sqlite-promotion-route-refinement"` edge, and `FencedCell`) are buried in the operator guide alongside raw SQL helper pins (`Gate.admissionStatement`, `Gate.provisionDedicated`, `PromotionRoute.Postgres.openNamed`), keeping parallel promotion models and `17` orphaned `NO_BP,NO_EXT_PKG` Postgres promotion/store lemmas alive.
   - **Unlocked collapse:** **~ -1,350 LOC** across `HydraAuthorityLaws`, `HydraCompletionLaws`, `HydraCompletionPostgresLaws`, and `HydraSystemLaws`, while making `Deployment/` a pure `0`-claim operator guide.

5. **Collapse the 6-layer Completion Store / State tower (`Semantics.lean:554–610, 792–806` + `Interfaces.lean:457–556`) into ONE parameterized `Completion.State Assignment Evidence Charge` algebra:**
   - **What is locked in today:** 15 Blueprint nodes separately pin `Store`, `GuardedStore`, `RecoverableStore`, `ReservedStore`, `EvidenceStore`, and `ReservedEvidenceStore` plus matching state records and duplicate decision-preservation/replay theorems.
   - **Unlocked collapse:** **~ -1,000 LOC** across `HydraCompletionApi`, `HydraAuthorityLaws/Execution/Grant*`, and `HydraCompletionLaws`, plus `-12` Blueprint claims.

6. **Lift `FormulaTeX.lean`'s 37-constant / no-`Subtype` / no-typeclass restriction (`Publishing/FormulaTeX.lean:59–74, 150–159`) and adopt the Mathlib/CSLib structures already proven in `Verification/LibraryReuse.lean:16–198`:**
   - **What is locked in today:** `FormulaTeX.lean` rejects `Subtype`, `Fin`, dependent binders, and Mathlib bundled morphisms (`ClosureOperator`, `GaloisConnection`, `MonoidHom`, `OrderHom`), forcing unbundled types across `Design.lean` and `Semantics.lean` and keeping 4 parallel store/publication closure models (`Availability`, `AddressedClosure`, `Publication`, `StoreObservation`, `JobPublication`) hand-rolled.
   - **Unlocked collapse:** **~ -600 LOC** across `HydraSemantics`, `HydraStoreApi`, `HydraStoreLaws`, and `HydraIngestion` (`ClosureOperator`, `SetRel`/`GaloisConnection`, `Function.FactorsThrough`, `Finset.range`, `Cslib.LTS.OmegaExecution`).

7. **Prune dead/half-merged `Implementation/{Workers,Controllers,Evaluation,Stores}.lean` pins (`batched-sql-equivalence`, `host-group-registration-and-iets-determinism`, `worker-termination-evidence`, triple-pinned `Delegation.Joint.protected_recovery`, and orphaned law modules):**
   - **What is locked in today:** `batched-sql-equivalence` (`Workers.lean:334`) keeps three `ext=0` `Batch*.lean` law files alive for trivial `List.foldl_append` identities; `worker-termination-evidence` (`Workers.lean:285`) pins string parser roundtrips; `GroupEvaluationBudget.lean` (`15/15` `NO_BP,NO_EXT_PKG`) and `14/18` declarations in `PostgresHostGroup.lean` sit completely unreferenced alongside 48–82 unpruned imports, `16` empty `##` headings, and `~75` raw backticked deleted slugs.
   - **Unlocked collapse:** **~ -900 LOC** of dead/orphaned `*Laws` modules + **-783 LOC** in `Implementation/*.lean`.

8. **Sever all concrete adapter imports and silent discarded declaration pins from `Semantics.lean` (`18` adapter-law imports), `Interfaces.lean`, `Protocols.lean`, and `Diagrams/{FlowData,Scheduled,Shared,ChoreographyData}.lean`:**
   - **What is locked in today:** `Diagrams/FlowData.lean:45–60` and `Diagrams/Scheduled.lean:2–13, 49–87` pin `25` constants across `12` concrete SQLite/gRPC modules and then discard `.2.2.2` (`_`) without rendering anything; `Semantics.lean` imports SQLite shard, HTTP web attribution, Nix GC lock, and Linux cgroup watchdog laws and embeds 50–70 line NixOS VM run logs inside `:::proof` blocks (`release-policy-correspondence`, `publication-acknowledgment-refinement`, `retention-release-authority-refinement`).
   - **Unlocked collapse:** Restores strict specification/implementation separation (Conal Rule 3), deletes `Hydra.Demand.Shared` (`-35 LOC`) and `pending_dispatch_candidate_iff`, removes `import all` on `HydraDeliveryApi.NamedDelivery.Core`, and cuts **~ -500 LOC** of misplaced adapter prose/imports from core specification chapters.

9. **Fix the stale Mathlib/`Std.TreeMap` ban and raw-JSON `HydraSystemLaws` pins documented in `Verification/LibraryReuse.lean:234–242` + remove unused `MutablePublication` (`Deployment.lean:447–465`):**
   - **What is locked in today:** `LibraryReuse.lean:234–242` falsely asserts runtime packages cannot use `Std.TreeMap`/Mathlib (keeping manual sorted-array invariants in `ResourceReservation` and `Snapshot`) and notes `HydraSystemLaws` pins blocked migrating `Baseline.generate`, `RecordingFile`, and `BuildIngress` onto `HydraFoundation.Config`; meanwhile `Deployment.lean:461` admits no deployed jobset service uses `MutablePublication`, yet `replicated-controller-refinement` pins it.
   - **Unlocked collapse:** **~ -850 LOC** (`-450` from `Std.TreeMap` + `Config` migration; `-400` from removing/unifying `MutablePublication` & dead `PublicationRefinement.Joint` glue).

10. **Distill `Verification/*` (`5,136` LOC), `Deployment/*` (`3,920` LOC), and `Roadmap.lean` (`490` LOC) from chronological test-run diaries, deprecated-flag migration lore, and fake-composed duplicate nodes (`Roadmap.lean:227–234`) into canonical specification/runbook tables + honest `"open-obligation"` tags:**
    - **What is locked in today:** `replicated-jobset-service` (`Roadmap.lean:231`) pins the exact same two declarations as `deployed-multi-service-conformance` (`L227`) with fabricated `uses :=` edges while `0` claims carry `(tag := "open-obligation")` despite explicit prose caveats; `Verification/Releases.lean`, `Completion.lean`, `Roadmap.lean`, and `Deployment/Autoscaling.lean` repeat dated NixOS VM run timings, bug postmortems, sprint wave IDs (`M-01`–`M-16`, `Queue A`–`E`), and removed CLI flag lore (`--if-unclaimed`, `--expand-roster`, `registration-v1`).
    - **Unlocked collapse:** **~ -6,336 manual LOC** across `Verification/`, `Deployment/`, and `Roadmap.lean` while making `{open_obligations}` (`OpenObligations.lean`) truthful and machine-checked (Conal Rule 10 & Rule 12).
