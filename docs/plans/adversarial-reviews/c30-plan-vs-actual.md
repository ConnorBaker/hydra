# Campaign 30 Independent Plan-vs-Actual Adversarial Review

- **Base:** `f11d69980c4cbd89d7b8f4dccd3a8515981cffda`
- **Initial Reviewed Head:** `00511974ed32825d0f4939c93f89c59755142161` (octopus merge of `c30-a` `b23fefb60`, `c30-b` `71f10e36a`, `c30-c` `eef0f7fe8`, `c30-d` `6ecb30d88` + unused `cslib` removal + `packaging/lean-imports.json` regen)
- **Rechecked Head:** `9d5d81ba291f749d5a8148a5d1aab96e906c48f6` (`60 files changed, +623/-1,072`, **`-449` net LOC**)
- **Protocol:** `docs/manual/HydraDocs/Review.lean` — 3 independent read-only `research` reviewers

## Final Verdicts

| Reviewer | Slice | Initial Verdict | Final Verdict (`9d5d81ba2`) |
| --- | --- | --- | --- |
| **Reviewer 1** (`9c460072`) | `C30-A` + `C30-B` (`Start.Legacy`, `StrictRoundtrip`, `Observation/*`, `Restart`, `Profiles`, `ReportRanges` `pullM→pullBlobM`, `cslib` dep, `HydraEvaluationRpcLaws`, `Remote/Poll`, `Shard*`, empty shells) | **PASS** (0 P0 / 0 P1 / 3 P2 / 2 Suggestions) | **PASS** (rechecked `9d5d81ba2`) |
| **Reviewer 2** (`f20d7334`) | `C30-C` (`ExtTreeMap`/`ExtTreeSet` sweep across `HydraWebLocal`, `HydraWeb`, `HydraPlacementRpc`, `HydraPlanning`/`Manifest`, `HydraStore`/`RealizationRefinement`, `HydraPublicationArchiveMain`, `HydraWebGatewayLaws`) | **PASS** (0 P0 / 0 P1 / 2 P2 / 2 Suggestions) | **PASS** |
| **Reviewer 3** (`a9519b72`) | `C30-D` + Repo-Wide Invariants (`DurableQueue`, `NamedRealizationConsumer`, `JobsetRunRegistry/Grpc`, `RegistrationAdmission`, `HydraQueueLaws`, `HydraRegistryLaws`, `lean-imports.json`, invariants) | **PASS** (0 P0 / 0 P1 / 1 P2) | **PASS** |

## Findings & Resolutions

| Source | Severity | Finding | Resolution (`9d5d81ba2`) |
| --- | --- | --- | --- |
| Reviewer 1 | P2 | `Start.Legacy.decodeReply` would accept omitted field 3 if called directly with `request.profile = ""` (unreachable via `call`/`startAttributedImpl`). | **Fixed:** Added `!request.profile.isEmpty` guard in `HydraEvaluationRpc/Grpc/Start/Client.lean:72` and passed `hkeyNE` in `Observation/Legacy.lean:70,106`. Rebuilt (`2368` jobs); Reviewer 1 rechecked **`PASS`**. |
| Reviewer 1 | Suggestion | Stale docstring on `callBlobM_ok` in `HydraEvaluationRpcLaws/ReportRanges/Serving.lean:154`. | **Fixed:** Updated docstring to describe decoding a stateful range pull step into `DecodedBlob`. |
| Reviewer 1 | P2 | `Start.Legacy.decodeRequest` now rejects explicit empty field 4 (`0x22 0x00`) when `operation = none` with `INVALID_ARGUMENT` instead of `FAILED_PRECONDITION`. | **Accepted (strictly safer):** Prevents `some ByteArray.empty` from aliasing `none` on the wire; 0 repo tests or proofs expect `0x22 0x00` to succeed. |
| Reviewer 1 | P2 | `packages/compute/evaluation/laws/` still references `Cslib.LTS` transitively via direct local deps after dropping direct `cslib` `[[require]]`. | **Accepted:** 0 direct `import Cslib...` lines remain; `LeanImports.lean --update-imports` requires removing unused direct deps. |
| Reviewer 2 | P2 | `AckPaths` (`NamedPublication.lean:118`) and `accounts` (`Remote/{Journal,Scheduled,Service}.lean`) are actually scoped inside `HydraWeb` (not blocked by external packages/laws). | **Noted for C31:** Clean follow-up targets alongside `HydraIngestion/Ingestion.lean:20` (`ReportTable.reports`). |
| Reviewer 3 | P2 | `JobsetRunRegistry.Grpc.handle` delegates 2 unasserted refusal messages (`.resourceExhausted` oversized request, `.invalidArgument` decode error) to `UnaryHandlerSpec.handler` while keeping all test-asserted messages identical. | **Accepted (verified):** Identical status codes; all 4 strings asserted by `JobsetRegistryGrpc.lean` and `TriggerRegistryGateway.py` match verbatim. |

## Repo-Wide Invariants Confirmed
- `0` new `[[require]]` entries in any `lakefile.toml`; `1` unused dep removed (`cslib` from `packages/compute/evaluation/laws/lakefile.toml`).
- `0` `.lean` files `> 1,000` LOC in `packages/`, `services/`, or `docs/manual/` (max: `HydraWebLocal/Http.lean`, `858` LOC).
- `0` `sorry` / `axiom` / `unsafe` / tactic-`admit` / `native_decide`.
- `HydraSqlApi` 100% JSON-free; `packaging/lean/dependencies.nix` and `packaging/lean/interface.nix` untouched.
- `0` compatibility `abbrev`s or `$legacy$` shims added; `0` protected safety suites touched.
- `/home/connorbaker/Packages/hydra-examples` untouched.
