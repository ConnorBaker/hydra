module

public import HydraAdmission.LiveAdmission.Placement
public import HydraCompletionApi.AuthorizedCompletion
public import HydraCompletionApi.GrantRecovery
public import HydraFoundation.Hex
public import HydraFoundationProof.WP
public import HydraQueue.BuildIngress
public import HydraQueueLaws.BuildIngress
public import HydraRegistryLaws.Protocol.ReportMaterialization
public import HydraRegistryRealizationApi.RealizationRegistration

/-! Backend-neutral storage port contract for scoped `BuildIngress`
`Submit`/`Observe` invocations, registration transactions, and decision pages.
Concrete adapters (SQLite, PostgreSQL, etc.) instantiate `Storage` in their
own `*-laws` packages without introducing backend dependencies into
`HydraSystemLaws`. -/

namespace Hydra.Controller.BuildIngress.Session

open Hydra.Completion
open Hydra.Controller.RealizationHandoff (SelectedIntent)
open Hydra.WP
open Lean (Json)

public abbrev Offer := LiveAdmission.Placement UInt64 UInt64 String
public abbrev Ledger := GrantRecovery.State UInt64 UInt64 String

/-- A local realization with a canonically represented SHA-256 manifest. -/
@[expose] public def LocalBuild (build : Build) : Prop :=
  build.destination = none ∧ ∃ digest, Hex.decode build.inputManifestSha256 = some digest ∧
    digest.size = 32 ∧ Hex.encode digest = build.inputManifestSha256

/-- At each index the original offer supplies the operation and the entire
request. The page returns only the answer; there is no second roster. -/
public abbrev Receipts (offers : Array Offer) := Vector (Option GrantRecovery.Result) offers.size

/-- The direct origin retains the full scoped token. The policy evidence is
the frozen target, including its selected placement offers. -/
@[expose] public def directIntent (id : Identity) (bytes : ByteArray) : SelectedIntent :=
  ⟨⟨⟨0, 0⟩, ["hydra.adhoc.v1", id.authority, id.history, id.scope, id.token], ""⟩, 0, bytes⟩

/-- Backend-neutral storage adapter contract for scoped BuildIngress
`Submit`/`Observe` invocations, registration transactions, and grant pages.
Concrete adapters (SQLite, PostgreSQL, etc.) instantiate this structure in
their own `*-laws` packages. -/
public structure Storage where
  /-- Backend configuration type. -/
  Config : Type
  /-- Opened backend handle type. -/
  Backend : Type
  /-- Open a scoped BuildIngress service from configuration. -/
  openService : Config → IO (Scope × Service)
  /-- Configuration relation tying `(config, scope, service)` to `(db, targets)`. -/
  Configured : Config → Scope → Service → Backend → Array (Build × ByteArray) → Prop
  /-- Every successful `openService` establishes `Configured`. -/
  selected : ∀ {config scope service u v},
    openService config u = .ok (scope, service) v →
    ∃ db targets, Configured config scope service db targets
  /-- Lookup a stored `(build, key, metadata)` row by identity. -/
  lookup : Backend → Identity → IO (Option (Build × Key × Json))
  /-- Direct backend registration call for `directIntent`. -/
  ensured : Backend → Identity → ByteArray →
    Hydra.Realization.Registration.Result → World → World → Prop
  /-- Stored target evidence witness. -/
  Stored : Backend → Build → Json → ByteArray → Prop
  /-- Every lookup hit carries a `Stored` evidence witness. -/
  stored_lookup : ∀ {db id build key json a b},
    lookup db id a = .ok (some (build, key, json)) b →
    ∃ bytes, Stored db build json bytes
  /-- Every stored target is a local build with canonical SHA-256 hex. -/
  local_stored : ∀ {db build json bytes},
    Stored db build json bytes → LocalBuild build
  /-- Extract the frozen build from evidence bytes. -/
  frozenBuild? : ByteArray → Option Build
  /-- Stored evidence bytes decode to their indexed build. -/
  stored_frozen : ∀ {db build json bytes},
    Stored db build json bytes → frozenBuild? bytes = some build
  /-- Configured approval entries decode to their configured build. -/
  configured_frozen : ∀ {config scope service db targets build bytes},
    Configured config scope service db targets →
    targets.find? (·.1 == build) = some (build, bytes) →
    frozenBuild? bytes = some build
  /-- Backend `submit` inversion on a configured handle. -/
  submit_ok : ∀ {config scope service db targets id build result a b},
    Configured config scope service db targets →
    service.submit id build a = .ok result b →
    (∃ saved k json, lookup db id a = .ok (some (saved, k, json)) b ∧
      replay saved build k = result) ∨
    ∃ mid, lookup db id a = .ok none mid ∧
      ((targets.find? (·.1 == build) = none ∧ result = .rejected ∧ mid = b) ∨
       ∃ bytes, targets.find? (·.1 == build) = some (build, bytes) ∧
         ((result = .exhausted ∧ ensured db id bytes .exhausted mid b) ∨
          (∃ k, result = .registered k ∧ ensured db id bytes (.registered k) mid b) ∨
          (∃ cut saved k json, ensured db id bytes .conflict mid cut ∧
            lookup db id cut = .ok (some (saved, k, json)) b ∧
            replay saved build k = result)))
  /-- Backend placement decoding predicate. -/
  DecodedPlacements : Backend → Json → Array Offer → Prop
  /-- Backend decision-page execution predicate. -/
  RunDecisionPage : Backend → Identity → Key → (offers : Array Offer) →
    Authorized.Entry → Option Grant → Receipts offers → World → World → Prop
  /-- Backend winner row check predicate. -/
  WinnerRow : Array Offer → Key → Authorized.Entry → Grant → Offer → Prop
  /-- Every decision page with a winning grant checks the assignment and all matching claimants. -/
  singleton_page_some : ∀ {db id key offers entry g reads a b},
    RunDecisionPage db id key offers entry (some g) reads a b →
    entry.assignment = some g.assignment ∧
      ∀ p ∈ offers, p.operation = g.operation → WinnerRow offers key entry g p
  /-- Backend `observe` inversion on a configured handle. -/
  observe_ok : ∀ {config scope service db targets id expected result a b},
    Configured config scope service db targets →
    service.observe id expected a = .ok result b →
    (match result with
      | .absent => True
      | .keyMismatch => expected ≠ none
      | .registered key _ _ _ => ∀ k, expected = some k → k = key) ∧
      ∀ key build decision g, result = .registered key build decision g →
        ∃ mid json offers entry reads,
          lookup db id a = .ok (some (build, key, json)) mid ∧
          DecodedPlacements db json offers ∧
          RunDecisionPage db id key offers entry g reads mid b ∧
          entry.observe = decision ∧
          ∀ grant, g = some grant →
            ∃ i : Fin offers.size, offers[i].operation = grant.operation ∧
              reads[i] = some (.recorded (.granted grant.assignment))

/-- Labeling receipts by their source recovers the full operation sequence,
including duplicates. Alignment no longer requires a backend premise. -/
public theorem Storage.singleton_page_ops {offers : Array Offer} (reads : Receipts offers) :
    (offers.toVector.zip reads).map (·.1.operation) = offers.toVector.map (·.operation) := by
  simpa only [Vector.map_map, Function.comp_def] using
    congrArg (Vector.map (·.operation)) (Vector.map_fst_zip offers.toVector (bs := reads))

end Hydra.Controller.BuildIngress.Session
