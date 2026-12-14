module

public import HydraDelivery.NamedDelivery.Issue
public import HydraDelivery.NamedRetention
public import HydraCompletionSQLite.ResourceReserved
import HydraFoundation.EST
import all Init.System.ST

/-! Worker-local evidence for issuing a scheduled delivery. The CLI supplies
one protected SQLite ledger, launch history, execution boundary and local
registry. Keep these together across retries. This lookup neither executes
work nor installs missing protection. -/

namespace Hydra.Controller.NamedDelivery.SQLite.Worker

open Hydra.Completion Hydra.Agent Hydra.Store NamedRealizationConsumer

/-- Check the successful dispatch against the original grant and managed
transcript. Scheduled offers have no predecessor. A successful replacement
can still be retained, but its grant is outside this issuance adapter.
The resulting live report is for comparison with the original receipt. -/
public def read {id : Identity} (sqlite database : System.FilePath)
    (claimant : UInt64) (ledger : Ledger id)
    (boundary : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Realization.Bundle)
    (registry : Retention.Registry) (key : Key) (source : String) : IO Issue.Winner := do
  ledger.verify
  let some lineage := ledger.store.authority.lineage
    | throw (IO.userError "missing named worker history")
  let some dispatch ← ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope key
    | throw (IO.userError "missing successful named dispatch")
  unless dispatch.claimant == claimant do
    throw (IO.userError "winning dispatch belongs to another worker")
  let call : Hydra.GrantProposal.Call UInt64 UInt64 String :=
    ⟨key, dispatch.operation, ⟨claimant, none, dispatch.descriptor⟩⟩
  let (_, assignment, output) ← NamedRetention.selection ledger boundary registry call
  unless assignment == dispatch.assignment do
    throw (IO.userError "terminal assignment changed")
  let tag := Lean.Json.compress (Lean.toJson ((← IO.getRandomBytes 16).data.map UInt8.toNat))
  let .retained current ← registry.observeReference source.toUTF8 tag
    | throw (IO.userError "named delivery requires active worker retention")
  unless current.handle.reference == source.toUTF8 &&
      current.handle.key == NamedRetention.retentionKey id key &&
      current.observation.roots.map (·.path) == #[output.outputPath] do
    throw (IO.userError "worker retention does not match the winning selection")
  let .ok receipt := NamedReceipt.encode current
    | throw (IO.userError "worker retention report could not be encoded")
  ledger.verify
  return ⟨id.history, id.scope, key.request, key.generation, assignment,
    ⟨dispatch.operation, claimant, dispatch.descriptor⟩, output.derivationPath,
    output.outputName, output.outputPath, receipt⟩

/-- A successful read visits the pinned terminal dispatch, checks the original
proposal at the same assignment and observes that output under the supplied
reference. These successive local calls assume faithful stores and journal.
They imply no continued protection beyond the observation. -/
public theorem read_winner {id : Identity} {sqlite database : System.FilePath}
    {claimant : UInt64} {ledger : Ledger id}
    {boundary : ExecutionAuthority.ManagedExecution UInt64 UInt64 String Realization.Bundle}
    {registry : Retention.Registry} {key : Key} {source : String} {w : Issue.Winner} {s t}
    (h : read sqlite database claimant ledger boundary registry key source s = .ok w t) :
    ∃ lineage dispatch identity output bytes current s₁ s₂ s₃ s₄ s₅,
      ledger.store.authority.lineage = some lineage ∧
      ledger.verify s = .ok () s₁ ∧
      ResourceReservedSQLite.successfulDispatch sqlite database lineage id.scope key s₁ =
        .ok (some dispatch) s₂ ∧
      NamedRetention.selection ledger boundary registry
        ⟨key, dispatch.operation, ⟨claimant, none, dispatch.descriptor⟩⟩ s₂ =
        .ok (identity, dispatch.assignment, output) s₃ ∧
      IO.getRandomBytes 16 s₃ = .ok bytes s₄ ∧
      registry.observeReference source.toUTF8 (Lean.toJson (bytes.data.map UInt8.toNat)).compress s₄ =
        .ok (.retained current) s₅ ∧
      ledger.verify s₅ = .ok () t ∧
      dispatch.claimant = claimant ∧
      w = ⟨id.history, id.scope, key.request, key.generation, dispatch.assignment,
        ⟨dispatch.operation, claimant, dispatch.descriptor⟩, output.derivationPath,
        output.outputName, output.outputPath, w.retained⟩ ∧
      NamedReceipt.encode current = .ok w.retained ∧
      current.handle.reference = source.toUTF8 ∧
      current.handle.key = NamedRetention.retentionKey id key ∧
      current.observation.roots.map (·.path) = #[output.outputPath] := by
  unfold read at h
  obtain ⟨_, s₁, opened, h⟩ := Hydra.EST.bind_ok.mp h
  cases pinned : ledger.store.authority.lineage with
  | none => rw [pinned] at h; cases h
  | some lineage =>
    rw [pinned] at h
    obtain ⟨dispatch, s₂, selected, h⟩ := Hydra.EST.bind_ok.mp h
    cases dispatch with
    | none => cases h
    | some dispatch =>
      dsimp only at h
      split at h
      case isFalse =>
        obtain ⟨_, _, impossible, _⟩ := Hydra.EST.bind_ok.mp h
        cases impossible
      rename_i owner
      obtain ⟨⟨identity, assignment, output⟩, s₃, joined, h⟩ := Hydra.EST.bind_ok.mp h
      dsimp only at h
      split at h
      case isFalse =>
        obtain ⟨_, _, impossible, _⟩ := Hydra.EST.bind_ok.mp h
        cases impossible
      rename_i exactAssignment
      obtain ⟨bytes, s₄, random, h⟩ := Hydra.EST.bind_ok.mp h
      obtain ⟨seen, s₅, observed, h⟩ := Hydra.EST.bind_ok.mp h
      split at h <;> try cases h
      rename_i _ current
      split at h
      case isFalse =>
        obtain ⟨_, _, impossible, _⟩ := Hydra.EST.bind_ok.mp h
        cases impossible
      rename_i matchesRoot
      cases encoded : NamedReceipt.encode current with
      | error e => rw [encoded] at h; cases h
      | ok receipt =>
        rw [encoded] at h
        obtain ⟨_, _, closed, h⟩ := Hydra.EST.bind_ok.mp h
        cases h
        have same := eq_of_beq exactAssignment
        subst assignment
        simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at matchesRoot
        exact ⟨lineage, dispatch, identity, output, bytes, current, s₁, s₂, s₃, s₄, s₅,
          rfl, opened, selected, joined, random, observed, closed, eq_of_beq owner,
          rfl, encoded, matchesRoot⟩

end Hydra.Controller.NamedDelivery.SQLite.Worker
