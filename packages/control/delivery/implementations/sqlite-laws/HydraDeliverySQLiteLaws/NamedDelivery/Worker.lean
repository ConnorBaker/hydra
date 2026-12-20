module

public import HydraDeliverySQLite.NamedDelivery.Worker
public import HydraDelivery.NamedDelivery.Issue
public import HydraDeliveryNix.NamedRetention
public import HydraCompletionSQLite.ResourceReserved
public import HydraStore.NamedReceipt
import HydraFoundationProof.WP
import all HydraDeliverySQLite.NamedDelivery.Worker

namespace Hydra.Controller.NamedDelivery.SQLite.Worker

open Hydra.Completion Hydra.Agent Hydra.Store NamedRealizationConsumer
open Hydra.WP Std.WP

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
  obtain ⟨_, s₁, opened, h⟩ := EIO.bind_ok h
  cases pinned : ledger.store.authority.lineage with
  | none => rw [pinned] at h; exact (EIO.throw_ok_absurd h).elim
  | some lineage =>
    rw [pinned] at h
    obtain ⟨dispatch, s₂, selected, h⟩ := EIO.bind_ok h
    cases dispatch with
    | none => exact (EIO.throw_ok_absurd h).elim
    | some dispatch =>
      dsimp only at h
      split at h
      case isFalse =>
        obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok h
        exact (EIO.throw_ok_absurd impossible).elim
      rename_i owner
      obtain ⟨⟨identity, assignment, output⟩, s₃, joined, h⟩ := EIO.bind_ok h
      dsimp only at h
      split at h
      case isFalse =>
        obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok h
        exact (EIO.throw_ok_absurd impossible).elim
      rename_i exactAssignment
      obtain ⟨bytes, s₄, random, h⟩ := EIO.bind_ok h
      obtain ⟨seen, s₅, observed, h⟩ := EIO.bind_ok h
      split at h
      · rename_i current
        split at h
        case isFalse =>
          obtain ⟨_, _, impossible, _⟩ := EIO.bind_ok h
          exact (EIO.throw_ok_absurd impossible).elim
        rename_i matchesRoot
        cases encoded : NamedReceipt.encode current with
        | error e => rw [encoded] at h; exact (EIO.throw_ok_absurd h).elim
        | ok receipt =>
          rw [encoded] at h
          obtain ⟨_, _, closed, h⟩ := EIO.bind_ok h
          obtain ⟨rfl, rfl⟩ := EIO.pure_ok h
          have same := eq_of_beq exactAssignment
          subst assignment
          simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at matchesRoot
          exact ⟨lineage, dispatch, identity, output, bytes, current, s₁, s₂, s₃, s₄, s₅,
            rfl, opened, selected, joined, random, observed, closed, eq_of_beq owner,
            rfl, encoded, matchesRoot⟩
      · exact (EIO.throw_ok_absurd h).elim

end Hydra.Controller.NamedDelivery.SQLite.Worker
