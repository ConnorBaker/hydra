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

section
set_option experimental.vcgen true

private theorem eioBindOk {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : World} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  vcgen
  subst_vars
  rename_i a u hx _ _ hf
  exact ⟨a, u, hx, hf⟩

private theorem eioPureEq {ε α : Type} {a b : α} {s t : World}
    (ok : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hu ha ht => ⟨ha, hu.symm.trans ht⟩)

private theorem eioThrowAbsurd {ε α : Type} {e : ε} {a : α} {s t : World} {P : Prop}
    (ok : (throw e : EIO ε α) s = .ok a t) : P := by
  apply Triple.of_ok ok
  vcgen

end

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
  obtain ⟨_, s₁, opened, h⟩ := eioBindOk h
  cases pinned : ledger.store.authority.lineage with
  | none => rw [pinned] at h; exact eioThrowAbsurd h
  | some lineage =>
    rw [pinned] at h
    obtain ⟨dispatch, s₂, selected, h⟩ := eioBindOk h
    cases dispatch with
    | none => exact eioThrowAbsurd h
    | some dispatch =>
      dsimp only at h
      split at h
      case isFalse =>
        obtain ⟨_, _, impossible, _⟩ := eioBindOk h
        exact eioThrowAbsurd impossible
      rename_i owner
      obtain ⟨⟨identity, assignment, output⟩, s₃, joined, h⟩ := eioBindOk h
      dsimp only at h
      split at h
      case isFalse =>
        obtain ⟨_, _, impossible, _⟩ := eioBindOk h
        exact eioThrowAbsurd impossible
      rename_i exactAssignment
      obtain ⟨bytes, s₄, random, h⟩ := eioBindOk h
      obtain ⟨seen, s₅, observed, h⟩ := eioBindOk h
      split at h
      · rename_i current
        split at h
        case isFalse =>
          obtain ⟨_, _, impossible, _⟩ := eioBindOk h
          exact eioThrowAbsurd impossible
        rename_i matchesRoot
        cases encoded : NamedReceipt.encode current with
        | error e => rw [encoded] at h; exact eioThrowAbsurd h
        | ok receipt =>
          rw [encoded] at h
          obtain ⟨_, _, closed, h⟩ := eioBindOk h
          obtain ⟨rfl, rfl⟩ := eioPureEq h
          have same := eq_of_beq exactAssignment
          subst assignment
          simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at matchesRoot
          exact ⟨lineage, dispatch, identity, output, bytes, current, s₁, s₂, s₃, s₄, s₅,
            rfl, opened, selected, joined, random, observed, closed, eq_of_beq owner,
            rfl, encoded, matchesRoot⟩
      · exact eioThrowAbsurd h

end Hydra.Controller.NamedDelivery.SQLite.Worker
