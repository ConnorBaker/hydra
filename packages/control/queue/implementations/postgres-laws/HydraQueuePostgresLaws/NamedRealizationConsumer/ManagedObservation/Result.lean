module

public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.Result
public import HydraQueuePostgresLaws.NamedRealizationConsumer
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgresLaws.NamedRealizationConsumer.ManagedObservation.PlacementSet

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation

open Hydra.Completion ResourceReservedPostgres Hydra.Agent.Control

open DurableQueue.PostgresAdmission NamedEvaluationMaterialization

open RealizationHandoff (SelectedIntent)

open Std.Do Hydra.WP

set_option experimental.vcgen true

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Evidence : DispatchHandle → Type} {rule : Rule} {limits : Array ResourceReservation.Limit}
  {item : SelectedIntent} {key : Key}

/-- A returned result joins the original grouped observation to a later
successful receipt read. Withheld responses ended at the grouped read. -/
public theorem placementResult_read {decode : ∀ h, ByteArray → Option (Evidence h)}
    {read c history scope s t}
    {o : Observation rule c.limits item key} {result : Option (PlacementResult Evidence o)}
    (ok : readPlacementResult decode read c history scope rule item key s = .ok ⟨o, result⟩ t) :
    ∃ u : Token, Observed read c history scope rule item key o s u ∧
      match (generalizing := false) result with
      | none => (∀ i g, o.winner = some (i, g) → o.entry ≠ .terminal g.row.assignment .succeeded) ∧ u = t
      | some r =>
        r.grant.row.call = callAt (o.inputs r.index).call r.grant.row.assignment ∧
        r.grant.row.call.key = key ∧
        r.grant.row.call.operation = (o.inputs r.index).call.operation ∧
        r.grant.row.call.request.claimant = (o.inputs r.index).call.request.claimant ∧
        Recorded decode (resultReader read c) item r.grant.row.call r.grant.row.assignment u r.evidence t := by
  apply Triple.of_ok ok
  unfold readPlacementResult
  vcgen
  · rename_i u hobs hwin hsig htok
    have noneWin : o.winner = none := by cases h : o.winner <;> simp [h] at hwin; rfl
    cases hsig
    exact ⟨u, observedGroup hobs, (fun _ _ h => by rw [noneWin] at h; cases h), htok⟩
  · rename_i u hobs i grant chosen hwin hsucc u' hread res hres hsig htok
    obtain ⟨same, address, _, opEq, clEq, _, _⟩ := o.unique chosen
    subst hres htok
    cases hsig
    exact ⟨u, observedGroup hobs, same, address, opEq, clEq, recorded hread⟩
  · rename_i u hobs i grant chosen hwin hnot hsig htok
    cases hsig
    refine ⟨u, observedGroup hobs, fun i' g' h => ?_, htok⟩
    rw [chosen] at h
    cases h
    exact hnot

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
