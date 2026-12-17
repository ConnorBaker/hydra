module

public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Decode the successful placement of a separately authenticated registered
child. Group observation and receipt recovery are ordered reads of one
protected history. The caller supplies a decoder indexed by dispatch. -/

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation

open Hydra.Completion ResourceReservedPostgres Hydra.Agent.Control
open DurableQueue.PostgresAdmission NamedEvaluationMaterialization
open RealizationHandoff (SelectedIntent)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Evidence : DispatchHandle → Type} {rule : Rule} {limits : Array ResourceReservation.Limit}
  {item : SelectedIntent} {key : Key}

/-- The exact dispatch that indexes the decoded result is the one that won,
even when an earlier preference was refused. -/
public structure PlacementResult (Evidence : DispatchHandle → Type)
    (o : Observation rule limits item key) where
  /-- Original position in the complete enrollment. -/
  index : Fin rule.placements.size
  /-- The winning operation, assignment and charge at the grouped read. -/
  grant : Decision.Grant
  /-- The group identifies this exact index and grant. -/
  chosen : o.winner = some (index, grant)
  /-- The initial assignment succeeded at the grouped read. -/
  success : o.entry = .terminal 0 .succeeded
  /-- The decoder result for the enrolled dispatch at this index. -/
  evidence : Evidence (dispatch (o.inputs index).call 0)

/-- Both registration and receipt reads must use the same read-only port.
A write request fails before reaching the supplied reader. -/
public def resultReader (read : String → IO String) (c : Identity.Config) : Reader :=
  let tx : Sql.Postgres.Transaction := fun sql ro => do
    unless ro do throw (IO.userError "write during placement observation")
    read sql
  ⟨tx, tx, c⟩

/-- Preserve unassigned, refused and unsuccessful comparisons. After an
observed success, a missing or changed decision is an error. -/
public def readPlacementResult (decode : ∀ h, ByteArray → Option (Evidence h))
    (read : String → IO String) (c : Identity.Config) (history scope : String)
    (r : Rule) (expected : SelectedIntent) (k : Key) :
    IO (Σ o : Observation r c.limits expected k, Option (PlacementResult Evidence o)) := do
  let o ← observe read c history scope r expected k
  if success : o.entry = .terminal 0 .succeeded then
    let some ⟨(i, grant), chosen⟩ := o.winner.attach
      | throw (IO.userError "missing successful placement")
    let some result ← readResult decode (resultReader read c) expected (o.inputs i).call 0
      | throw (IO.userError "missing successful placement receipt")
    return ⟨o, some ⟨i, grant, chosen, success, result⟩⟩
  else
    return ⟨o, none⟩

/-- A returned result joins the original grouped observation to a later
successful receipt read. Withheld responses ended at the grouped read. -/
public theorem placementResult_read {decode : ∀ h, ByteArray → Option (Evidence h)}
    {read c history scope s t}
    {o : Observation rule c.limits item key} {result : Option (PlacementResult Evidence o)}
    (ok : readPlacementResult decode read c history scope rule item key s = .ok ⟨o, result⟩ t) :
    ∃ u : Token, Observed read c history scope rule item key o s u ∧
      match (generalizing := false) result with
      | none => o.entry ≠ .terminal 0 .succeeded ∧ u = t
      | some r =>
        r.grant.row.call = (o.inputs r.index).call ∧ r.grant.row.call.key = key ∧
        r.grant.row.assignment = 0 ∧ (o.views r.index).charged = some r.grant.held ∧
        Recorded decode (resultReader read c) item (o.inputs r.index).call 0 u r.evidence t := by
  unfold readPlacementResult at ok
  obtain ⟨seen, u, first, ok⟩ := EST.bind_ok.mp ok
  split at ok
  · cases pick : seen.winner.attach with
    | none => rw [pick] at ok; contradiction
    | some v =>
      obtain ⟨⟨i, grant⟩, chosen⟩ := v
      rw [pick] at ok
      obtain ⟨_ | result, _, receipt, ok⟩ := EST.bind_ok.mp ok
      · contradiction
      cases ok
      obtain ⟨same, address, _, assignment, charge, _⟩ := o.unique chosen
      exact ⟨_, observedGroup first, same, address, assignment, charge, recorded receipt⟩
  · cases ok
    exact ⟨_, observedGroup first, by assumption, rfl⟩

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
