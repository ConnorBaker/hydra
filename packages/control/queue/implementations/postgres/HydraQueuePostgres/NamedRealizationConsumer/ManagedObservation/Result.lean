module

public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation
public import HydraQueuePostgres.NamedRealizationConsumer.ManagedObservation.PlacementSet

/-! Decode the successful placement of a separately authenticated registered
child. Group observation and receipt recovery are ordered reads of one
protected history. The caller supplies a decoder indexed by dispatch. -/

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation

open Hydra.Completion ResourceReservedPostgres Hydra.Agent.Control

open DurableQueue.PostgresAdmission NamedEvaluationMaterialization

open RealizationHandoff (SelectedIntent)

variable {Evidence : DispatchHandle → Type} {rule : Rule} {limits : Array ResourceReservation.Limit}
  {item : SelectedIntent} {key : Key}

/-- The exact dispatch that indexes the decoded result is the winning
assignment, including after unused retirement and replanning. -/
public structure PlacementResult (Evidence : DispatchHandle → Type)
    (o : Observation rule limits item key) where
  /-- Original position in the complete enrollment. -/
  index : Fin rule.placements.size
  /-- The winning operation, assignment and charge at the grouped read. -/
  grant : Decision.Grant
  /-- The group identifies this exact index and grant. -/
  chosen : o.winner = some (index, grant)
  /-- The winning assignment succeeded at the grouped read. -/
  success : o.entry = .terminal grant.row.assignment .succeeded
  /-- The decoder result for the winning dispatch at this index. -/
  evidence : Evidence (dispatch grant.row.call grant.row.assignment)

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
  match o.winner.attach with
  | none => return ⟨o, none⟩
  | some ⟨(i, grant), pick⟩ =>
    if success : o.entry = .terminal grant.row.assignment .succeeded then
      let some result ← readResult decode (resultReader read c) expected grant.row.call grant.row.assignment
        | throw (IO.userError "missing successful placement receipt")
      return ⟨o, some ⟨i, grant, pick, success, result⟩⟩
    else
      return ⟨o, none⟩

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
