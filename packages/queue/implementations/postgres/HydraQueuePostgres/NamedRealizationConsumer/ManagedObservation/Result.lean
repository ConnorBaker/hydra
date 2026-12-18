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
  unfold readPlacementResult at ok
  obtain ⟨seen, u, first, ok⟩ := EST.bind_ok.mp ok
  cases pick : seen.winner.attach with
  | none =>
    rw [pick] at ok
    cases ok
    have noneWin : o.winner = none := by
      cases h : o.winner <;> simp [h] at pick; rfl
    exact ⟨_, observedGroup first, ⟨(fun _ _ h => by rw [noneWin] at h; cases h), rfl⟩⟩
  | some v =>
    obtain ⟨⟨i, grant⟩, chosen⟩ := v
    rw [pick] at ok
    dsimp only at ok
    split at ok
    · rename_i success
      obtain ⟨_ | result, _, receipt, ok⟩ := EST.bind_ok.mp ok
      · contradiction
      cases ok
      obtain ⟨same, address, _, opEq, clEq, _, _⟩ := o.unique chosen
      exact ⟨_, observedGroup first, same, address, opEq, clEq, recorded receipt⟩
    · rename_i notSucc
      cases ok
      refine ⟨_, observedGroup first, ⟨fun i' g' h => ?_, rfl⟩⟩
      rw [chosen] at h
      cases h
      exact notSucc

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
