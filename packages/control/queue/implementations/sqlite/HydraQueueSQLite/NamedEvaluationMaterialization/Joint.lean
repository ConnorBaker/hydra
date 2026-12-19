module

public import HydraQueueNix.NamedPlacement.Joint
public import HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import all HydraQueueSQLite.DurableQueue.Selection
import HydraQueue.DurableQueue.EnrollmentPlacements
import HydraRegistrySQLite.JobsetRunRegistry
import HydraCompletionSQLite.History
import HydraEvaluation.IetsInventoryProfile.Binding
public import HydraFoundation.Config

/-! One protected producer and a fixed policy, using the ordinary
materializer's streaming, checkpoint and registration machinery. -/

namespace Hydra.Controller.NamedEvaluationMaterialization

open Lean (Json toJson fromJson? FromJson)
open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)

/-- Disjoint selection encodings prevent an old reader from silently
interpreting a family as independent scalar authorizations. -/
public inductive SelectionConfig where
  | scalar (config : Config)
  | joint (policy : Joint.Policy) (reportPage : Option Nat)

public instance : FromJson SelectionConfig where
  fromJson? json := Hydra.Config.decodeObj json fun obj =>
    (Hydra.Config.field (α := Json) obj "selections").andThen fun raw =>
      if raw.getArr?.isOk then
        .scalar <$> Hydra.Config.Validate.ofExcept (fromJson? json)
      else
        (Hydra.Config.Validate.ofExcept (fromJson? (α := Joint.Policy) raw)).andThen fun policy =>
          (fun _ reportPage => .joint policy reportPage) <$>
            Hydra.Config.Validate.guard
              (raw == toJson policy &&
                obj.toList.all (fun (k, _) => k == "selections" || k == "reportPage"))
              "unexpected joint selection fields" <*>
            match obj.get? "reportPage" with
            | none => .ok none
            | some value => some <$> Hydra.Config.Validate.ofExcept (fromJson? value)

namespace Joint

private def matching (policy : Policy) (work : Descriptor) : Array Rule :=
  policy.joint.filter fun rule => rule.authority == work.authority && rule.profile == work.profile

-- Only the original scheduled producer is supported. Require the same
-- placement before reading a page and before releasing a checked citation.
private def check (sqlite : System.FilePath) (source : RegistrationSource) (limits : Array Limit)
    (target : Option Target) (grant : RecordedGrant) (rules : Array Rule) : IO Unit := do
  let some (_, run) ← SQLiteJobsetRunRegistry.byInvocationUsing (source.read sqlite) grant.call.key.request
    | throw (IO.userError "missing protected joint enrollment")
  let work ← IO.ofExcept (NamedCapacity.interpret grant.call.request.descriptor)
  let enrollment ← DurableQueue.SQLiteSelection.json run.binding
  let .single _ ← IO.ofExcept (EvaluationEnrollment.Schedule.decode enrollment)
    | throw (IO.userError "joint enrollment requires one scheduled evaluator")
  let selected ← IO.ofExcept (Hydra.Config.decodeObj enrollment (Hydra.Config.field (α := Json) · "selections"))
  unless work.requiresAuthority && run.attempt == work.attempt &&
      run.attempt == ⟨grant.call.key.request, grant.call.key.generation⟩ &&
      selected == toJson (Policy.mk rules target) && !rules.isEmpty &&
      DurableQueue.hasExactOffer (← DurableQueue.placements (.named limits) run.binding (some run.attempt))
        grant.call do
    throw (IO.userError "joint selection differs from protected evaluator enrollment")

/-- Retain the original queue pin for the whole grant. No scalar path
is tried on a failed joint visit. -/
public def openRounds (sqlite ledger registrations : System.FilePath) (pool : String)
    (store : ResourceReservation.Store) (limits : Array Limit) (maximumEvaluation : UInt64)
    (batch : Nat) (policy : Policy) (reportPage : Option Nat)
    (resolve : String → Option (Endpoint StartFailure)) : IO (Nat → IO Round) := do
  let width := reportPage.getD 32
  unless 0 < width && width ≤ maxReportPage do throw (IO.userError "invalid joint report page size")
  openRoundsUsing sqlite ledger registrations pool store limits maximumEvaluation batch true (validate policy)
    (policy.joint.all (fun rule => (resolve rule.authority).isSome)) policy.bytes width
    (fun source journal registry =>
      advanceUsing sqlite source store resolve journal registry width (matching policy)
        (check sqlite source limits policy.target) select (fun rules grant => evidence rules grant.assignment))

private def selectedItem (items : Array (RealizationHandoff.SelectedIntent × Key))
    (attempt : Journal.Attempt) (rule : Rule) : Except String (RealizationHandoff.SelectedIntent × Key) := do
  let [(item, key)] := items.toList.filter fun (item, _) =>
      item.origin.attempt == attempt && item.origin.name == rule.name && item.origin.selection == rule.selection
    | throw "expected one registered joint selection"
  return (item, key)

/-- A registry insert alone is insufficient. Read the retained policy,
scheduled evaluator grant, first positive journal row, registration and
acknowledged coverage at this exact ordinal. -/
public def readJob (sqlite registrations ledger : System.FilePath) (history scope : String)
    (limits : Array Limit) (policy : Policy) (attempt : Journal.Attempt) (rule : Rule) :
    IO (RealizationHandoff.SelectedIntent × Key × Iets.Job) := do
  IO.ofExcept (validate policy)
  unless rule ∈ policy.joint ∧ attempt.invocation < DurableQueue.firstRealization do
    throw (IO.userError "unrequested joint selection")
  let (lineage, source) ← DurableQueue.SQLiteSelection.pins sqlite registrations ledger history scope limits
  let some (_, run) ← SQLiteJobsetRunRegistry.byInvocationUsing (source.read sqlite) attempt.invocation
    | throw (IO.userError "unknown joint evaluator enrollment")
  unless run.attempt = attempt do throw (IO.userError "wrong joint evaluator attempt")
  let grant ← DurableQueue.SQLiteSelection.evaluator sqlite ledger lineage limits attempt run.binding
  let work ← IO.ofExcept (NamedCapacity.interpret grant.call.request.descriptor)
  let .none ← IO.ofExcept (IetsInventoryProfile.ofBinding work.profileBinding)
    | throw (IO.userError "expected ordinary Iets reports")
  let rules := matching policy work
  check sqlite source limits policy.target grant rules
  unless rule ∈ rules do throw (IO.userError "joint producer changed")
  let items ← source.items sqlite grant
  let (item, key) ← IO.ofExcept (selectedItem items attempt rule)
  unless key.generation == 0 && DurableQueue.firstRealization ≤ key.request do
    throw (IO.userError "wrong joint realization key")
  let context : SQLite.Scope := ⟨lineage, policy.bytes⟩
  let job ← DurableQueue.SQLiteSelection.positive sqlite ledger context grant rule.name item.ordinal
  let report : Report := ⟨attempt, ⟨grant.call, work.source, work.authority⟩, item.ordinal, rule.name, job⟩
  let expected ← IO.ofExcept (render rule grant.assignment report)
  unless expected == item.evidence do throw (IO.userError "joint registration changed")
  let checkpoint ← SQLite.position sqlite ledger context grant
  let required ← SQLite.saved sqlite ledger context grant checkpoint
  unless receipt item key ∈ required do throw (IO.userError "missing joint coverage receipt")
  SQLite.checked (SQLite.covered required (items.map fun (i, k) => receipt i k))
  return (item, key, job)

public def read (sqlite registrations ledger : System.FilePath) (history scope : String)
    (limits : Array Limit) (policy : Policy) (attempt : Journal.Attempt) (rule : Rule) :
    IO (RealizationHandoff.SelectedIntent × Key) := do
  let (item, key, _) ← readJob sqlite registrations ledger history scope limits policy attempt rule
  return (item, key)

end Joint

end Hydra.Controller.NamedEvaluationMaterialization
