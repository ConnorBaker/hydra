module

public import HydraQueuePostgres.RegistrationAdmission.Identity
public import HydraCompletionApi.ReservedEvidence
public import HydraWorker.LaunchDescriptor.NamedCapacity
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm

open Hydra.Completion Hydra.Agent

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Assembly supplies both projections from one managed pool reopened on
the guarded transaction. The route checks the configured worker, current
activation and availability separately from the original enrollment. -/
public structure Target where
  worker : String
  claimant : UInt64
  /-- Service policy shared by admission and held visits. -/
  supports : LaunchDescriptor.Expected → Bool
  available : IO (LiveAdmission.Routes UInt64 UInt64 String)
  attach : Tx → IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray ×
    IO (Array ResourceReservation.Load))

/-- Only first proposals accepted by the configured worker policy. -/
public def Target.accepts (target : Target) (call : Call) : Bool := Id.run do
  if isEvaluationRequest call.key.request || call.request.expected.isSome ||
      call.request.claimant != target.claimant then return false
  let .ok (_, work) := LaunchDescriptor.NamedCapacity.interpret call.request.descriptor | return false
  return target.supports work

/-- Preserve the same placement and worker when recovering a pending
proposal on a different page. -/
public def Target.port (target : Target) (source writer : Tx) (c : Identity.Config)
    (limit : Nat) : RegistrationAdmission.Port :=
  let s := Identity.scope source writer c .managedWarm
  let tx := Identity.ledger writer s
  let read := Identity.read source c
  { page := PostgresRegistration.Cursor.page tx s read limit
    check := fun call => do
      unless target.accepts call do return false
      let some item ← Enrollment.recover tx s call | return false
      unless item.worker == target.worker do return false
      unless ← (PostgresAdmission.port tx s read limit (fun _ => some item)).check call do return false
      return (← target.available) call }

/-- Even after reservation, a returned grant result requires the retained
expectation, original point check and route observation, in order. This
says nothing about the route remaining available through the grant. -/
public theorem Target.granted {target : Target} {source writer c limit}
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray} {call : Call} {a b result}
    (ok : ((target.port source writer c limit).guardedUsing store).grant
      call.key call.operation call.request a = .ok result b) :
    let s := Identity.scope source writer c .managedWarm
    let tx := Identity.ledger writer s
    target.accepts call ∧ ∃ item u v ready w,
      Enrollment.recover tx s call a = .ok (some item) u ∧ item.worker = target.worker ∧
      (PostgresAdmission.port tx s (Identity.read source c) limit (fun _ => some item)).check
        call u = .ok true v ∧ target.available v = .ok ready w ∧ ready call ∧
      store.grant call.key call.operation call.request w = .ok result b := by
  obtain ⟨w, checked, sent⟩ := RegistrationAdmission.Port.grantedUsing (call := call) ok
  simp only [port] at checked
  split at checked
  case isFalse => cases checked
  rename_i accepted
  obtain ⟨opt, u, saved, rest⟩ := EST.bind_ok.mp checked
  obtain _ | item := opt
  · cases rest
  simp only at rest
  split at rest
  case isFalse => cases rest
  rename_i worker
  obtain ⟨valid, v, point, last⟩ := EST.bind_ok.mp rest
  cases valid
  · cases last
  simp only [↓reduceIte] at last
  obtain ⟨ready, _, route, done⟩ := EST.bind_ok.mp last
  cases routeOk : ready call <;> rw [routeOk] at done
  · cases done
  cases done
  exact ⟨by simpa using accepted, item, u, v, ready, w, saved, by simpa using worker, point,
    route, by assumption, sent⟩

-- Both admission profiles recover the same protected caller before
-- attaching the fleet-wide store and reading its resource vector.
private def runAttached (source writer : Tx) (c : Identity.Config)
    (attach : Tx → IO (ReservedEvidenceStore UInt64 UInt64 String ByteArray ×
      IO (Array ResourceReservation.Load)))
    (service : RegistrationAdmission.Port) (routes : IO (LiveAdmission.Routes UInt64 UInt64 String))
    (id : String) (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit)
    (eligibility : Option RegistrationAdmission.Eligibility) : IO AdmissionLoop.Exit := do
  let s := Identity.scope source writer c .managedWarm
  let tx := Identity.ledger writer s
  let guarded := Enrollment.ledger tx s
  s.binding.verify
  discard <| PostgresRegistration.Cursor.observe tx s
  let journal ← PostgresGrantProposalJournal.recoverWith guarded (journalName s)
  let (authority, capacity) ← attach guarded
  let some pin := authority.lineage | throw (IO.userError "missing managed warm history")
  unless pin.identity == c.pin.identity && pin.domain == c.pin.domain do
    throw (IO.userError "changed managed warm history")
  pin.verify
  RegistrationAdmission.runUsing service journal authority (Capacity.observeLoads capacity)
    routes id planner observe eligibility

/-- Read one bounded registration page and recover pending calls from the
same protected caller. Both fresh and resumed grants recheck the retained
worker, exact source entry and availability after reserve. An observation
does not replace the worker's authoritative activation check at launch. -/
public def runOnce (source writer : Tx) (c : Identity.Config) (target : Target)
    (limit : Nat) (id : String)
    (planner : Hydra.Scheduler.Snapshot → IO (Except String Hydra.Scheduler.Snapshot.Plan))
    (observe : Array (AdmissionLoop.Observation UInt64 UInt64 String) → IO Unit)
    (eligibility : Option RegistrationAdmission.Eligibility := none) : IO AdmissionLoop.Exit := do
  unless c.policy = eligibility.bind (·.policy) ∧
      c.policy.all (fun p => p.worker == target.worker && p.claimant == target.claimant) do
    throw (IO.userError "managed admission check differs from registration policy")
  unless c.scopes.isEmpty && 0 < limit && limit ≤ 256 && !id.trimAscii.isEmpty &&
      !target.worker.trimAscii.isEmpty do
    throw (IO.userError "invalid managed warm admission scope")
  let service := target.port source writer c limit
  let routes := do
    let ready ← target.available
    return fun call => ready call && target.accepts call
  runAttached source writer c target.attach service routes id planner observe eligibility

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm
