module

public import HydraAdmission.RetiringAdmission
import HydraFoundation.Hex
public import Lean.Data.Json.Basic
import Lean.Data.Json.FromToJson.Basic

/-! Public observations of scheduler advice and reservation authority. The
report omits grant payloads and raw errors. Observation loss has no bearing on
the existence, current assignment, or settlement of an execution. -/

public section

namespace Hydra.Controller.AdmissionReport

open Hydra.Completion
open Hydra.Scheduler (Snapshot)
open Lean (Json toJson)

private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String
private abbrev Fields := List (String × Json)

inductive PlannerMode where
  | inline
  | forecastConfigured
  | remote

private def PlannerMode.name : PlannerMode → String
  | .inline => "inline"
  | .forecastConfigured => "forecastConfigured"
  | .remote => "remote"

private def effectName : Hydra.Scheduler.PhaseAdvice.Effect → String
  | .unavailable => "unavailable"
  | .declined => "declined"
  | .preserved => "preserved"
  | .changed => "changed"

private def kindName : Snapshot.Kind → String
  | .evaluation => "evaluation"
  | .realization => "realization"

private def callFields (call : Call) : Fields := [
  ("request", toJson (toString call.key.request)),
  ("generation", toJson (toString call.key.generation)),
  ("operation", toJson (toString call.operation))]

private def status (name : String) : Fields := [("status", toJson name)]

private def receiptFields (receipt : GrantRecovery.Receipt) : Fields :=
  match receipt with
  | .granted assignment => status "grantReceipt" ++ [("assignment", toJson (toString assignment))]
  | .rejected => status "rejectedReceipt"

private def grantFields : GrantRecovery.Result → Fields
  | .recorded receipt => receiptFields receipt
  | .conflict => status "bindingConflict"
  | .claimantMismatch => status "claimantMismatch"

private def settlementName : Option (Except IO.Error GrantProposalJournal.Settlement) → Option String
  | none => none
  | some (.error _) => some "uncertain"
  | some (.ok .settled) => some "settled"
  | some (.ok .unknown) => some "unknown"
  | some (.ok .conflict) => some "conflict"
  | some (.ok .notRecorded) => some "notRecorded"

private def recoveryFields : PreparedGrant.ReceiptRecovery → Fields
  | .journalReadFailed _ => status "journalUnavailable"
  | .unprepared => status "unprepared"
  | .preparationConflict => status "preparationConflict"
  | .historicalReceipt receipt => receiptFields receipt ++ [("source", toJson "journal")]
  | .lookedUp reply settlement =>
    (match reply with
      | .error _ => status "receiptUnavailable"
      | .ok none => status "receiptNotObserved"
      | .ok (some result) => grantFields result) ++
      [("source", toJson "authority"), ("journalSettlement", toJson (settlementName settlement))]

private def submissionFields (call : Call) : PreparedGrant.Result call → Fields
  | .preparationUncertain _ => status "preparationUncertain"
  | .preparationConflict => status "preparationConflict"
  | .historicalReceipt receipt => receiptFields receipt ++ [("source", toJson "journal")]
  | .submitted attempt settlement =>
    (match attempt.result with
      | .error _ => status "submissionUncertain"
      | .ok .reservationRefused => status "capacityRefused"
      | .ok (.grant result) => grantFields result) ++
      [("source", toJson "authority"), ("journalSettlement", toJson (settlementName settlement))]

private def deferralName : AdmissionLoop.Deferral → String
  | .policy => "policy"
  | .pendingCall => "pendingCall"
  | .earlierCandidate => "earlierCandidate"

private def authorityFields : AdmissionLoop.Observation UInt64 UInt64 String → Fields
  | .recovered call receipt => [("stage", toJson "recovery")] ++ callFields call ++ recoveryFields receipt
  | .submission call result => [("stage", toJson "submission")] ++ callFields call ++ submissionFields call result
  | .deferred call reason => [("stage", toJson "authorization"), ("reason", toJson (deferralName reason))] ++
      callFields call ++ status "deferred"
  | .authorizationFailed call _ => [("stage", toJson "authorization")] ++ callFields call ++ status "authorizationUncertain"
  | .pendingReadFailed _ => status "inventoryUnavailable"
  | .candidateReadFailed _ => status "candidatesUnavailable"
  | .interrupted => status "interrupted"

private def retirementFields : ProposalRetirement.Observation → Fields
  | .comparison result => grantFields result
  | .retired => status "retired"
  | .conflict => status "bindingConflict"

private def retirementEvent : RetiringAdmission.Event → Fields
  | .observed call reply => [("stage", toJson "retirementLookup")] ++ callFields call ++
    (match reply with
      | .error _ => status "retirementUnavailable"
      | .ok none => status "retirementNotObserved"
      | .ok (some seen) => retirementFields seen)
  | .policyFailed call _ => [("stage", toJson "withdrawalPolicy")] ++ callFields call ++ status "policyUnavailable"
  | .withdrawal call reply => [("stage", toJson "withdrawal")] ++ callFields call ++
    (match reply with
      | .error _ => status "withdrawalUncertain"
      | .ok .declined => status "withdrawalDeclined"
      | .ok (.observed seen) => retirementFields seen)

/-- A diagnostic producer for one reconciler process. The authority label
must be shared by consumers joining these events with the same durable grant
scope. The session label distinguishes repeated snapshot IDs across processes. -/
structure Session where
  private mk ::
  private authority : String
  private pool : String
  private sessionId : String
  private mode : PlannerMode
  private planning : IO.Ref (Array Json)

def Session.open (authority pool : String) (mode : PlannerMode) : IO Session := do
  let sessionId := Hydra.Hex.encode (← IO.getRandomBytes 16)
  pure ⟨authority, pool, sessionId, mode, ← IO.mkRef #[]⟩

private def Session.event (session : Session) (sweep : Nat) (kind : String) (fields : Fields) : Json :=
  Json.mkObj ([("version", toJson (1 : Nat)), ("event", toJson kind), ("authority", toJson session.authority),
    ("pool", toJson session.pool), ("session", toJson session.sessionId), ("sweep", toJson (toString sweep))] ++ fields)

private def selectionRow (bound : Planning.BoundSelection UInt64 UInt64 String) : Json :=
  let selection := bound.selection
  Json.mkObj (callFields bound.call ++ [("kind", toJson (kindName selection.kind)),
    ("alternative", toJson selection.alternative.id), ("machine", toJson selection.alternative.machine),
    ("charges", toJson (selection.alternative.charges.map toString))])

private def resourceRow (resource : Snapshot.Resource) : Json :=
  Json.mkObj [("name", toJson resource.name), ("limit", toJson (toString resource.limit)),
    ("held", toJson (toString resource.held))]

/-- Queue a diagnostic after checking the advice against the original offers.
An empty selection is valid advice. A rejected or unavailable reply carries
no selections, and a remote parent snapshot can contain work outside the
planner's window. Elapsed time includes any comparison and local validation.
Phase advice describes the proposed batch only. A change can select another
offer on the same machine and does not establish a grant or a speedup. -/
def Session.observePlanning (session : Session) (sweep : BaseIO Nat) :
    Planning.Observer UInt64 UInt64 String String := fun observed => do
  let snapshot := observed.snapshot
  let fields : Fields := [("snapshot", toJson snapshot.id), ("mode", toJson session.mode.name),
    ("readyRequests", toJson snapshot.requests.size),
    ("elapsedMs", toJson observed.elapsedMilliseconds), ("resources", toJson (snapshot.resources.map resourceRow))]
  let outcome := match observed.result with
    | .ok selections =>
      status "proposed" ++ [("selections", toJson (selections.map selectionRow))] ++
        observed.phaseAdvice.toList.map (fun effect => ("phaseAdvice", toJson (effectName effect)))
    | .error (.plannerIO _) => status "plannerUnavailable"
    | .error (.plannerRejected _) => status "plannerError"
    | .error (.invalidPlan _) => status "invalidPlan"
    | .error (.missingBinding ..) => status "missingBinding"
  let sweep ← sweep
  session.planning.modify fun events =>
    let fields := ("batch", toJson events.size) :: fields ++ outcome
    events.push (session.event sweep "planning" fields)

def writeStdout (line : String) : IO Unit := do
  let stdout ← IO.getStdout
  stdout.putStrLn line
  stdout.flush

/-- Drain buffered diagnostics after the sweep's effects. Output failure loses
diagnostics and cannot cause a submission or change an authority's reply. -/
def Session.finish (session : Session) (sweep : Nat)
    (admission : Array (AdmissionLoop.Observation UInt64 UInt64 String))
    (retirement : Array RetiringAdmission.Event := #[])
    (writeLine : String → IO Unit := writeStdout) : BaseIO Unit := do
  let planning ← session.planning.modifyGet fun events => (events, #[])
  let _ ← (do
    for event in planning do writeLine event.compress
    for event in retirement do
      writeLine (session.event sweep "admission" (retirementEvent event)).compress
    for event in admission do
      writeLine (session.event sweep "admission" (authorityFields event)).compress).toBaseIO

end Hydra.Controller.AdmissionReport
