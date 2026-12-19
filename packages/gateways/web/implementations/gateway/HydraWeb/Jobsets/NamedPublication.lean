module

public import HydraWeb.Jobsets.NamedQueue
public import HydraDeliveryFiles.NamedDelivery.Acknowledgement
public import HydraDelivery.NamedDelivery.Publication
public import HydraDeliverySQLite.NamedDelivery.Registration
public import HydraRegistrySQLite.JobsetRunRegistry

/-! An optional observation for a scheduled historical GET. A positive
worker result remains historical evidence even when the receiving side
cannot be observed. Each successful read covers one selected output. -/

public section

namespace Hydra.Web.Jobsets.NamedPublication

open Lean Hydra.Controller Hydra.Completion Hydra.Jobset
open Hydra.Controller.RealizationHandoff (SelectedIntent)

/-- The deployment authorizes the receiver and supplies a bounded read
of the protected association and its live receiving reference. -/
structure Capability where
  /-- Identity of the destination authorized by the deployment. -/
  receiver : String
  /-- Remaining milliseconds after reading the registration and checkpoint. -/
  reader : Nat → NamedDelivery.Publication.Reader
  /-- One aggregate budget for the receiving observations on this page. -/
  deadlineMs : Nat

/-- Enrich only the checked worker result for the current jobset occurrence. -/
structure Observer where
  deadlineMs : Nat
  read : DurableReceipt → NamedQueue.EvaluationGrant → SelectedIntent →
    (q : NamedResult.Query) → NamedResult.Result q → Nat → BaseIO (Option Jobset.Publication)

/-- Keep the page's primary results and optional activity budget independent
of receiving observations. A deferred observation belongs to just this row. -/
structure Pending where
  finish : Nat → BaseIO Build
  observe : Option (Nat → BaseIO (Option Jobset.Publication)) := none

/-- Only a confirmed observation changes the worker-only message. -/
def display (build : Build) (confirmed : Option Jobset.Publication) : Build :=
  match confirmed with
  | none => build
  | some publication => { build with publication := some publication, message := none }

/-- All worker and activity reads on the page precede the first receiver call. -/
def enrich (deadlineMs : Nat) (pending : Array Pending) (builds : Array Build) : BaseIO (Array Build) := do
  let deadline := (← IO.monoMsNow) + deadlineMs
  builds.mapIdxM fun i build => do
    let some read := pending[i]?.bind (·.observe) | return build
    if (← IO.monoMsNow) ≥ deadline then return build
    let answer ← read deadline
    if (← IO.monoMsNow) ≥ deadline then return build
    return display build answer

/-- Check the actual launch record, including the history epoch. Keep its
original JSON for the issuer comparison, including scheduler fields that
the typed launch binding does not retain. -/
def registration (sqlite database : System.FilePath) (run : DurableReceipt) : IO Json := do
  let some retained ← SQLiteJobsetRunRegistry.lookupExisting sqlite database
      (toJson run.scope).compress.toUTF8 run.triggerId.toUTF8
    | throw (IO.userError "missing named publication registration")
  let some text := String.fromUTF8? retained.binding
    | throw (IO.userError "invalid named publication registration")
  let raw ← IO.ofExcept (Json.parse text)
  let typed : LaunchBinding ← IO.ofExcept (fromJson? raw)
  unless retained.attempt == run.attempt && retained.request == run.request && typed == run.binding do
    throw (IO.userError "named publication registration changed")
  return raw

/-- Recover the exact checkpoint that preceded issuance. The ordinary
gateway reader has already projected the raw citation to work evidence.
Recheck the grant, ordinal and complete output inventory before using it. -/
private def observe (capability : Capability) (sqlite database : System.FilePath)
    (config : NamedQueue.Config) (history scope : String)
    (run : DurableReceipt) (grant : NamedQueue.EvaluationGrant) (intent : SelectedIntent)
    (q : NamedResult.Query) (r : NamedResult.Result q) (deadline : Nat) : IO (Option Jobset.Publication) := do
  unless run.attempt.number == 0 && run.binding.producer.historyEpoch.isSome &&
      intent.origin.attempt == run.attempt && intent.origin.name == q.selection.name &&
      intent.origin.selection == q.selection.output do return none
  let raw ← registration sqlite database run
  let (citation, evidence, registered) ← NamedDelivery.SQLite.Registration.read sqlite database config.ledger
    history scope config.resourceLimits run.scope.1 run.scope.2 run.triggerId run.attempt.invocation
    q.selection.name q.selection.output
  unless registered == raw do return none
  let prior := { intent with evidence := (Json.mkObj [("headlessReport", evidence)]).compress.toUTF8 }
  let (drv, outputs) ← IO.ofExcept
    (NamedQueue.citedReport run grant.authority grant.operation grant.assignment prior)
  let dispatch := r.handle.dispatch
  unless drv == q.derivationPath && outputs == q.outputs &&
      citation.request == q.key.request && citation.generation == q.key.generation &&
      citation.derivation == q.derivationPath && citation.path.all (· == r.evidence.outputPath) &&
      citation.offers.contains ⟨dispatch.operation, dispatch.claimant, dispatch.descriptor⟩ do return none
  let remaining := deadline - (← IO.monoMsNow)
  if remaining == 0 then return none
  let answer ← capability.reader remaining {
    selection := ⟨database.toString, run.scope.1, run.scope.2, run.triggerId,
      toString run.attempt.invocation, q.selection.name, q.selection.output⟩
    attempt := run.attempt.number
    citation, evidence, winner := r.handle, receiver := capability.receiver
    workerPath := some r.evidence.outputPath, registration := some raw }
  let .observed root := answer | return none
  unless root.path == r.evidence.outputPath do return none
  return some ⟨capability.receiver, true, none⟩

/-- Use the registration path, ledger and launch scope opened by the
scheduled service. Optional observation failures do not fail the GET. -/
def bind (capability : Capability) (sqlite database : System.FilePath)
    (config : NamedQueue.Config) (lineage : LedgerLineage) (scope : String) : Observer where
  deadlineMs := capability.deadlineMs
  read := fun run grant intent q r deadline => do
    let action := observe capability sqlite database config lineage.identity scope run grant intent q r deadline
    return (← action.toBaseIO).toOption.join

open NamedDelivery.Publication

/-- The configured index selects a file. The protected event inside it
supplies the full registration and trigger for the subsequent checks. -/
abbrev SelectionKey := String × String × String × List String × String

/-- The gateway provisions one acknowledgement path per selection key. -/
abbrev AckPaths := Std.HashMap SelectionKey System.FilePath

private def lookupAck (paths : AckPaths) (q : Query) : IO (Option Entry) := do
  let s := q.selection
  let some path := paths[(s.project, s.jobset, s.invocation, s.job, s.output)]? | return none
  loadAck path

/-- Check the remaining time again after loading the files. -/
def indexedCall (client : Nat → NamedDelivery.Call) (deadline : Nat) : NamedDelivery.Call :=
  fun request => do
    let now ← IO.monoMsNow
    unless now < deadline do throw (.timeExpired 0 "named publication deadline expired")
    client (deadline - now) request

/-- Indexed reader for the scheduled gateway after configuration. The
transport callback receives the remaining budget at invocation time. -/
def indexedReader (paths : AckPaths) (budget : Nat) (client : Nat → NamedDelivery.Call)
    (remaining : Nat) : Reader := fun q => do
  if remaining == 0 then return .unavailable
  let deadline := (← IO.monoMsNow) + min remaining budget
  reader (lookupAck paths) (indexedCall client deadline) q

end Hydra.Web.Jobsets.NamedPublication
