import HydraDirect.Controller
import HydraEvaluationLaws.RealizationHandoff
import HydraRegistry.RealizationHandoff
import HydraRegistryLaws.ReconciliationTrace
import Std.Sync.Mutex

/- Run with `lake env lean --run lean-tests/gateways/RealizationHandoff.lean`.
The test supplies reference stores in one process and exercises independent
evaluation, registration recovery, and realization. -/

open Hydra.Completion
open Hydra.Controller
open Hydra.Controller.RealizationHandoff
open Hydra.Evaluation
open Hydra.Evaluator
open Hydra.Evaluator.Ingestion

deriving instance DecidableEq for InputObservation
deriving instance DecidableEq for Hydra.Realization.Citation

private structure EvaluationRequest where
  occurrence : Nat
  deriving DecidableEq

private abbrev Citation := Hydra.Realization.Citation Nat Nat String String (List String) String Iets.Job

private structure RealizationEvidence where
  citation : Citation
  destination : String
  deriving DecidableEq

private abbrev Table := ReportTable Nat String String Iets.Job Iets.Diagnostic Outcome

private def check (message : String) (result : Bool) : IO Unit :=
  unless result do throw (IO.userError message)

private def storeOf {Descriptor : Type} [DecidableEq Descriptor]
    (state : Std.Mutex (GrantRecovery.State Nat Nat Descriptor)) :
    RecoverableStore Nat Nat Descriptor where
  reserve key := state.atomically (modify (·.reserve key))
  grant key operation request := state.atomically (modifyGet (·.grant key operation request))
  dispatch key := state.atomically do return (← get).pendingDispatch key
  resolve key claimant assignment outcome :=
    state.atomically (modifyGet (·.resolve key claimant assignment outcome))
  read key := state.atomically do return (← get).authority.read key

private def discover {Descriptor : Type} (store : RecoverableStore Nat Nat Descriptor)
    (key : Key) : DispatchDiscovery :=
  ⟨do return if (← store.dispatch key).isSome then #[key] else #[]⟩

private def evaluationKey : Key := ⟨1, 0⟩
private def realizationKey : Key := ⟨2, 0⟩
private def selected : Hydra.Scheduler.Selection := ⟨["packages", "hello"], "out"⟩
private def source : InputObservation Nat String String := ⟨17, "revision-a", "invocation-17"⟩
private def report : Iets.Job := ⟨"derivation:test-17", #[("out", none)]⟩

private def record (inbox : Std.Mutex Table) : IO OfferDisposition :=
  inbox.atomically (modifyGet (·.offer selected.name (.ok report)))

private def journalOf (inbox : Std.Mutex Table) : Journal Citation where
  observe := do
    let table ← inbox.atomically get
    let history : MembershipHistory Nat Nat String String (List String) Iets.Job Iets.Diagnostic :=
      fun invocation => if invocation = source.id then some table.interpret.result else none
    let eligible (job : Iets.Job) (output : String) := job.outputs.any fun entry => entry.1 == output
    return (Hydra.Realization.Citation.fromHistory history eligible source.id
      selected.name selected.output).toArray

private def registrationOf (registrations : Std.Mutex (Option (Citation × Key))) :
    Registration Citation where
  ensure citation := registrations.atomically do
    match ← get with
    | none =>
      set (some (citation, realizationKey))
      return realizationKey
    | some (previous, key) =>
      if previous = citation then return key
      throw (IO.userError "conflicting citation in the fixture's single registration scope")

def main : IO Unit := do
  let evalState ← Std.Mutex.new (GrantRecovery.State.empty : GrantRecovery.State Nat Nat EvaluationRequest)
  let realizeState ← Std.Mutex.new (GrantRecovery.State.empty : GrantRecovery.State Nat Nat Citation)
  let evalStore := storeOf evalState
  let realizeStore := storeOf realizeState
  let inbox ← Std.Mutex.new (ReportTable.initial source : Table)
  let registrations ← Std.Mutex.new (none : Option (Citation × Key))
  let registration := registrationOf registrations
  let accepted ← IO.Promise.new (α := Bool)
  let terminalGate ← IO.Promise.new (α := Unit)
  let hint ← IO.mkRef false
  let destination ← IO.mkRef (none : Option RealizationEvidence)
  let realizationCalls ← IO.mkRef (0 : Nat)

  let .ok #[] ← recover (journalOf inbox) registration
    | throw (IO.userError "registered a realization before observing an accepted report")
  evalStore.reserve evaluationKey
  let grant ← evalStore.grant evaluationKey 13 ⟨4, none, ⟨source.id⟩⟩
  check "evaluation grant installed" (grant == .recorded (.granted 0))
  let evaluation ← BaseIO.asTask (prio := .dedicated) do
    Reconcile.run (discover evalStore evaluationKey) evalStore 1
      (fun _ dispatch => do
        let offered ← if dispatch.descriptor.occurrence == source.id then record inbox else pure .conflict
        hint.set true
        accepted.resolve (decide (offered = .inserted))
        IO.wait terminalGate.result!
        inbox.atomically (modify (·.finish .failed))
        throw (IO.userError "late evaluator failure"))
      (fun _ _ (_ : Unit) => pure true)

  try
    check "first positive report was accepted" (← IO.wait accepted.result!)
    check "a wakeup was available to lose" (← hint.get)
    hint.set false
    let .open ← inbox.atomically (do return (← get).phase)
      | throw (IO.userError "evaluation finished before realization was registered")

    let uncertainRegistration : Registration Citation := ⟨fun citation => do
      let _ ← registration.ensure citation
      throw (IO.userError "lost reply after registration commit")⟩
    let .ok #[(uncertainCitation, .error (.userError "lost reply after registration commit"))] ←
        recover (journalOf inbox) uncertainRegistration
      | throw (IO.userError "individual uncertain registration was lost")
    let .ok #[(citation, .ok key)] ← recover (journalOf inbox) registration
      | throw (IO.userError "fresh sweep failed to recover registration")
    let expected : Citation := ⟨source.id, source, selected.name, selected.output, report⟩
    check "recovery kept the exact citation and generation"
      (key == realizationKey && decide (citation = expected ∧ citation = uncertainCitation) &&
        decide ((← registrations.atomically get) = some (citation, key)))
    check "registration alone did not create dispatch authority"
      ((← realizeStore.dispatch key).isNone)

    realizeStore.reserve key
    check "a subsequent scheduler granted the cited realization"
      ((← realizeStore.grant key 23 ⟨5, none, citation⟩) == .recorded (.granted 0))
    let realization := Reconcile.run (discover realizeStore key) realizeStore 1
      (fun found dispatch => do
        check "dispatch carried the original accepted citation"
          (found == key && decide (dispatch.descriptor = citation))
        realizationCalls.modify (· + 1)
        let evidence : RealizationEvidence := ⟨dispatch.descriptor, "fixture:usable-output"⟩
        destination.set (some evidence)
        return some evidence)
      (fun _ dispatch evidence => do
        return decide (evidence.citation = dispatch.descriptor ∧ (← destination.get) = some evidence))
    let .ok #[(found, .resolutionAttempted dispatch evidence (.ok .committed))] ← realization
      | throw (IO.userError "independent realization failed")
    check "realization succeeded while the evaluator was still pending"
      (found == key && dispatch.operation == 23 && decide (evidence.citation = citation) &&
        (← realizeStore.read key) == .terminal .succeeded &&
        (← evalStore.read evaluationKey) == .pending && !(← hint.get))
    check "the exact report replay was a duplicate" (decide ((← record inbox) = .duplicate))
    let .ok #[(recordedCitation, .ok recordedKey)] ← recover (journalOf inbox) registration
      | throw (IO.userError "replayed citation was unavailable")
    check "replay kept the original logical generation"
      (recordedKey == key && decide (recordedCitation = citation))
    let .ok #[] ← realization
      | throw (IO.userError "historical registration conferred a new dispatch")
    check "this trace performed one realization" ((← realizationCalls.get) == 1)
  finally
    terminalGate.resolve ()

  let .ok #[(key, .workFailed failedDispatch (.userError "late evaluator failure"))] ← IO.wait evaluation
    | throw (IO.userError "late evaluator failure was lost")
  check "failed evaluation was still the original assignment"
    (key == evaluationKey && failedDispatch.operation == 13)
  let result ← evalStore.resolve key failedDispatch.claimant failedDispatch.assignment .failed
  let .sealed .failed _ ← inbox.atomically (do return (← get).phase)
    | throw (IO.userError "the evaluator terminal was lost")
  let .ok #[(citation, .ok registeredKey)] ← recover (journalOf inbox) registration
    | throw (IO.userError "late evaluator failure erased an accepted report")
  check "the evaluation failed separately while cited realization remained successful"
    (result == .committed && (← evalStore.read key) == .terminal .failed &&
      registeredKey == realizationKey && (← realizeStore.read registeredKey) == .terminal .succeeded &&
      decide (citation = ⟨source.id, source, selected.name, selected.output, report⟩))
  IO.println "realization handoff passed"
