module

public import HydraQueue.ReportMaterialization
public import HydraEvaluationApi.Profiles.Binding
public import HydraEvaluation.IetsJournal.Reader

/-! Start an already registered remote evaluation and materialize its reports
into durable realization registrations. The caller selects a trusted endpoint
whose configured profile has the immutable meaning recorded at registration.
Start admission, report consumption, and producer termination are separate
observations. -/

namespace Hydra.Controller.RemoteJobset

open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt Reader)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Realization.Registration (Intent)

/-- A retained jobset observation at the next unconsumed report position. -/
public abbrev Checkpoint := ReportMaterialization.State ByteArray Nat String (Array String)

/-- One materialized page and the durable realization registrations it confirmed. -/
public abbrev Progress (Selection Evidence : Type) :=
  ReportMaterialization.Progress ByteArray Nat String (Array String) Selection Evidence

/-- The attributed positive report used to select a realization. -/
public abbrev AcceptedReport := ReportMaterialization.AcceptedReport Nat String (Array String)

/-- An operator-configured profile and its authorized start and page operations.
The profile key must continue to name the specified source binding at this endpoint. -/
public structure Endpoint (StartFailure : Type) where
  private mk ::
  /-- The configured producer profile key. -/
  profile : String
  /-- The exact journal source bytes for the configured profile and optional operation. -/
  binding : ByteArray
  /-- Submit an existing attempt to this configured profile. -/
  start : Attempt → IO (Except StartFailure Profiles.Admission)
  /-- Read committed reports and terminal markers from the same authority. -/
  reader : Reader ByteArray ByteArray ByteArray

/-- Bind the start and page operations to one configured profile. The caller
selects both operations from the same trusted producer authority. -/
public def Endpoint.configured (profile : Profiles.Profile) (executable : String)
    (start : Profiles.Request → IO (Except StartFailure Profiles.Admission))
    (reader : Reader ByteArray ByteArray ByteArray) (operation : Option ByteArray := none) :
    Endpoint StartFailure where
  profile := profile.key
  binding := Profiles.journalBinding (profile.binding executable) operation
  start := fun attempt => start ⟨attempt, profile.key⟩
  reader := reader

/-- Failure to observe start admission for a registered attempt. -/
public inductive StartError (StartFailure : Type) where
  /-- The receipt and configured endpoint identify different launch bindings. -/
  | wrongBinding
  /-- No successful start reply was observed. Some failures leave begin uncertain. -/
  | call (cause : StartFailure)

/-- Check the profile name and bytes retained in the receipt before submitting
its exact attempt. An admitted or existing binding supplies no producer outcome.
The same checkpoint and retained profile are used when repeating the request. -/
public def Endpoint.begin (endpoint : Endpoint StartFailure) (registeredProfile : String)
    (checkpoint : Checkpoint) : IO (Except (StartError StartFailure) Profiles.Admission) := do
  unless registeredProfile == endpoint.profile && checkpoint.cursor.source.data == endpoint.binding.data do
    return .error .wrongBinding
  return (← endpoint.start checkpoint.cursor.attempt).mapError .call

/-- A local failure to consume a page or continue polling. -/
public abbrev ReadError := ReportMaterialization.Core.ReadError

/-- Apply one bounded page using the original jobset selection and evidence
policy. Each selected positive report is registered before the checkpoint
advances, including while the producer is open. A caller can read after an
uncertain start and use the previous checkpoint or replay from the receipt. -/
public def Endpoint.step (endpoint : Endpoint StartFailure) (checkpoint : Checkpoint)
    (registry : Registry Attempt (List String) Selection Evidence) (limit : Nat)
    (select : AcceptedReport → Array Selection) (evidence : AcceptedReport → Selection → Evidence)
    (onReceipt : Intent Attempt (List String) Selection Evidence → Hydra.Completion.Key → IO Unit :=
      fun _ _ => pure ()) :
    IO (Except ReadError (Progress Selection Evidence)) := do
  unless checkpoint.cursor.source.data == endpoint.binding.data do return .error .wrongBinding
  let progress ← ReportMaterialization.step (IetsJournal.reader endpoint.reader)
    registry checkpoint limit select evidence onReceipt
  return progress.mapError .materialization

/-- Consume one registered attempt until the counted report prefix is sealed
or local observation stops. `onReceipt` observes each confirmed registration
as it arrives. `onRegistered` observes the registrations of a completed page.
Both callbacks can repeat the same keys after interruption. A failed page or callback
returns the previous checkpoint, and any registrations already committed can
be recovered by exact replay. An exhausted idle budget or failed read supplies
no producer outcome. The reader and wait actions control their own I/O deadlines. -/
public def Endpoint.consume (endpoint : Endpoint StartFailure) (initial : Checkpoint)
    (registry : Registry Attempt (List String) Selection Evidence) (limit : Nat) (polling : Remote.Polling)
    (select : AcceptedReport → Array Selection) (evidence : AcceptedReport → Selection → Evidence)
    (onRegistered : (Progress Selection Evidence) → IO Unit := fun _ => pure ())
    (onReceipt : Intent Attempt (List String) Selection Evidence → Hydra.Completion.Key → IO Unit :=
      fun _ _ => pure ()) :
    BaseIO (Checkpoint × Except ReadError IetsJournal.TerminalOutcome) :=
  ReportMaterialization.Core.consume initial
    (fun checkpoint => endpoint.step checkpoint registry limit select evidence onReceipt) polling onRegistered

end Hydra.Controller.RemoteJobset
