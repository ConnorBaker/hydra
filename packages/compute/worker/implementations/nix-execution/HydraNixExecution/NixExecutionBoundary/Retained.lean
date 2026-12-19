module

public import HydraWorkerFilesystem.ExecutionBoundary
public import HydraNixExecution.ExecutionAuthority
import HydraNixExecution.NixExecutionBoundary.Result

/-! The writer and cold reader share the exact retained command format.
Recovery checks an existing boundary and never needs the launch helper. -/

namespace Hydra.Agent.NixExecutionBoundary

open Lean Hydra.Completion
open Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary
open Hydra.Protocol.WorkerControl.ColdResult (Request)

public structure Work where
  originStore : String
  targetStore : String
  storeDir : System.FilePath
  derivationPath : String
  output : String
  expectedPath : Option String
  deriving DecidableEq, FromJson, ToJson

public def Work.ofSelection (selection : NixSelection) : Work :=
  ⟨selection.origin.store, selection.target.store, selection.storeDir, selection.job.drvPath,
    selection.output, (selection.job.outputs.find? (·.1 == selection.output)).bind Prod.snd⟩

public structure Transcript where
  work : Work
  derivation : String
  report : String
  deriving FromJson, ToJson

public def Transcript.encode (transcript : Transcript) (protectedOutput : Bool) : String :=
  let json := toJson transcript
  if protectedOutput then (json.setObjVal! "protectedOutput" (toJson true)).compress
  else json.compress

public structure JoinedFailure where
  version : Nat
  work : Work
  exitCode : Nat
  deriving FromJson, ToJson

public inductive RetainedCommand where
  | succeeded (transcript : Transcript)
  | joinedFailure (failure : JoinedFailure)

public def decodeRetained (encoded : String) (protectedOutput : Bool) : Option RetainedCommand := do
  let json ← (Json.parse encoded).toOption
  if let .ok (transcript : Transcript) := fromJson? json then
    if transcript.encode protectedOutput == encoded then return .succeeded transcript
  let failure : JoinedFailure ← (fromJson? json).toOption
  if (toJson failure).compress == encoded && failure.version == 1 &&
      failure.exitCode != 0 && failure.exitCode < UInt32.size then
    return .joinedFailure failure
  none

/-- Only builds whose closure was made available in the local store can use
this authority. Delegated realization requires a boundary at its own executor. -/
public def supports (selection : NixSelection) : Bool :=
  selection.origin.store == "local" && selection.target.store == "local" &&
    selection.storeDir == ("/nix/store" : System.FilePath)

public def recoverJoined (boundary : Boundary) (resolve : String → IO NixSelection)
    (protectOutput : Bool) (expected : Recovery.ExecutionIdentity) (handle : Handle UInt64 UInt64 String) :
    IO (Option Store.Realization.Bundle) := OptionT.run do
  guard (expected = boundary.identity ⟨handle.key, handle.dispatch⟩)
  OptionT.lift (discard boundary.ledger)
  let encoded ← OptionT.mk (boundary.recoverResult ⟨handle.key, handle.dispatch⟩)
  let .succeeded transcript ← OptionT.mk (pure (decodeRetained encoded protectOutput)) | failure
  let selected ← OptionT.lift (resolve handle.dispatch.descriptor)
  guard (supports selected)
  let request : Request Recovery.ExecutionIdentity Work := ⟨boundary.identity ⟨handle.key, handle.dispatch⟩, Work.ofSelection selected⟩
  let payload : Result.Payload := ⟨transcript.derivation, transcript.report⟩
  -- The protected lookup supplies the binding for the decoded result.
  OptionT.mk (pure (request.checkTranscript ⟨expected, transcript.work, payload⟩ (·.interpret selected)))

/-- Recover only the protected, joined result of this exact occurrence.
Require a pre-existing ledger binding. There is no launch or pinning port. -/
public def readProtected (directory : System.FilePath) (origin : String × String)
    (resolve : String → IO NixSelection) (expected : Recovery.ExecutionIdentity)
    (handle : Handle UInt64 UInt64 String) : IO (Option Store.Realization.Bundle) := do
  let boundary ← Boundary.reopen directory
  boundary.requireLedger (some origin)
  recoverJoined boundary resolve true expected handle

end Hydra.Agent.NixExecutionBoundary
