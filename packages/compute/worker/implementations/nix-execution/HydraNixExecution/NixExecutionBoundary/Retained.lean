module

public import HydraWorkerFilesystem.ExecutionBoundary
public import HydraNixExecution.NixExecutionBoundary.Result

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

public structure Transcript extends Result.Payload where
  work : Work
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

/-- Version one carries work and exit, never the command report. The protected
lookup supplies the binding independently of these bytes. -/
public def Work.failureRecord (work : Work) (code : Nat) : String :=
  (toJson (⟨1, work, code⟩ : JoinedFailure)).compress

private def JoinedFailure.validate (f : JoinedFailure) (encoded : String) : Option Work :=
  if f.version = 1 ∧ f.exitCode ≠ 0 ∧ f.exitCode < UInt32.size ∧
      f.work.failureRecord f.exitCode = encoded then some f.work else none

/-- Only builds whose closure was made available in the local store can use
this authority. Delegated realization requires a boundary at its own executor. -/
public def supports (selection : NixSelection) : Bool :=
  selection.origin.store == "local" && selection.target.store == "local" &&
    selection.storeDir == ("/nix/store" : System.FilePath)

-- Decode only the requested outcome. Canonical re-encoding excludes mixed
-- records before the effectful resolver, even if both shapes deserialize.
private def recoverChecked [FromJson α] (boundary : Boundary) (resolve : String → IO NixSelection)
    (validate : α → String → Option Work) (check : α → NixSelection → Option β)
    (expected : Recovery.ExecutionIdentity) (handle : Control.DispatchHandle) : IO (Option β) := do
  let identity := boundary.identity handle
  unless expected = identity do return none
  discard boundary.ledger
  let some encoded ← boundary.recoverResult handle | return none
  let .ok payload := (Json.parse encoded).bind fromJson? | return none
  let some work := validate payload encoded | return none
  let selected ← resolve handle.dispatch.descriptor
  unless supports selected do return none
  let request : Request _ _ := ⟨identity, Work.ofSelection selected⟩
  return request.checkTranscript ⟨expected, work, payload⟩ (check · selected)

public def recoverJoined (boundary : Boundary) (resolve : String → IO NixSelection) (protect : Bool) :=
  recoverChecked boundary resolve
    (fun (t : Transcript) encoded => if t.encode protect = encoded then some t.work else none)
    (fun t selected => (t.interpret selected).toOption)

public def recoverFailure (boundary : Boundary) (resolve : String → IO NixSelection)
    (expected : Recovery.ExecutionIdentity) (handle : Control.DispatchHandle) : IO Bool := do
  return (← recoverChecked boundary resolve JoinedFailure.validate
    (fun f _ => some f.exitCode) expected handle).isSome

/-- Recover only the protected, joined result of this exact occurrence.
Require a pre-existing ledger binding. There is no launch or pinning port. -/
public def readProtected (directory : System.FilePath) (origin : String × String)
    (resolve : String → IO NixSelection) (expected : Recovery.ExecutionIdentity)
    (handle : Handle UInt64 UInt64 String) : IO (Option Store.Realization.Bundle) := do
  let boundary ← Boundary.reopen directory
  boundary.requireLedger (some origin)
  recoverJoined boundary resolve true expected handle

end Hydra.Agent.NixExecutionBoundary
