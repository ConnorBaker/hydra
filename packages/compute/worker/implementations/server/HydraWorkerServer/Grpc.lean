module

public import HydraWorkerRpc.Grpc
public import HydraWorkerServer.Grpc.Completion
public import HydraNixExecution.NativeResult
public import HydraWorker.ExecutionAuthority.Core

/-! Interpret checked worker commands against a native Nix worker.
An observation projects one named output. Evidenced completion also
retains the exact artifact identity for historical replay. -/

@[expose] public section

namespace Hydra.Agent.Grpc

open Hydra.Agent.Control (DispatchHandle)
open Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.WorkerExecution

abbrev NixWorker (Decision : Type := Outcome) :=
  Worker UInt64 UInt64 String Store.Realization.Bundle Decision

def completionReply (result : CompletionResult Decision) : IO CompletionReply :=
  match result with
  | .unknown => pure .unknown
  | .noReply => pure .noReply
  | .abstained => pure .abstained
  | .proposed _ receipt => .decided <$> IO.ofExcept receipt

def interpret (worker : NixWorker Decision)
    (complete : DispatchHandle → Evidence → IO CompletionReply) (request : Request) : IO Reply := do
  let handle := request.handle
  match request.command with
  | .bind => .binding <$> worker.bind handle
  | .start => .start <$> worker.start handle
  | .observe =>
    let some observed ← worker.observe handle | return .observation none
    let localReply ← match observed.reply with
      | none => pure none
      | some (.error _) => pure (some (.error ()))
      | some (.ok bundle) =>
        let some evidence := NativeResult.evidenceOf bundle
          | throw (IO.userError "worker realization did not supply exactly one named output")
        pure (some (.ok evidence))
    return .observation (some ⟨observed.phase, localReply⟩)
  | .revoke => .phase <$> worker.revoke handle
  | .confirmQuiescence => .phase <$> worker.confirmQuiescence handle
  | .complete evidence => .completion <$> complete handle evidence
  | .settle => .settlement <$> worker.settle handle

/-- The ordinary status-only handler rechecks the echoed evidence against
the worker's own result before proposing success. -/
def ordinaryControl (worker : NixWorker) : Request → IO Reply :=
  interpret worker fun handle echo => do
    completionReply (← worker.complete handle fun result => pure <|
      if result.toOption.bind NativeResult.evidenceOf = some echo then some .succeeded else none)

/-- On a clean miss only, consult the managed history of this successful
dispatch. The worker's private attachment is independent of its live cache.
A checked output is historical evidence, with no claim of current usability. -/
def managedControl (worker : NixWorker)
    (winner : String → Key → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String)))
    (scope : String) (request : Request) : IO Reply := do
  let reply ← ordinaryControl worker request
  let .observe := request.command | return reply
  let .observation none := reply | return reply
  if scope.isEmpty then return reply
  let some observed ← worker.observeRetired (winner scope) request.handle | return reply
  let some (.ok bundle) := observed.reply | return reply
  let some evidence := NativeResult.evidenceOf bundle | return reply
  return .observation (some ⟨observed.phase, some (.ok evidence)⟩)

/-- Register the known-dispatch control service. Check the configured launch
selection before any worker effect. A quiescence command takes its evidence
from the worker's verifier. -/
def register (server : _root_.Grpc.Server) (worker : NixWorker)
    (launchAllowed : String → Bool) (authority : Option RouteAuthority := none) : _root_.Grpc.Server :=
  registerControl server worker.ledgerIdentity (ordinaryControl worker) launchAllowed authority

def completeEvidenced (worker : NixWorker (Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray))) (nix : System.FilePath)
    (handle : DispatchHandle) (echo : Evidence) (mode : NativeResult.DescriptorMode := .exact) :
    IO CompletionReply := do
  let history ← read handle.key
  match history with
  | .terminal (.succeeded bytes) =>
    let some receipt := NativeResult.read handle bytes mode | return .unknown
    return .decided (if receipt.result.evidence = echo then .alreadyCommitted else .conflict)
  | .terminal .failed => return .unknown
  | _ =>
    completionReply (← worker.complete handle fun result => do
      let .ok bundle := result | return none
      let receipt ← NativeResult.captureIn mode nix handle echo bundle
      return receipt.map fun attested => .succeeded attested.encode)

/-- Register a native worker whose guarded completion stores the exact result
and verified artifact identity atomically. Supply the terminal read from the
same reservation authority. Exact historical completion replay uses the
retained receipt independently of live availability. -/
def registerEvidenced (server : _root_.Grpc.Server) (worker : NixWorker (Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray))) (nix : System.FilePath)
    (launchAllowed : String → Bool) (authority : Option RouteAuthority := none)
    (mode : NativeResult.DescriptorMode := .exact) : _root_.Grpc.Server :=
  registerControl server worker.ledgerIdentity
    (interpret worker fun handle echo => completeEvidenced worker read nix handle echo mode)
    launchAllowed authority

def completePublished (worker : NixWorker (Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray))) (nix : System.FilePath)
    {mode : NativeResult.DescriptorMode} (publish : Completion.PublicationGate mode)
    (handle : DispatchHandle) (echo : Evidence) :
    IO CompletionReply := do
  let history ← read handle.key
  match history with
  | .terminal (.succeeded bytes) =>
    let some receipt := NativeResult.read handle bytes mode | return .unknown
    return .decided (if receipt.result.evidence = echo then .alreadyCommitted else .conflict)
  | .terminal .failed => return .unknown
  | _ =>
    completionReply (← worker.complete handle
      (Completion.publishedClassifier mode nix publish handle echo))

/-- Register an evidenced native worker that must complete durable publication
custody on the freshly captured closure before committing terminal success.
Historical replays read the retained receipt without re-uploading. -/
def registerPublishedEvidenced (server : _root_.Grpc.Server)
    (worker : NixWorker (Evidenced.Decision ByteArray))
    (read : Key → IO (Completion.Observation (Evidenced.Decision ByteArray))) (nix : System.FilePath)
    (launchAllowed : String → Bool) (authority : Option RouteAuthority := none)
    (mode : NativeResult.DescriptorMode := .exact)
    (publish : Completion.PublicationGate mode) : _root_.Grpc.Server :=
  registerControl server worker.ledgerIdentity
    (interpret worker fun handle echo => completePublished worker read nix publish handle echo)
    launchAllowed authority

end Hydra.Agent.Grpc
