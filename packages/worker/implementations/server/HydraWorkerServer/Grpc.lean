import HydraWorkerRpc.Grpc
import HydraWorkerServer.Grpc.Completion
import HydraFoundation.EST
import HydraNixExecution.NativeResult
import HydraWorker.ExecutionAuthority.Core

/-! Interpret checked worker commands against a native Nix worker.
An observation projects one named output. Evidenced completion also
retains the exact artifact identity for historical replay. -/

namespace Hydra.Agent.Grpc

open Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.WorkerExecution

private abbrev NixWorker (Decision : Type := Outcome) :=
  Worker UInt64 UInt64 String Store.Realization.Bundle Decision

private def completionReply (result : CompletionResult Decision) : IO CompletionReply :=
  match result with
  | .unknown => pure .unknown
  | .noReply => pure .noReply
  | .abstained => pure .abstained
  | .proposed _ receipt => .decided <$> IO.ofExcept receipt

private def interpret (worker : NixWorker Decision)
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

section Observation

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The native interpreter returned a snapshot for this handle.
Delivery of the reply to any particular caller is a separate premise. -/
def Interpreted (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision)
    (handle : DispatchHandle) (snap : Snapshot) (s t : Token) : Prop :=
  ∃ complete, interpret worker complete ⟨handle, .observe⟩ s =
    .ok (.observation (some snap)) t

/-- The interpreter preserves the exact worker phase and IO boundaries.
Only a bundle with selected evidence becomes a positive local reply. -/
theorem interpreted_observation {worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {handle : DispatchHandle} {snap : Snapshot} {s t : Token}
    (h : Interpreted worker handle snap s t) :
    ∃ observed, worker.observe handle s = .ok (some observed) t ∧ observed.phase = snap.phase ∧
      match observed.reply with
      | none => snap.localReply = none
      | some (.error _) => snap.localReply = some (.error ())
      | some (.ok bundle) => ∃ ev, NativeResult.evidenceOf bundle = some ev ∧
          snap.localReply = some (.ok ev) := by
  obtain ⟨complete, called⟩ := h
  simp only [interpret] at called
  erw [EST.bind_apply] at called
  cases obs : worker.observe handle s with
  | error => simp [obs] at called
  | ok seen u =>
    rw [obs] at called
    cases seen with
    | none => cases called
    | some value =>
      rcases value with ⟨phase, _ | ⟨_ | bundle⟩⟩
      · cases called; exact ⟨_, rfl, rfl, rfl⟩
      · cases called; exact ⟨_, rfl, rfl, rfl⟩
      · simp only at called
        cases selected : NativeResult.evidenceOf bundle with
        | none => rw [selected] at called; cases called
        | some ev =>
          rw [selected] at called
          cases called
          exact ⟨_, rfl, rfl, ev, selected, rfl⟩

end Observation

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

/-- A positive Observe after an ordinary miss projects a single checked
bundle from the retired read on the same dispatch and submitted scope. -/
theorem managed_after_miss {worker : NixWorker} {handle : DispatchHandle} {scope : String}
    {winner : String → Key → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String))}
    {snap : Snapshot} {s u t : ST.Internal.Void IO.RealWorld}
    (miss : ordinaryControl worker ⟨handle, .observe⟩ s = .ok (.observation none) u)
    (hit : managedControl worker winner scope ⟨handle, .observe⟩ s =
      .ok (.observation (some snap)) t) :
    ∃ value bundle ev, worker.observeRetired (winner scope) handle u = .ok (some value) t ∧
      value.reply = some (.ok bundle) ∧ NativeResult.evidenceOf bundle = some ev ∧
      snap = ⟨value.phase, some (.ok ev)⟩ := by
  unfold managedControl at hit
  erw [EST.bind_of_ok _ miss] at hit
  simp only at hit
  split at hit
  case isTrue => cases hit
  obtain ⟨seen, v, observed, hit⟩ := EST.bind_ok.mp hit
  cases seen with
  | none => cases hit
  | some value =>
    cases reply : value.reply with
    | none => simp [reply] at hit; cases hit
    | some result =>
      cases result with
      | error => simp [reply] at hit; cases hit
      | ok bundle =>
        cases ev : NativeResult.evidenceOf bundle with
        | none => simp [reply, ev] at hit; cases hit
        | some evidence =>
          simp [reply, ev] at hit
          cases hit
          exact ⟨value, bundle, evidence, observed, reply, ev, rfl⟩

/-- A successful proposal through the ordinary callback forwards the exact
receipt, including a stale or conflicting answer. -/
theorem ordinary_decided {worker : NixWorker} {h : DispatchHandle} {echo : Evidence}
    {r : Authorized.ResolveResult} {s t : ST.Internal.Void IO.RealWorld}
    (call : worker.complete h (fun result => pure <|
      if result.toOption.bind NativeResult.evidenceOf = some echo then some .succeeded else none) s =
        .ok (.proposed .succeeded (.ok r)) t) :
    ordinaryControl worker ⟨h, .complete echo⟩ s = .ok (.completion (.decided r)) t := by
  simp only [ordinaryControl, interpret]
  change ((do
    let result ← worker.complete h (fun result => pure <|
      if result.toOption.bind NativeResult.evidenceOf = some echo then some .succeeded else none)
    completionReply result) >>= fun x => pure (.completion x : Reply)) s = _
  erw [EST.bind_apply, EST.bind_apply, call]
  rfl

/-- Register the known-dispatch control service. Check the configured launch
selection before any worker effect. A quiescence command takes its evidence
from the worker's verifier. -/
def register (server : _root_.Grpc.Server) (worker : NixWorker)
    (launchAllowed : String → Bool) (authority : Option RouteAuthority := none) : _root_.Grpc.Server :=
  registerControl server worker.ledgerIdentity (ordinaryControl worker) launchAllowed authority

private def completeEvidenced (worker : NixWorker (Evidenced.Decision ByteArray))
    (read : Key → IO (Evidenced.Observation ByteArray)) (nix : System.FilePath)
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
    (read : Key → IO (Evidenced.Observation ByteArray)) (nix : System.FilePath)
    (launchAllowed : String → Bool) (authority : Option RouteAuthority := none)
    (mode : NativeResult.DescriptorMode := .exact) : _root_.Grpc.Server :=
  registerControl server worker.ledgerIdentity
    (interpret worker fun handle echo => completeEvidenced worker read nix handle echo mode)
    launchAllowed authority

private def completePublished (worker : NixWorker (Evidenced.Decision ByteArray))
    (read : Key → IO (Evidenced.Observation ByteArray)) (nix : System.FilePath)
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
    (read : Key → IO (Evidenced.Observation ByteArray)) (nix : System.FilePath)
    (launchAllowed : String → Bool) (authority : Option RouteAuthority := none)
    (mode : NativeResult.DescriptorMode := .exact)
    (publish : Completion.PublicationGate mode) : _root_.Grpc.Server :=
  registerControl server worker.ledgerIdentity
    (interpret worker fun handle echo => completePublished worker read nix publish handle echo)
    launchAllowed authority

section Completion

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

/-- One interpreted request with the completion callback installed by
`registerEvidenced`. Route checks and delivery happen outside this call. -/
def InterpretedCommand (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (command : Command) (reply : Reply)
    (s t : Token) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  interpret worker (fun h e => completeEvidenced worker read nix h e mode) ⟨handle, command⟩ s = .ok reply t

section
variable {worker : Native} {read : Key → IO (Evidenced.Observation ByteArray)}
    {nix : System.FilePath} {handle : DispatchHandle} {s t : Token}

/-- The binding result comes from this worker at precisely these boundaries. -/
theorem InterpretedCommand.bind {result}
    (call : InterpretedCommand worker read nix handle .bind (.binding result) s t) :
    worker.bind handle s = .ok result t := by
  change (worker.bind handle >>= fun x => pure (.binding x : Reply)) s = .ok (.binding result) t at call
  obtain ⟨_, _, bound, ret⟩ := EST.bind_ok.mp call
  cases ret
  exact bound

/-- The launch result comes from this worker at precisely these boundaries. -/
theorem InterpretedCommand.start {result}
    (call : InterpretedCommand worker read nix handle .start (.start result) s t) :
    worker.start handle s = .ok result t := by
  change (worker.start handle >>= fun x => pure (.start x : Reply)) s = .ok (.start result) t at call
  obtain ⟨_, _, started, ret⟩ := EST.bind_ok.mp call
  cases ret
  exact started

/-- A snapshot reply gives the original interpreter observation. -/
theorem InterpretedCommand.observation {snap}
    (call : InterpretedCommand worker read nix handle .observe (.observation (some snap)) s t) :
    Interpreted worker handle snap s t :=
  ⟨completeEvidenced worker read nix, call⟩

end

/-- The interpreter returned a guard status for this exact request through
the evidenced callback installed by `registerEvidenced`. The supplied read
must observe the same history as the worker for a ledger interpretation. -/
def InterpretedCompletion (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (echo : Evidence)
    (result : Authorized.ResolveResult) (s t : Token) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  interpret worker (fun h e => completeEvidenced worker read nix h e mode) ⟨handle, .complete echo⟩ s =
    .ok (.completion (.decided result)) t

/-- Historical success requires the exact canonical receipt and echoed
evidence. A fresh proposal instead comes from this worker's observation,
successful capture and guarded call. Either branch can report replay. -/
theorem interpreted_completion {worker : Native}
    {read : Key → IO (Evidenced.Observation ByteArray)}
    {nix : System.FilePath} {handle : DispatchHandle} {echo : Evidence}
    {result : Authorized.ResolveResult} {s t : Token} {mode : NativeResult.DescriptorMode}
    (called : InterpretedCompletion worker read nix handle echo result s t mode)
    (positive : result = .committed ∨ result = .alreadyCommitted) :
    Completion.Source worker read nix handle echo result s t mode := by
  simp only [InterpretedCompletion, interpret] at called
  change (completeEvidenced worker read nix handle echo mode >>= fun x => pure (.completion x : Reply)) s =
    .ok (.completion (.decided result)) t at called
  obtain ⟨_, _, returned, ret⟩ := EST.bind_ok.mp called
  cases ret
  unfold completeEvidenced at returned
  obtain ⟨history, u, first, rest⟩ := EST.bind_ok.mp returned
  cases history
  case' terminal decision =>
    cases decision
    case failed => cases rest
    case succeeded bytes =>
      cases decoded : NativeResult.read handle bytes mode with
      | none => simp only [decoded] at rest; cases rest
      | some receipt =>
        simp only [decoded] at rest
        split at rest
        · rename_i same
          cases rest
          refine ⟨receipt, same, .inl ⟨rfl, ?_, ?_⟩⟩ <;>
            rwa [Completion.read_encode decoded]
        · cases rest; simp at positive
  all_goals
    obtain ⟨proposed, v, submitted, returned⟩ := EST.bind_ok.mp rest
    cases proposed with
    | unknown | noReply | abstained => cases returned
    | proposed decision receipt =>
      cases receipt with
      | error => cases returned
      | ok result =>
        cases returned
        obtain ⟨checked, same, _, fresh⟩ := Completion.fresh_proposal_in submitted
        exact ⟨checked, same, .inr ⟨_, _, first, by simp, fresh⟩⟩
/-- The interpreter returned a guard status through the published-completion
callback installed by . -/
def InterpretedPublishedCompletion (worker : Native)
    (read : Key → IO (Evidenced.Observation ByteArray)) (nix : System.FilePath)
    {mode : NativeResult.DescriptorMode} (publish : Completion.PublicationGate mode)
    (handle : DispatchHandle) (echo : Evidence) (result : Authorized.ResolveResult)
    (s t : Token) : Prop :=
  interpret worker (fun h e => completePublished worker read nix publish h e)
    ⟨handle, .complete echo⟩ s = .ok (.completion (.decided result)) t

/-- Every positive completion from  is either an
exact historical replay or a fresh commit that completed the configured durable
publication gate on the captured closure before entering the reservation guard. -/
theorem interpreted_published_completion {worker : Native}
    {read : Key → IO (Evidenced.Observation ByteArray)}
    {nix : System.FilePath} {mode : NativeResult.DescriptorMode}
    {publish : Completion.PublicationGate mode}
    {handle : DispatchHandle} {echo : Evidence}
    {result : Authorized.ResolveResult} {s t : Token}
    (called : InterpretedPublishedCompletion worker read nix publish handle echo result s t)
    (positive : result = .committed ∨ result = .alreadyCommitted) :
    Completion.PublishedSource worker read nix publish handle echo result s t := by
  simp only [InterpretedPublishedCompletion, interpret] at called
  change (completePublished worker read nix publish handle echo >>= fun x =>
    pure (.completion x : Reply)) s = .ok (.completion (.decided result)) t at called
  obtain ⟨_, _, returned, ret⟩ := EST.bind_ok.mp called
  cases ret
  unfold completePublished at returned
  obtain ⟨history, u, first, rest⟩ := EST.bind_ok.mp returned
  cases history
  case' terminal decision =>
    cases decision
    case failed => cases rest
    case succeeded bytes =>
      cases decoded : NativeResult.read handle bytes mode with
      | none => simp only [decoded] at rest; cases rest
      | some receipt =>
        simp only [decoded] at rest
        split at rest
        · rename_i same
          cases rest
          refine ⟨receipt, same, .inl ⟨rfl, ?_, ?_⟩⟩ <;>
            rwa [Completion.read_encode decoded]
        · cases rest; simp at positive
  all_goals
    obtain ⟨proposed, v, submitted, returned⟩ := EST.bind_ok.mp rest
    cases proposed with
    | unknown | noReply | abstained => cases returned
    | proposed decision receipt =>
      cases receipt with
      | error => cases returned
      | ok result =>
        cases returned
        obtain ⟨checked, same, _, fresh⟩ := Completion.fresh_published_proposal_in submitted
        exact ⟨checked, same, .inr ⟨_, _, first, by simp, fresh⟩⟩

end Completion

end Hydra.Agent.Grpc
