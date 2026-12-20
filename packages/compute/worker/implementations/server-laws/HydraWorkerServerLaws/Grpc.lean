module

public import HydraWorkerServer.Grpc
public import HydraWorkerRpc.Grpc
public import HydraWorkerServer.Grpc.Completion
public import HydraFoundationProof.WP
public import HydraNixExecution.NativeResult
public import HydraWorker.ExecutionAuthority.Core
public import HydraWorkerServerLaws.Grpc.Completion
import all HydraWorkerServer.Grpc
import all HydraNixExecution.NativeResult

namespace Hydra.Agent.Grpc

open Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.WorkerExecution Hydra.WP Std.WP

section Observation

/-- The native interpreter returned a snapshot for this handle.
Delivery of the reply to any particular caller is a separate premise. -/
public def Interpreted (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision)
    (handle : DispatchHandle) (snap : Snapshot) (s t : World) : Prop :=
  ∃ complete, interpret worker complete ⟨handle, .observe⟩ s =
    .ok (.observation (some snap)) t

section
set_option experimental.vcgen true

/-- The interpreter preserves the exact worker phase and IO boundaries.
Only a bundle with selected evidence becomes a positive local reply. -/
public theorem interpreted_observation {worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {handle : DispatchHandle} {snap : Snapshot} {s t : World}
    (h : Interpreted worker handle snap s t) :
    ∃ observed, worker.observe handle s = .ok (some observed) t ∧ observed.phase = snap.phase ∧
      match observed.reply with
      | none => snap.localReply = none
      | some (.error _) => snap.localReply = some (.error ())
      | some (.ok bundle) => ∃ ev, NativeResult.evidenceOf bundle = some ev ∧
          snap.localReply = some (.ok ev) := by
  obtain ⟨complete, called⟩ := h
  apply Triple.of_ok called
  simp only [interpret]
  vcgen
  all_goals grind

end

end Observation

section
set_option experimental.vcgen true

/-- A positive Observe after an ordinary miss projects a single checked
bundle from the retired read on the same dispatch and submitted scope. -/
public theorem managed_after_miss {worker : NixWorker} {handle : DispatchHandle} {scope : String}
    {winner : String → Key → IO (Option (GrantRecovery.Dispatch UInt64 UInt64 String))}
    {snap : Snapshot} {s u t : World}
    (miss : ordinaryControl worker ⟨handle, .observe⟩ s = .ok (.observation none) u)
    (hit : managedControl worker winner scope ⟨handle, .observe⟩ s =
      .ok (.observation (some snap)) t) :
    ∃ value bundle ev, worker.observeRetired (winner scope) handle u = .ok (some value) t ∧
      value.reply = some (.ok bundle) ∧ NativeResult.evidenceOf bundle = some ev ∧
      snap = ⟨value.phase, some (.ok ev)⟩ := by
  apply Triple.of_ok hit
  unfold managedControl
  vcgen
  all_goals grind

/-- A successful proposal through the ordinary callback forwards the exact
receipt, including a stale or conflicting answer. -/
public theorem ordinary_decided {worker : NixWorker} {h : DispatchHandle} {echo : Evidence}
    {r : Authorized.ResolveResult} {s t : World}
    (call : worker.complete h (fun result => pure <|
      if result.toOption.bind NativeResult.evidenceOf = some echo then some .succeeded else none) s =
        .ok (.proposed .succeeded (.ok r)) t) :
    ordinaryControl worker ⟨h, .complete echo⟩ s = .ok (.completion (.decided r)) t := by
  simp only [ordinaryControl, interpret]
  refine EIO.map_of_ok Control.Reply.completion ?_
  rw [EIO.bind_of_ok _ call]
  simp only [completionReply]
  exact EIO.map_of_ok Control.CompletionReply.decided (IO.ofExcept_ok_iff.mpr ⟨rfl, rfl⟩)

end

section Completion

local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

/-- One interpreted request with the completion callback installed by
`registerEvidenced`. Route checks and delivery happen outside this call. -/
public def InterpretedCommand (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (command : Command) (reply : Reply)
    (s t : World) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  interpret worker (fun h e => completeEvidenced worker read nix h e mode) ⟨handle, command⟩ s = .ok reply t

/-- The interpreter returned a guard status for this exact request through
the evidenced callback installed by `registerEvidenced`. The supplied read
must observe the same history as the worker for a ledger interpretation. -/
public def InterpretedCompletion (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (echo : Evidence)
    (result : Authorized.ResolveResult) (s t : World) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  interpret worker (fun h e => completeEvidenced worker read nix h e mode) ⟨handle, .complete echo⟩ s =
    .ok (.completion (.decided result)) t

section
set_option experimental.vcgen true

variable {worker : Native} {read : Key → IO (Evidenced.Observation ByteArray)}
    {nix : System.FilePath} {handle : DispatchHandle} {s t : World}

/-- The binding result comes from this worker at precisely these boundaries. -/
public theorem InterpretedCommand.bind {result}
    (call : InterpretedCommand worker read nix handle .bind (.binding result) s t) :
    worker.bind handle s = .ok result t := by
  apply Triple.of_ok call; simp only [interpret]; vcgen; grind

/-- The launch result comes from this worker at precisely these boundaries. -/
public theorem InterpretedCommand.start {result}
    (call : InterpretedCommand worker read nix handle .start (.start result) s t) :
    worker.start handle s = .ok result t := by
  apply Triple.of_ok call; simp only [interpret]; vcgen; grind

/-- A snapshot reply gives the original interpreter observation. -/
public theorem InterpretedCommand.observation {snap}
    (call : InterpretedCommand worker read nix handle .observe (.observation (some snap)) s t) :
    Interpreted worker handle snap s t :=
  ⟨completeEvidenced worker read nix, call⟩

private theorem complete_source_terminal
    {handle : DispatchHandle} {echo : Evidence}
    {mode : NativeResult.DescriptorMode} {bytes : ByteArray}
    {receipt : NativeResult.Receipt handle mode}
    (heq : NativeResult.read handle bytes mode = some receipt)
    (positive :
      (if receipt.result.evidence = echo then Authorized.ResolveResult.alreadyCommitted
        else .conflict) = .committed ∨
      (if receipt.result.evidence = echo then Authorized.ResolveResult.alreadyCommitted
        else .conflict) = .alreadyCommitted) :
    receipt.result.evidence = echo ∧
      (if receipt.result.evidence = echo then Authorized.ResolveResult.alreadyCommitted
        else .conflict) = .alreadyCommitted ∧
      bytes = receipt.encode ∧ NativeResult.read handle receipt.encode mode = some receipt := by
  by_cases h : receipt.result.evidence = echo <;> simp only [h, ↓reduceIte] at positive
  · have henc := Completion.read_encode heq
    exact ⟨h, by simp [h], henc.symm, by rw [henc]; exact heq⟩
  · simp at positive

private theorem obs_branch {o : Evidenced.Observation ByteArray}
    (h1 : ∀ b, o = .terminal (.succeeded b) → False) (h2 : o = .terminal .failed → False) :
    o = .unknown ∨ o = .pending ∨ o = .terminal .cancelled := by
  cases o with
  | unknown => exact .inl rfl
  | pending => exact .inr (.inl rfl)
  | terminal d => cases d with
    | cancelled => exact .inr (.inr rfl)
    | failed => exact (h2 rfl).elim
    | succeeded b => exact (h1 b rfl).elim

/-- Historical success requires the exact canonical receipt and echoed
evidence. A fresh proposal instead comes from this worker's observation,
successful capture and guarded call. Either branch can report replay. -/
public theorem interpreted_completion {worker : Native}
    {read : Key → IO (Evidenced.Observation ByteArray)}
    {nix : System.FilePath} {handle : DispatchHandle} {echo : Evidence}
    {result : Authorized.ResolveResult} {s t : World} {mode : NativeResult.DescriptorMode}
    (called : InterpretedCompletion worker read nix handle echo result s t mode)
    (positive : result = .committed ∨ result = .alreadyCommitted) :
    Completion.Source worker read nix handle echo result s t mode := by
  apply Triple.of_ok called
  unfold interpret completeEvidenced completionReply
  vcgen
  all_goals simp only [Control.Reply.completion.injEq, Control.CompletionReply.decided.injEq] at *
  all_goals try contradiction
  all_goals subst_vars
  · obtain ⟨same, eq, henc, hrec⟩ :=
      complete_source_terminal ‹NativeResult.read handle _ mode = some _› positive
    exact ⟨_, same, .inl ⟨eq, by simpa [← henc] using ‹read handle.key s = .ok _ _›, hrec⟩⟩
  · obtain ⟨checked, same, _, fresh⟩ := Completion.fresh_proposal_in
      ‹worker.complete handle _ _ = .ok (.proposed _ (.ok _)) _›
    exact ⟨checked, same, .inr ⟨_, _, ‹read handle.key s = .ok _ _›, obs_branch ‹_› ‹_›, fresh⟩⟩

/-- The interpreter returned a guard status through the published-completion
callback installed by . -/
public def InterpretedPublishedCompletion (worker : Native)
    (read : Key → IO (Evidenced.Observation ByteArray)) (nix : System.FilePath)
    {mode : NativeResult.DescriptorMode} (publish : Completion.PublicationGate mode)
    (handle : DispatchHandle) (echo : Evidence) (result : Authorized.ResolveResult)
    (s t : World) : Prop :=
  interpret worker (fun h e => completePublished worker read nix publish h e)
    ⟨handle, .complete echo⟩ s = .ok (.completion (.decided result)) t

/-- Every positive completion from `completePublished` is either an
exact historical replay or a fresh commit that completed the configured durable
publication gate on the captured closure before entering the reservation guard. -/
public theorem interpreted_published_completion {worker : Native}
    {read : Key → IO (Evidenced.Observation ByteArray)}
    {nix : System.FilePath} {mode : NativeResult.DescriptorMode}
    {publish : Completion.PublicationGate mode}
    {handle : DispatchHandle} {echo : Evidence}
    {result : Authorized.ResolveResult} {s t : World}
    (called : InterpretedPublishedCompletion worker read nix publish handle echo result s t)
    (positive : result = .committed ∨ result = .alreadyCommitted) :
    Completion.PublishedSource worker read nix publish handle echo result s t := by
  apply Triple.of_ok called
  unfold interpret completePublished completionReply
  vcgen
  all_goals simp only [Control.Reply.completion.injEq, Control.CompletionReply.decided.injEq] at *
  all_goals try contradiction
  all_goals subst_vars
  · obtain ⟨same, eq, henc, hrec⟩ :=
      complete_source_terminal ‹NativeResult.read handle _ mode = some _› positive
    exact ⟨_, same, .inl ⟨eq, by simpa [← henc] using ‹read handle.key s = .ok _ _›, hrec⟩⟩
  · obtain ⟨checked, same, _, fresh⟩ := Completion.fresh_published_proposal_in
      ‹worker.complete handle _ _ = .ok (.proposed _ (.ok _)) _›
    exact ⟨checked, same, .inr ⟨_, _, ‹read handle.key s = .ok _ _›, obs_branch ‹_› ‹_›, fresh⟩⟩

end

end Completion

end Hydra.Agent.Grpc
