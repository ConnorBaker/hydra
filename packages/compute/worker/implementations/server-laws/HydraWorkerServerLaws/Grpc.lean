module

public import HydraWorkerServer.Grpc
public import HydraWorkerRpc.Grpc
public import HydraWorkerServer.Grpc.Completion
import HydraFoundationProof.WP
public import HydraNixExecution.NativeResult
public import HydraWorker.ExecutionAuthority.Core
public import HydraWorkerServerLaws.Grpc.Completion
import all HydraWorkerServer.Grpc
import all HydraNixExecution.NativeResult

namespace Hydra.Agent.Grpc

open Hydra.Agent.ExecutionAuthority Hydra.Completion Hydra.WorkerExecution Hydra.WP Std.WP

private theorem eio_bind_ok {α β : Type} {x : IO α} {f : α → IO β}
    {b : β} {s t : ST.Internal.Void IO.RealWorld} (ok : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok ok
  refine Triple.bind x f (fun a u => x s = .ok a u) ?_ ?_
  · refine Triple.intro fun u hu => ?_
    rw [EIO.wp_apply_eq]
    cases hxs : x u with
    | ok a u' => subst hu; exact hxs
    | error => trivial
  · intro a
    refine Triple.intro fun u ha => ?_
    rw [EIO.wp_apply_eq]
    cases hfa : f a u with
    | ok r v => intro hr hv; subst hr hv; exact ⟨a, u, ha, hfa⟩
    | error => trivial

private theorem eio_pure_ok {α : Type} {a b : α} {s t : ST.Internal.Void IO.RealWorld}
    (ok : (pure a : IO α) s = .ok b t) : a = b ∧ s = t :=
  Triple.of_ok ok (Triple.pure a fun _ hs hr ht => ⟨hr, hs.symm.trans ht⟩)

private theorem eio_pure {α : Type} (a : α) (s : ST.Internal.Void IO.RealWorld) :
    (pure a : IO α) s = .ok a s :=
  Triple.ok_of (Triple.pure a fun _ hs => by subst hs; exact ⟨rfl, rfl⟩)

private theorem eio_map_ok {α β : Type} {f : α → β} {x : IO α} {b : β}
    {s t : ST.Internal.Void IO.RealWorld} (ok : (f <$> x) s = .ok b t) :
    ∃ a, x s = .ok a t ∧ f a = b := by
  rw [map_eq_pure_bind] at ok
  obtain ⟨a, u, hx, hp⟩ := eio_bind_ok ok
  obtain ⟨rfl, rfl⟩ := eio_pure_ok hp
  exact ⟨a, hx, rfl⟩

private theorem eio_map_of_ok {α β : Type} (f : α → β) {x : IO α} {a : α}
    {s t : ST.Internal.Void IO.RealWorld} (hx : x s = .ok a t) :
    (f <$> x) s = .ok (f a) t := by
  rw [map_eq_pure_bind, EIO.bind_of_ok _ hx]
  exact eio_pure (f a) t

private theorem ofExcept_ok_inv {ε α : Type} [ToString ε] {e : Except ε α} {a : α}
    {s t : ST.Internal.Void IO.RealWorld} (ok : IO.ofExcept e s = .ok a t) :
    e = .ok a ∧ s = t := by
  have hwp := (Spec.ofExcept_IO e
    (fun r u => r = a → u = t → e = .ok a ∧ s = t)
    (fun _ _ => True)).le_wp s ⟨fun _ he hr hu => by subst hr hu; exact ⟨he, rfl⟩, fun _ _ => trivial⟩
  rw [EIO.wp_apply_eq, ok] at hwp
  exact hwp rfl rfl

private theorem ofExcept_ok_eq {ε α : Type} [ToString ε] (a : α)
    (s : ST.Internal.Void IO.RealWorld) :
    (IO.ofExcept (Except.ok a : Except ε α)) s = .ok a s := by
  apply Triple.ok_of (Triple.intro fun w hw => ?_)
  rw [hw]
  exact (Spec.ofExcept_IO (.ok a : Except ε α) (fun r u => r = a ∧ u = s) (fun _ _ => False)).le_wp s
    ⟨fun _ h => by cases h; exact ⟨rfl, rfl⟩, fun _ h => by cases h⟩

section Observation

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- The native interpreter returned a snapshot for this handle.
Delivery of the reply to any particular caller is a separate premise. -/
public def Interpreted (worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision)
    (handle : DispatchHandle) (snap : Snapshot) (s t : Token) : Prop :=
  ∃ complete, interpret worker complete ⟨handle, .observe⟩ s =
    .ok (.observation (some snap)) t

section
set_option experimental.vcgen true

/-- The interpreter preserves the exact worker phase and IO boundaries.
Only a bundle with selected evidence becomes a positive local reply. -/
public theorem interpreted_observation {worker : Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {handle : DispatchHandle} {snap : Snapshot} {s t : Token}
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
    {snap : Snapshot} {s u t : ST.Internal.Void IO.RealWorld}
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
    {r : Authorized.ResolveResult} {s t : ST.Internal.Void IO.RealWorld}
    (call : worker.complete h (fun result => pure <|
      if result.toOption.bind NativeResult.evidenceOf = some echo then some .succeeded else none) s =
        .ok (.proposed .succeeded (.ok r)) t) :
    ordinaryControl worker ⟨h, .complete echo⟩ s = .ok (.completion (.decided r)) t := by
  simp only [ordinaryControl, interpret]
  refine eio_map_of_ok Control.Reply.completion ?_
  rw [EIO.bind_of_ok _ call]
  simp only [completionReply]
  exact eio_map_of_ok Control.CompletionReply.decided (ofExcept_ok_eq r t)

end

section Completion

local notation "Token" => ST.Internal.Void IO.RealWorld

local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
  (Evidenced.Decision ByteArray)

/-- One interpreted request with the completion callback installed by
`registerEvidenced`. Route checks and delivery happen outside this call. -/
public def InterpretedCommand (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (command : Command) (reply : Reply)
    (s t : Token) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  interpret worker (fun h e => completeEvidenced worker read nix h e mode) ⟨handle, command⟩ s = .ok reply t

/-- The interpreter returned a guard status for this exact request through
the evidenced callback installed by `registerEvidenced`. The supplied read
must observe the same history as the worker for a ledger interpretation. -/
public def InterpretedCompletion (worker : Native) (read : Key → IO (Evidenced.Observation ByteArray))
    (nix : System.FilePath) (handle : DispatchHandle) (echo : Evidence)
    (result : Authorized.ResolveResult) (s t : Token) (mode : NativeResult.DescriptorMode := .exact) : Prop :=
  interpret worker (fun h e => completeEvidenced worker read nix h e mode) ⟨handle, .complete echo⟩ s =
    .ok (.completion (.decided result)) t

section
set_option experimental.vcgen true

variable {worker : Native} {read : Key → IO (Evidenced.Observation ByteArray)}
    {nix : System.FilePath} {handle : DispatchHandle} {s t : Token}

/-- The binding result comes from this worker at precisely these boundaries. -/
public theorem InterpretedCommand.bind {result}
    (call : InterpretedCommand worker read nix handle .bind (.binding result) s t) :
    worker.bind handle s = .ok result t := by
  unfold InterpretedCommand interpret at call
  dsimp only at call
  obtain ⟨r, hr, heq⟩ := eio_map_ok call
  cases heq
  exact hr

/-- The launch result comes from this worker at precisely these boundaries. -/
public theorem InterpretedCommand.start {result}
    (call : InterpretedCommand worker read nix handle .start (.start result) s t) :
    worker.start handle s = .ok result t := by
  unfold InterpretedCommand interpret at call
  dsimp only at call
  obtain ⟨r, hr, heq⟩ := eio_map_ok call
  cases heq
  exact hr

/-- A snapshot reply gives the original interpreter observation. -/
public theorem InterpretedCommand.observation {snap}
    (call : InterpretedCommand worker read nix handle .observe (.observation (some snap)) s t) :
    Interpreted worker handle snap s t :=
  ⟨completeEvidenced worker read nix, call⟩

end

/-- Historical success requires the exact canonical receipt and echoed
evidence. A fresh proposal instead comes from this worker's observation,
successful capture and guarded call. Either branch can report replay. -/
public theorem interpreted_completion {worker : Native}
    {read : Key → IO (Evidenced.Observation ByteArray)}
    {nix : System.FilePath} {handle : DispatchHandle} {echo : Evidence}
    {result : Authorized.ResolveResult} {s t : Token} {mode : NativeResult.DescriptorMode}
    (called : InterpretedCompletion worker read nix handle echo result s t mode)
    (positive : result = .committed ∨ result = .alreadyCommitted) :
    Completion.Source worker read nix handle echo result s t mode := by
  unfold InterpretedCompletion interpret at called
  dsimp only at called
  obtain ⟨rep, hrep0, heq0⟩ := eio_map_ok called
  cases heq0
  unfold completeEvidenced at hrep0
  obtain ⟨history, u, hread, rest⟩ := eio_bind_ok hrep0
  cases history with
  | unknown | pending =>
    obtain ⟨res, _, hsub, hrep⟩ := eio_bind_ok rest
    cases res with
    | unknown | noReply | abstained =>
      simp only [completionReply] at hrep
      cases (eio_pure_ok hrep).1
    | proposed decision receipt =>
      simp only [completionReply] at hrep
      obtain ⟨_, hdec, hrep_eq⟩ := eio_map_ok hrep
      obtain ⟨hexc, rfl⟩ := ofExcept_ok_inv hdec
      cases hexc
      cases hrep_eq
      obtain ⟨checked, same, _, fresh⟩ := Completion.fresh_proposal_in hsub
      exact ⟨checked, same, .inr ⟨_, _, hread, by simp, fresh⟩⟩
  | terminal decision =>
    cases decision with
    | cancelled =>
      obtain ⟨res, _, hsub, hrep⟩ := eio_bind_ok rest
      cases res with
      | unknown | noReply | abstained =>
        simp only [completionReply] at hrep
        cases (eio_pure_ok hrep).1
      | proposed decision receipt =>
        simp only [completionReply] at hrep
        obtain ⟨_, hdec, hrep_eq⟩ := eio_map_ok hrep
        obtain ⟨hexc, rfl⟩ := ofExcept_ok_inv hdec
        cases hexc
        cases hrep_eq
        obtain ⟨checked, same, _, fresh⟩ := Completion.fresh_proposal_in hsub
        exact ⟨checked, same, .inr ⟨_, _, hread, by simp, fresh⟩⟩
    | failed =>
      cases (eio_pure_ok rest).1
    | succeeded bytes =>
      dsimp only at rest
      cases decoded : NativeResult.read handle bytes mode with
      | none =>
        simp only [decoded] at rest
        cases (eio_pure_ok rest).1
      | some receipt =>
        simp only [decoded] at rest
        obtain ⟨heq, rfl⟩ := eio_pure_ok rest
        split at heq
        · rename_i same
          cases heq
          refine ⟨receipt, same, .inl ⟨rfl, ?_, ?_⟩⟩ <;>
            rwa [Completion.read_encode decoded]
        · cases heq
          simp at positive

/-- The interpreter returned a guard status through the published-completion
callback installed by . -/
public def InterpretedPublishedCompletion (worker : Native)
    (read : Key → IO (Evidenced.Observation ByteArray)) (nix : System.FilePath)
    {mode : NativeResult.DescriptorMode} (publish : Completion.PublicationGate mode)
    (handle : DispatchHandle) (echo : Evidence) (result : Authorized.ResolveResult)
    (s t : Token) : Prop :=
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
    {result : Authorized.ResolveResult} {s t : Token}
    (called : InterpretedPublishedCompletion worker read nix publish handle echo result s t)
    (positive : result = .committed ∨ result = .alreadyCommitted) :
    Completion.PublishedSource worker read nix publish handle echo result s t := by
  unfold InterpretedPublishedCompletion interpret at called
  dsimp only at called
  obtain ⟨rep, hrep0, heq0⟩ := eio_map_ok called
  cases heq0
  unfold completePublished at hrep0
  obtain ⟨history, u, hread, rest⟩ := eio_bind_ok hrep0
  cases history with
  | unknown | pending =>
    obtain ⟨res, _, hsub, hrep⟩ := eio_bind_ok rest
    cases res with
    | unknown | noReply | abstained =>
      simp only [completionReply] at hrep
      cases (eio_pure_ok hrep).1
    | proposed decision receipt =>
      simp only [completionReply] at hrep
      obtain ⟨_, hdec, hrep_eq⟩ := eio_map_ok hrep
      obtain ⟨hexc, rfl⟩ := ofExcept_ok_inv hdec
      cases hexc
      cases hrep_eq
      obtain ⟨checked, same, _, fresh⟩ := Completion.fresh_published_proposal_in hsub
      exact ⟨checked, same, .inr ⟨_, _, hread, by simp, fresh⟩⟩
  | terminal decision =>
    cases decision with
    | cancelled =>
      obtain ⟨res, _, hsub, hrep⟩ := eio_bind_ok rest
      cases res with
      | unknown | noReply | abstained =>
        simp only [completionReply] at hrep
        cases (eio_pure_ok hrep).1
      | proposed decision receipt =>
        simp only [completionReply] at hrep
        obtain ⟨_, hdec, hrep_eq⟩ := eio_map_ok hrep
        obtain ⟨hexc, rfl⟩ := ofExcept_ok_inv hdec
        cases hexc
        cases hrep_eq
        obtain ⟨checked, same, _, fresh⟩ := Completion.fresh_published_proposal_in hsub
        exact ⟨checked, same, .inr ⟨_, _, hread, by simp, fresh⟩⟩
    | failed =>
      cases (eio_pure_ok rest).1
    | succeeded bytes =>
      dsimp only at rest
      cases decoded : NativeResult.read handle bytes mode with
      | none =>
        simp only [decoded] at rest
        cases (eio_pure_ok rest).1
      | some receipt =>
        simp only [decoded] at rest
        obtain ⟨heq, rfl⟩ := eio_pure_ok rest
        split at heq
        · rename_i same
          cases heq
          refine ⟨receipt, same, .inl ⟨rfl, ?_, ?_⟩⟩ <;>
            rwa [Completion.read_encode decoded]
        · cases heq
          simp at positive

end Completion

end Hydra.Agent.Grpc
