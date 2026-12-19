module

public import HydraNixExecution.NativeResult
public import HydraQueueNixLaws.NamedRealizationConsumer.Replay
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerLaws.WorkerDispatch.RecoveredReport
import HydraFoundationProof.WP
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Report
import all HydraWorker.WorkerDispatch
import all Init.Control.Except
public import HydraWorkerLaws.ExecutionAuthority.Completion

namespace Hydra.Controller.NamedRealizationConsumer.Service

open Hydra.Agent Hydra.Completion WorkerDispatch
open ExecutionAuthority (Worker)
open Hydra.Agent.ExecutionAuthority.Worker.Report
open Relation
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Native" => Worker UInt64 UInt64 String Hydra.Store.Realization.Bundle
local notation "State" => GrantRecovery.State UInt64 UInt64 String

variable {worker : Native} {h : Control.DispatchHandle} {e : Control.Evidence}
    {r : Authorized.ResolveResult} {s t u v : Token}

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem bind_apply {ε α β : Type} (x : EIO ε α) (f : α → EIO ε β) (s : Token) :
    (x >>= f) s = match x s with
      | .ok a u => f a u
      | .error e u => .error e u := by
  cases hx : x s with
  | ok a u => exact EIO.bind_of_ok _ hx
  | error e u => exact EIO.bind_of_error _ hx

private theorem lift_base_apply {ε α : Type} (x : BaseIO α) (s : Token) :
    (liftM x : EIO ε α) s = .ok (x s).val (x s).state := by
  cases hx : x s with
  | mk a u =>
    apply Triple.ok_of
    vcgen <;> grind

end

/-- A matching result at the worker and a returned guard answer suffice
for the ordinary handler to propose success. -/
public theorem propose {observed : ExecutionAuthority.Observation Hydra.Store.Realization.Bundle}
    {bundle : Hydra.Store.Realization.Bundle}
    (observedAt : worker.observe h s = .ok (some observed) u)
    (localResult : observed.reply = some (.ok bundle))
    (matched : NativeResult.evidenceOf bundle = some e)
    (guard : worker.Guard h .succeeded r u t) :
    worker.complete h (fun result => pure <|
      if result.toOption.bind NativeResult.evidenceOf = some e then some .succeeded else none) s =
        .ok (.proposed .succeeded (.ok r)) t := by
  obtain ⟨authority, installed, resolved⟩ := guard
  unfold Worker.complete
  erw [bind_apply, observedAt]
  simp only [localResult]
  unfold Worker.UsesExecutionAt at installed
  simp only [installed, Except.toOption, Option.bind, matched, ↓reduceIte]
  let action := authority.resolve h.key h.dispatch.claimant h.dispatch.assignment .succeeded
  rw [EIO.bind_of_ok _ (pure_apply _ u)]
  dsimp only
  rw [EIO.bind_of_ok _ (lift_base_apply action.toBaseIO u)]
  rw [pure_apply, EIO.toBaseIO_eq_ok.mpr resolved]

private theorem step {α β : Type} {x : ExceptT Error IO α} {a : α}
    (f : α → ExceptT Error IO β) (ok : x.run s = .ok (.ok a) t) :
    (x >>= f).run s = (f a).run t := by
  change (x.run >>= ExceptT.bindCont f) s = _
  rw [EIO.bind_of_ok _ ok]
  rfl

private theorem success {client : Client} {grant : Grant} {cmd : Control.Command} {reply : Control.Reply}
    (ok : Sent client grant.handle cmd reply s t) :
    (client.call grant cmd).run s = .ok (.ok reply) t := by
  unfold Client.call ExceptT.mk
  dsimp only [ExceptT.run]
  unfold Sent at ok
  rw [EIO.bind_of_ok _ (by rw [lift_base_apply, BaseIO.toIO_eq_ok.mp ok])]
  dsimp only
  exact pure_apply _ t

/-- The controller advances directly from the active observation to the
matching completion request without attempting another start. -/
public theorem active {client : Client} {grant : Grant} {work : LaunchDescriptor.Expected}
    (bound : Sent client grant.handle .bind (.binding .bound) s u)
    (seen : Sent client grant.handle .observe
      (.observation (some ⟨.active, some (.ok e)⟩)) u v)
    (policy : Replay.matchesOutput work e = true)
    (completed : Sent client grant.handle (.complete e) (.completion (.decided r)) v t) :
    client.advance grant (pure <| Replay.matchesOutput work ·) s =
      .ok (.ok (.observed (some ⟨.active, some (.ok e)⟩) none (some (.decided r)))) t := by
  have bound' : (client.bind grant).run s = .ok (.ok .bound) u := by
    unfold Client.bind
    rw [step _ (success bound)]
    exact pure_apply _ u
  have seen' : (client.observe grant).run u =
      .ok (.ok (some ⟨.active, some (.ok e)⟩)) v := by
    unfold Client.observe
    rw [step _ (success seen)]
    exact pure_apply _ v
  unfold Client.advance
  rw [step _ bound']
  simp only [↓reduceIte]
  rw [step _ seen']
  change (client.propose grant (pure <| Replay.matchesOutput work ·)
    (some ⟨.active, some (.ok e)⟩) none).run v = _
  unfold Client.propose
  simp only [Option.bind]
  have acceptOk : (liftM (EIO.toBaseIO (pure (Replay.matchesOutput work e) : IO Bool)) :
      ExceptT Error IO (Except IO.Error Bool)).run v = .ok (.ok (.ok true)) v := by
    change (Bind.bind (liftM (EIO.toBaseIO (pure (Replay.matchesOutput work e) : IO Bool)) :
        IO (Except IO.Error Bool)) (fun a => pure (Except.ok a))) v = .ok (.ok (.ok true)) v
    rw [EIO.bind_of_ok _ (by rw [lift_base_apply, EIO.toBaseIO_eq_ok.mpr (pure_apply _ v)])]
    dsimp only
    rw [policy]
    exact pure_apply _ v
  rw [step _ acceptOk]
  dsimp only
  rw [step _ (success completed)]
  exact pure_apply _ t

/-- A committed report pins the terminal generation in every extension. -/
public theorem terminal {first last : State}
    (committed : worker.Report h .succeeded .committed first)
    (steps : ReflTransGen GrantRecovery.State.Step
      (first.resolve h.key h.dispatch.claimant h.dispatch.assignment .succeeded).2 last) :
    last.authority h.key = .terminal h.dispatch.assignment .succeeded :=
  (retained committed steps).1

end Hydra.Controller.NamedRealizationConsumer.Service
