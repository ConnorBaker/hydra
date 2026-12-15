module

public import HydraNixExecution.NativeResult
public import HydraQueueLaws.NamedRealizationConsumer.Replay
public import HydraWorker.WorkerDispatch.Observation
public import HydraWorkerLaws.WorkerDispatch.RecoveredReport
import HydraFoundation.EST
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Report
import all HydraWorker.WorkerDispatch
import all Init.System.ST
import all Init.System.IO
import all Init.Control.Except

namespace Hydra.Controller.NamedRealizationConsumer.Service

open Hydra.Agent Hydra.Completion WorkerDispatch
open ExecutionAuthority (Worker)
open Hydra.Agent.ExecutionAuthority.Worker.Report
open Relation

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Native" => Worker UInt64 UInt64 String Hydra.Store.Realization.Bundle
local notation "State" => GrantRecovery.State UInt64 UInt64 String

variable {worker : Native} {h : Control.DispatchHandle} {e : Control.Evidence}
    {r : Authorized.ResolveResult} {s t u v : Token}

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
  erw [Hydra.EST.bind_apply, observedAt]
  simp only [localResult]
  unfold Worker.UsesExecutionAt at installed
  simp only [installed, Except.toOption, Option.bind, matched, ↓reduceIte]
  let action := authority.resolve h.key h.dispatch.claimant h.dispatch.assignment .succeeded
  change EST.Out.ok (ExecutionAuthority.CompletionResult.proposed Outcome.succeeded
    (action.toBaseIO u).val) (action.toBaseIO u).state = _
  unfold action EIO.toBaseIO
  rw [resolved]

private theorem step {α β : Type} {x : ExceptT Error IO α} {a : α}
    (f : α → ExceptT Error IO β) (ok : x.run s = .ok (.ok a) t) :
    (x >>= f).run s = (f a).run t := by
  change EST.bind x.run (ExceptT.bindCont f) s = _
  unfold EST.bind
  rw [ok]
  rfl

private theorem success {client : Client} {grant : Grant} {cmd : Control.Command} {reply : Control.Reply}
    (ok : Sent client grant.handle cmd reply s t) :
    (client.call grant cmd).run s = .ok (.ok reply) t := by
  change EST.bind (client.send grant.handle cmd).toIO (fun y => pure (y.mapError (Error.command cmd))) s = _
  unfold Sent at ok
  unfold EST.bind
  rw [ok]
  rfl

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
    rfl
  have seen' : (client.observe grant).run u =
      .ok (.ok (some ⟨.active, some (.ok e)⟩)) v := by
    unfold Client.observe
    rw [step _ (success seen)]
    rfl
  unfold Client.advance
  rw [step _ bound']
  simp only [↓reduceIte]
  rw [step _ seen']
  change (client.propose grant (pure <| Replay.matchesOutput work ·)
    (some ⟨.active, some (.ok e)⟩) none).run v = _
  simp only [Client.propose, Option.bind, policy]
  erw [step _ (success completed)]
  rfl

/-- A committed report pins the terminal generation in every extension. -/
public theorem terminal {first last : State}
    (committed : worker.Report h .succeeded .committed first)
    (steps : ReflTransGen GrantRecovery.State.Step
      (first.resolve h.key h.dispatch.claimant h.dispatch.assignment .succeeded).2 last) :
    last.authority h.key = .terminal h.dispatch.assignment .succeeded :=
  (retained committed steps).1

end Hydra.Controller.NamedRealizationConsumer.Service
