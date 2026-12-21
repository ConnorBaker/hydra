module

public import HydraQueue.NamedRealizationConsumer
public import HydraQueue.BuildIngress
public import HydraNixExecution.NativeResult
public import HydraNixExecutionLaws.NativeResult
public import HydraNixLaws.Realization
public import HydraWorkerLaws.WorkerDispatch.Observation
public import HydraWorkerLaws.WorkerDispatch.RecoveredReport
public import HydraWorkerLaws.ExecutionAuthority.Observation
public import HydraWorker.LaunchDescriptor.NamedCapacity
public import HydraWorker.LaunchDescriptor.Core
public import HydraAuthorityLaws.Execution.RequestResolution
public import HydraFoundationProof.WP
public import HydraQueueLaws.BuildIngress
import all HydraAuthorityLaws.Execution.RequestResolution
import all HydraQueue.NamedRealizationConsumer
import all HydraWorker.WorkerDispatch
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.CompletionSession
import all Init.Control.Except

/-! The named worker's output comparison on a recovered result, active completion
proposals, and the separate question of whether an execution met a requested start bound. -/

namespace Hydra.Controller.NamedRealizationConsumer

open Hydra.WP Std.WP

namespace Replay

open Hydra.Agent Hydra.RequestResolution Hydra.Controller.WorkerDispatch

/-- The exact pure comparison passed to the worker dispatch client. -/
public def matchesOutput (work : LaunchDescriptor.Expected) (e : Control.Evidence) : Bool :=
  agrees work e

/-- A scripted active result. Only the matching completion command can
receive an abstention. A start would receive an unexpected reply. -/
public def scripted : Client where
  send _ cmd := pure <| .ok <| match cmd with
    | .bind => .binding .bound
    | .observe => .observation (some ⟨.active, some (.ok ⟨"drv", "out", "output"⟩)⟩)
    | .complete ⟨"drv", "out", "output"⟩ => .completion .abstained
    | _ => .observation none

/-- Tie the named expectation to the selected work and logical store.
Approval of the enclosing request, policy and placement is separate. -/
public def Selected (build : BuildIngress.Build) (work : LaunchDescriptor.Expected) : Prop :=
  build.derivationPath = work.derivationPath ∧ build.outputName = work.outputName ∧
  build.expectedPath = work.outputPath ∧ some build.storeDir = work.storeDir

/-- A missing expectation leaves the realized path open. A known path
must agree even when derivation and output name already match. -/
public def Fits (build : BuildIngress.Build) (e : Control.Evidence) : Prop :=
  e.derivationPath = build.derivationPath ∧ e.outputName = build.outputName ∧
    ∀ path, build.expectedPath = some path → path = e.outputPath

/-- A policy of reuse for a previously approved local selection. Require
provenance for this caller, accepted build and complete grant. A diagnostic
cannot supply definitive failure under this policy. -/
public def reuse (approved : BuildIngress.Identity → BuildIngress.Build → Control.DispatchHandle → Prop) :
    Policy BuildIngress.Identity BuildIngress.Build UInt64 Control.DispatchHandle Nat Control.Evidence Unit :=
  ⟨fun request attempt result =>
    approved request.principal request.intent attempt.provenance ∧ Fits request.intent result,
    fun _ _ _ => False⟩

/-- Only a local success offers application evidence. -/
public def report (snapshot : Control.Snapshot) : WorkerObservation Control.Evidence Unit :=
  match snapshot.localReply with
  | some (.ok e) => .success e
  | _ => .unconfirmed

local notation "Accepted" => Request BuildIngress.Identity BuildIngress.Build Nat
local notation "Issued" => Attempt UInt64 Control.DispatchHandle Nat

/-- Pair the retained request and the attributed attempt with the exact
descriptor the named consumer interpreted. Time bounds need a separate
classifier. The worker cannot establish registration from this descriptor. -/
public structure Linked (r : Accepted) (a : Issued) (h : Control.DispatchHandle)
    (work : LaunchDescriptor.Expected) : Prop where
  /-- This grant concerns the original request generation. -/
  key : h.key = r.key
  /-- The attempt uses this same handle throughout. -/
  attribution : a.key = h.key ∧ a.claimant = h.dispatch.claimant ∧
    a.assignment = h.dispatch.assignment ∧ a.provenance = h
  /-- The original descriptor decodes to this expectation. -/
  decoded : ∃ inner, LaunchDescriptor.NamedCapacity.interpret h.dispatch.descriptor = .ok (inner, work)
  /-- The caller's selection agrees, including presence of an expected path. -/
  selection : Selected r.intent work
  /-- This local reuse policy has neither an input nor a start cutoff. -/
  reusable : r.inputNotBefore = none ∧ r.startNotBefore = none

variable {r : Accepted} {a : Issued} {h : Control.DispatchHandle} {work : LaunchDescriptor.Expected}
  {approved : BuildIngress.Identity → BuildIngress.Build → Control.DispatchHandle → Prop}

/-- The completion leg uses exactly the evidence admitted by the
request. Abstention makes no further call after the final observation. -/
public def Responds (r : Accepted) (a : Issued)
    (approved : BuildIngress.Identity → BuildIngress.Build → Control.DispatchHandle → Prop)
    (client : Client) (snapshot : Control.Snapshot) (reply : Option Control.CompletionReply)
    (s t : World) : Prop :=
  match reply with
  | none => r.propose (reuse approved) a (report snapshot) = none ∧ s = t
  | some result => ∃ e, r.propose (reuse approved) a (report snapshot) = some (.succeeded e) ∧
      Sent client a.provenance (.complete e) (.completion result) s t

/-- A local diagnostic or a missing local response offers no decision.
The neutral authority state is unchanged regardless of previous evidence. -/
public theorem inconclusive {snapshot : Control.Snapshot}
    (unknown : snapshot.localReply = none ∨ snapshot.localReply = some (.error ()))
    (state : Hydra.Completion.Evidenced.State UInt64 UInt64 String Control.Evidence) :
    r.resolve (reuse approved) a (report snapshot) state = (none, state) := by
  have absent : report snapshot = .unconfirmed := by
    rcases unknown with h | h <;> simp [report, h]
  rw [absent, Request.resolve_unconfirmed]

end Replay

namespace Service

open Hydra.Agent Hydra.Completion WorkerDispatch
open ExecutionAuthority (Worker)
open Hydra.Agent.ExecutionAuthority.Worker.Report
open Relation

local notation "Native" => Worker UInt64 UInt64 String Hydra.Store.Realization.Bundle
local notation "State" => GrantRecovery.State UInt64 UInt64 String

variable {worker : Native} {h : Control.DispatchHandle} {e : Control.Evidence}
    {r : Authorized.ResolveResult} {s t u v : World}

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
  unfold Worker.UsesExecutionAt at installed
  unfold Worker.complete
  erw [EIO.bind_eq, observedAt]
  simp only [localResult, installed, Except.toOption, Option.bind, matched, ↓reduceIte]
  rw [EIO.bind_of_ok _ (EIO.pure_eq _ u)]; dsimp only
  rw [EIO.bind_of_ok _ (EIO.lift_BaseIO_eq _ u), EIO.pure_eq, EIO.toBaseIO_eq_ok.mpr resolved]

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
  rw [advance_observed_iff]
  refine ⟨by simp [Control.Snapshot.replyFitsPhase], u, u, v, bound, ⟨by simp, rfl⟩, seen,
    v, by simpa [policy] using EIO.pure_eq true v, completed⟩

/-- A committed report pins the terminal generation in every extension. -/
public theorem terminal {first last : State}
    (committed : worker.Report h .succeeded .committed first)
    (steps : ReflTransGen GrantRecovery.State.Step
      (first.resolve h.key h.dispatch.claimant h.dispatch.assignment .succeeded).2 last) :
    last.authority h.key = .terminal h.dispatch.assignment .succeeded :=
  (retained committed steps).1

end Service

end Hydra.Controller.NamedRealizationConsumer
