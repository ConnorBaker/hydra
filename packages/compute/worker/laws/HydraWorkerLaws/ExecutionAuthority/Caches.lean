module

public import HydraWorkerLaws.ExecutionAuthority.Launch
public import HydraWorkerLaws.ExecutionAuthority.Settlement
public import HydraWorkerSession.Protocol.WorkerControl.Exchange
public import HydraFoundationProof.WP
import all HydraAuthority.WorkerExecution

/-! A phase belongs to one worker cache. A launch claim belongs to the
shared reservation history. Completed handlers remain in both accounts
when their replies are lost. A managed Revoke can report pending even though
another worker has already consumed this permission; track the retirement at
the journal, independently of which replies reached the controller. -/

namespace Hydra.Agent.ExecutionAuthority.Caches
open Hydra.Protocol.WorkerControl
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase StartResult)
open Scoped (Origin)
open Hydra.WP
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A completed local action, including the phase actually sampled or installed. -/
public inductive Action where
  /-- A successful bind may insert a fresh entry or recover an existing entry. -/
  | bind (inserted : Bool) (attached : Phase)
  /-- The cache read at Start can differ from an earlier preflight check. -/
  | start (read : Phase) (result : StartResult)
  /-- A positive observation records the phase of the locked read. -/
  | observe (read : Phase)

/-- One handler and its caller's delivery outcome. The tokens refer only
to the worker invocation. -/
public structure Event where
  /-- The internal action, even for a dropped reply. -/
  action : Action
  /-- Whether the controller heard the response. -/
  delivered : Bool
  /-- Worker input world. -/
  input : Token
  /-- Worker output world. -/
  output : Token

/-- Command attached to the exact origin of this history. -/
@[expose] public def Action.command : Action → Command
  | .bind .. => .bind
  | .start .. => .start
  | .observe .. => .observe

/-- A new pending binding starts from the held phase. Restoration of
consumed or retired authority starts in the recovered phase. -/
@[expose] public def Action.before : Action → Phase
  | .bind true .pending => .held
  | .bind _ p | .start p _ | .observe p => p

/-- Only a fresh handoff moves a Start out of its prior phase. -/
@[expose] public def Action.after : Action → Phase
  | .start _ .started => .active
  | .bind _ p | .start p _ | .observe p => p

variable {OperationId Claimant Descriptor Output Decision : Type}
  [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]
  {worker : Worker OperationId Claimant Descriptor Output Decision}
  {o : String × Handle OperationId Claimant Descriptor} {e : Event}

/-- Actual local IO for the supplied cache and origin. Bind is positive
and the cache never stores the pre-binding held phase. Start requires a
cache hit. A cold worker can report unavailable even for an active claim.
These facts do not require that the controller heard a response. -/
@[expose] public def Event.Ran (worker : Worker OperationId Claimant Descriptor Output Decision)
    (o : String × Handle OperationId Claimant Descriptor) (e : Event) : Prop :=
  worker.ledgerIdentity = some o.1 ∧ worker.Journaled ∧
  match e.action with
  | .bind inserted p => worker.bind o.2 e.input = .ok .bound e.output ∧
      worker.Attachment o.2 e.input e.output inserted p ∧ p ≠ .held
  | .start p result => worker.start o.2 e.input = .ok result e.output ∧
      worker.StartRead o.2 e.input p
  | .observe p => ∃ seen, worker.observe o.2 e.input = .ok (some seen) e.output ∧
      seen.phase = p

/-- Project one handler to the existing local session. -/
public theorem Event.step (ran : e.Ran worker o) (verified : Prop) :
    Step verified e.action.before e.action.command e.action.after := by
  obtain ⟨_, journal, result⟩ := ran
  cases h : e.action <;> rw [h] at result
  · cases ‹Bool›
    · exact .rebound _ result.2.2
    · cases ‹Phase› <;> first | exact .bound | exact .rebound _ result.2.2
  · cases ‹StartResult› with
    | started => obtain rfl := Worker.start_pending result.1 journal result.2; exact .started .pending
    | existing | unavailable => cases ‹Phase› <;> first | exact .preflightRefused | exact .started _
  · exact .observed _

end Hydra.Agent.ExecutionAuthority.Caches
