module

public import HydraWorkerFilesystemLaws.NixExecutionBoundary.Joined
public import HydraExecutionLaws.RequestResolution
import all HydraWorker.ExecutionAuthority.Core
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Terminal
import all HydraExecutionLaws.RequestResolution
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! The managed worker's terminal option counts a retained joined exit as
failure. The accepted request must independently authorize that decision. -/

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Agent.NixExecutionBoundary Hydra.Agent.ExecutionBoundary
open Hydra.Agent.Recovery Hydra.Agent.Control Hydra.RequestResolution

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Adapter" => ManagedExecution UInt64 UInt64 String Store.Realization.Bundle
local notation "Native" => Worker UInt64 UInt64 String Store.Realization.Bundle
local notation "Journal" => ManagedJournal UInt64 UInt64 String

variable {worker : Native} {journal : Journal} {adapter : Adapter}
  {h : DispatchHandle} {s t : Token}

private theorem lifted {x : IO Settlement} {r : Settlement}
    (ok : x s = .ok r t) :
    (liftM x.toBaseIO : IO _) s = .ok (.ok r) t := by
  change BaseIO.toEIO x.toBaseIO s = _
  unfold BaseIO.toEIO EIO.toBaseIO
  rw [ok]

/-- A negative callback for a current, authorized occurrence ends a
one-row page at the callback's own return. Neither guarded resolution
nor retirement follows this read. -/
public theorem negative_page {permission : ManagedPermission} {recover}
    {authority : Hydra.Completion.Execution UInt64 UInt64 String Hydra.Completion.Outcome}
    {after : Option ManagedCursor} {a b c : Token}
    (installed : worker.ManagedSource journal adapter)
    (uses : worker.UsesExecutionAt h authority)
    (page : journal.unsettled adapter.scope { after, limit := some 1 } s =
      .ok #[⟨h.key, h.dispatch, (adapter.identity h).occurrence⟩] a)
    (current : authority.dispatch h.key a = .ok (some h.dispatch) b)
    (claim : journal.read h.key h.dispatch b = .ok (some permission) c)
    (same : permission.identity = adapter.identity h)
    (callback : adapter.recoverJoinedFailure = some recover)
    (negative : recover (adapter.identity h) h c = .ok false t) :
    (worker.withTerminalJoinedFailure h.dispatch.claimant).reconcileManagedPage after 1 s =
      .ok (some (⟨h.key, h.dispatch, (adapter.identity h).occurrence⟩ :
        ManagedBinding UInt64 UInt64 String).cursor, #[(h, .ok .busy)]) t := by
  unfold ManagedSource at installed
  unfold UsesExecutionAt at uses
  have entry : (worker.withTerminalJoinedFailure h.dispatch.claimant).recoverBinding journal adapter
      ⟨h.key, h.dispatch, (adapter.identity h).occurrence⟩ true a =
      .ok (h, .ok .busy) t := by
    unfold recoverBinding
    refine Hydra.EST.bind_ok.mpr ⟨.ok .busy, t, lifted ?_, rfl⟩
    simp only [withTerminalJoinedFailure, uses, ↓reduceIte, callback]
    refine Hydra.EST.bind_ok.mpr ⟨_, b, current, ?_⟩
    simp only [↓reduceIte]
    refine Hydra.EST.bind_ok.mpr ⟨some permission, c, ?_, ?_⟩
    · unfold managedPermission
      refine Hydra.EST.bind_ok.mpr ⟨_, c, claim, ?_⟩
      simp only [Option.filter, same, decide_true, ↓reduceIte]
      rfl
    simp only [Option.isSome_some, ↓reduceIte]
    refine Hydra.EST.bind_ok.mpr ⟨_, t, negative, ?_⟩
    rfl
  unfold reconcileManagedPage
  rw [show (worker.withTerminalJoinedFailure h.dispatch.claimant).managed = some (journal, adapter)
    from installed]
  refine Hydra.EST.bind_ok.mpr ⟨_, a, page, ?_⟩
  refine Hydra.EST.bind_ok.mpr ⟨#[(h, .ok .busy)], t, ?_, rfl⟩
  rw [Array.mapM, Array.mapM.map, dite_eq_left (by simp)]
  refine Hydra.EST.bind_ok.mpr ⟨_, t, entry, ?_⟩
  rw [Array.mapM.map, dite_eq_right (by simp)]
  rfl

/-- The fields needed to attribute a negative result. The directory and
journal supply the binding, the retained record supplies work and status. -/
public structure JoinedExit where
  /-- The exact generation, operation and dispatch presented for completion. -/
  handle : DispatchHandle
  /-- The occurrence and boundary recorded in the launch journal. -/
  identity : ExecutionIdentity
  /-- The work resolved from the grant descriptor at recovery. -/
  selection : NixSelection
  /-- The status in the retained joined-command record. -/
  code : Nat

variable {Principal : Type}

local notation "Accepted" => Request Principal NixSelection Nat
local notation "Issued" => Attempt UInt64 (DispatchHandle × ExecutionIdentity) Nat

/-- The failure side of the accepted policy. Original approval and
trustworthy evidence of this command's exit are independent. Neither
follows from the worker's terminal option. Preserve the success rule. -/
public def joinedPolicy (success : Accepted → Issued → Evidence → Prop)
    (approved : Accepted → DispatchHandle → ExecutionIdentity → Prop)
    (authentic : JoinedExit → Prop) (definitive : Accepted → Nat → Prop) :
    Policy Principal NixSelection UInt64 (DispatchHandle × ExecutionIdentity) Nat Evidence JoinedExit where
  acceptsOutput := success
  establishesFailure request attempt exit :=
    attempt.key = exit.handle.key ∧ attempt.claimant = exit.handle.dispatch.claimant ∧
    attempt.assignment = exit.handle.dispatch.assignment ∧
    attempt.provenance = (exit.handle, exit.identity) ∧
    request.intent = exit.selection ∧ approved request exit.handle exit.identity ∧
    authentic exit ∧ exit.code ≠ 0 ∧ exit.code < UInt32.size ∧ definitive request exit.code

/-- The comparison extends to the entire neutral history transition for
the handle used by the worker. Policy abstention supplies no receipt,
even when the guard would replay an existing decision. -/
public theorem joined_transition_iff (request : Accepted) (attempt : Issued) (exit : JoinedExit)
    (success : Accepted → Issued → Evidence → Prop)
    (approved : Accepted → DispatchHandle → ExecutionIdentity → Prop)
    (authentic : JoinedExit → Prop) (definitive : Accepted → Nat → Prop)
    (history : Hydra.Completion.Evidenced.State UInt64 UInt64 String Evidence) :
    let policy := joinedPolicy success approved authentic definitive
    request.resolve policy attempt (.failure exit) history =
        (history.resolve exit.handle.key exit.handle.dispatch.claimant exit.handle.dispatch.assignment
          .failed).map some id ↔
      request.propose policy attempt (.failure exit) = some .failed := by
  intro policy
  rw [Request.resolve]
  cases offered : request.propose policy attempt (.failure exit) with
  | none => simp [Prod.map]
  | some decision =>
    obtain ⟨admitted, status⟩ := (Request.propose_eq_some_iff ..).mp offered
    obtain ⟨_, key, claimant, assignment, _⟩ := admitted
    cases status
    simp only [key, claimant, assignment]

/-- The exact failure receipt supplies a candidate for the original
request. A matching code alone cannot establish the protected origin,
the approved grant or the request's terminal classification. -/
public theorem FailureReceipt.policy_iff {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {a b : Token}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (accepted : worker.FailureReceipt journal adapter h s t)
    (request : Accepted) (attempt : Issued)
    (success : Accepted → Issued → Evidence → Prop)
    (approved : Accepted → DispatchHandle → ExecutionIdentity → Prop)
    (authentic : JoinedExit → Prop) (definitive : Accepted → Nat → Prop) :
    ∃ dir u permission v origin w x selected code y receipt,
      Boundary.reopen config.directory u = .ok dir b ∧
      journal.read h.key h.dispatch s = .ok (some permission) v ∧
      permission.identity = dir.identity ⟨h.key, h.dispatch⟩ ∧
      dir.ledger v = .ok origin w ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (failureRecord selected code)) x ∧
      resolve h.dispatch.descriptor x = .ok selected y ∧
      supports selected = true ∧ code ≠ 0 ∧ code < UInt32.size ∧
      worker.Guard h .failed receipt y t ∧ (receipt = .committed ∨ receipt = .alreadyCommitted) ∧
      let exit : JoinedExit := ⟨h, permission.identity, selected, code⟩
      (request.propose (joinedPolicy success approved authentic definitive) attempt (.failure exit) =
          some .failed ↔
        attempt.key = request.key ∧ attempt.key = h.key ∧
        attempt.claimant = h.dispatch.claimant ∧ attempt.assignment = h.dispatch.assignment ∧
        attempt.provenance = (h, permission.identity) ∧ request.intent = selected ∧
        approved request h permission.identity ∧ authentic exit ∧ definitive request code) := by
  obtain ⟨dir, u, permission, v, origin, w, x, selected, code, y, receipt,
    reopened, read, identity, ledger, retained, resolved, localStore, nonzero, fits, guard, status⟩ :=
    accepted.nix opened
  refine ⟨dir, u, permission, v, origin, w, x, selected, code, y, receipt,
    reopened, read, identity, ledger, retained, resolved, localStore, nonzero, fits, guard, status, ?_⟩
  simp [Request.propose_eq_some_iff, Request.admits, joinedPolicy,
    WorkerObservation.proposal, nonzero, fits]

/-- A retry policy leaves the modeled history unchanged, even for a
matching authentic exit. This is a counterexample to enabling terminal
failure for every caller of the same worker. -/
public theorem retry_abstains (request : Accepted) (attempt : Issued) (exit : JoinedExit)
    (success : Accepted → Issued → Evidence → Prop)
    (approved : Accepted → DispatchHandle → ExecutionIdentity → Prop)
    (authentic : JoinedExit → Prop) (definitive : Accepted → Nat → Prop)
    (retry : ¬ definitive request exit.code)
    (history : Hydra.Completion.Evidenced.State UInt64 UInt64 String Evidence) :
    request.resolve (joinedPolicy success approved authentic definitive) attempt (.failure exit)
      history = (none, history) := by
  simp [Request.resolve, Request.propose, Request.admits, joinedPolicy, retry]

end Hydra.Agent.ExecutionAuthority.Worker
