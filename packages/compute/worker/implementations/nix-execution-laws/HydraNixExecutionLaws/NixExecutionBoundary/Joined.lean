module

public import HydraNixExecutionRecovery.Boundary
public import HydraWorkerLaws.ExecutionAuthority.Terminal
public import HydraWorker.ExecutionAuthority.Completion
import all HydraWorker.ExecutionAuthority.Completion
import all HydraWorkerLaws.ExecutionAuthority.Terminal
public import HydraFoundationProof.WP
import all HydraWorkerFilesystem.ExecutionBoundary
import all HydraWorker.ExecutionAuthority.Core
import all HydraNixExecutionRecovery.Boundary
import all HydraNixExecution.NixExecutionBoundary.Core
public import HydraWorkerLaws.ExecutionAuthority.Completion

namespace Hydra.Agent.NixExecutionBoundary

open Lean Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary
open Hydra.Agent.Recovery Hydra.Agent.Control Hydra.WP Std.WP

local notation "Adapter" => ManagedExecution UInt64 UInt64 String Store.Realization.Bundle

/-- Canonical encoding for a resolved selection and supplied code. The binding
comes from the protected lookup outside these bytes. -/
public def failureRecord (selected : NixSelection) (code : Nat) : String :=
  (toJson (⟨1, .ofSelection selected, code⟩ : JoinedFailure)).compress

private theorem decoded_failure {encoded : String} {protectedOutput : Bool}
    {failure : JoinedFailure}
    (decoded : decodeRetained encoded protectedOutput = some (.joinedFailure failure)) :
    (toJson failure).compress = encoded ∧ failure.version = 1 ∧
    failure.exitCode ≠ 0 ∧ failure.exitCode < UInt32.size := by
  unfold decodeRetained at decoded
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at decoded
  obtain ⟨json, _, rest⟩ := decoded
  split at rest
  case' h_1 =>
    split at rest
    case isTrue => cases rest
  all_goals
    obtain ⟨selected, _, branch⟩ := Option.bind_eq_some_iff.mp rest
    split at branch
    case isFalse => cases branch
    rename_i accepted
    cases branch
    simpa [and_assoc] using accepted

/-- An affirmative failure callback comes from the exact protected binding
and matches the work fields of the freshly resolved local selection. This
identifies the read
and its nonzero exit code without asserting truth of the stored record. -/
public theorem joined_failure_of_open {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {adapter : Adapter} {a b s t : World} {id : ExecutionIdentity}
    {h : DispatchHandle} {recover}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (installed : adapter.recoverJoinedFailure = some recover)
    (ok : recover id h s = .ok true t) :
    ∃ dir u v w x selected code,
      Boundary.reopen config.directory u = .ok dir b ∧
      id = dir.identity ⟨h.key, h.dispatch⟩ ∧
      dir.ledger s = .ok v w ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (failureRecord selected code)) x ∧
      resolve h.dispatch.descriptor x = .ok selected t ∧
      supports selected = true ∧ code ≠ 0 ∧ code < UInt32.size := by
  unfold openExecution at opened
  obtain ⟨_, u, _, rest⟩ := EIO.bind_ok opened
  obtain ⟨dir, v, reopened, done⟩ := EIO.bind_ok rest
  obtain ⟨hd, rfl⟩ := EIO.pure_ok done
  cases hd
  cases installed
  dsimp only at ok
  split at ok
  case isFalse => exact False.elim (Triple.of_ok ok (Triple.pure false fun _ _ h _ => by cases h))
  rename_i same
  obtain ⟨_, w, checked, next⟩ := EIO.bind_ok ok
  obtain ⟨encoded, x, found, rest⟩ := EIO.bind_ok next
  cases encoded
  case none => exact False.elim (Triple.of_ok rest (Triple.pure false fun _ _ h _ => by cases h))
  rename_i bytes
  dsimp only at rest
  cases decoded : decodeRetained bytes protect <;> rw [decoded] at rest
  case none => exact False.elim (Triple.of_ok rest (Triple.pure false fun _ _ h _ => by cases h))
  rename_i command
  cases command
  case succeeded => exact False.elim (Triple.of_ok rest (Triple.pure false fun _ _ h _ => by cases h))
  rename_i failure
  obtain ⟨selected, y, resolved, returned⟩ := EIO.bind_ok rest
  obtain ⟨accepted, rfl⟩ := EIO.pure_ok returned
  obtain ⟨localStore, matching⟩ := Bool.and_eq_true_iff.mp accepted
  obtain ⟨format, version, nonzero, size⟩ := decoded_failure decoded
  obtain ⟨origin, z, ledger, ignored⟩ := EIO.bind_ok checked
  obtain ⟨_, rfl⟩ := EIO.pure_ok ignored
  refine ⟨dir, u, origin, _, x, selected, failure.exitCode, reopened, same, ledger, ?_,
    resolved, localStore, nonzero, size⟩
  have work := of_decide_eq_true matching
  rw [← format] at found
  cases failure
  simp only at work version
  subst_vars
  exact found

end Hydra.Agent.NixExecutionBoundary

namespace Hydra.Agent.ExecutionAuthority.Worker

open Hydra.Agent.NixExecutionBoundary Hydra.Agent.ExecutionBoundary
open Hydra.Agent.Recovery Hydra.Agent.Control Hydra.WP

local notation "Adapter" => ManagedExecution UInt64 UInt64 String Store.Realization.Bundle

/-- Specializing the current-dispatch decision to the configured Nix
callback yields its ordered lookup between the permission read and the
guarded failure proposal. Replays may produce the same protected record. -/
public theorem FailureReceipt.nix {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {adapter : Adapter} {a b s t : World} {h : DispatchHandle}
    {worker : Worker UInt64 UInt64 String Store.Realization.Bundle}
    {journal : ManagedJournal UInt64 UInt64 String}
    (opened : openExecution config resolve protect a = .ok adapter b)
    (accepted : worker.FailureReceipt journal adapter h s t) :
    ∃ dir u permission v origin w x selected code y receipt,
      Boundary.reopen config.directory u = .ok dir b ∧
      journal.read h.key h.dispatch s = .ok (some permission) v ∧
      permission.identity = dir.identity ⟨h.key, h.dispatch⟩ ∧
      dir.ledger v = .ok origin w ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ w = .ok (some (failureRecord selected code)) x ∧
      resolve h.dispatch.descriptor x = .ok selected y ∧
      supports selected = true ∧ code ≠ 0 ∧ code < UInt32.size ∧
      worker.Guard h .failed receipt y t ∧ (receipt = .committed ∨ receipt = .alreadyCommitted) := by
  obtain ⟨p, v, recover, y, receipt, read, identity, installed, positive, call, status⟩ := accepted
  obtain ⟨dir, u, origin, w, x, selected, code, reopened, same, lookup, result, evidence⟩ :=
    joined_failure_of_open opened installed positive
  exact ⟨dir, u, p, v, origin, w, x, selected, code, y, receipt, reopened, read, identity.trans same, lookup,
    result, evidence.1, evidence.2.1, evidence.2.2.1, evidence.2.2.2,
    ⟨worker.execution h, rfl, call⟩, status⟩

end Hydra.Agent.ExecutionAuthority.Worker
