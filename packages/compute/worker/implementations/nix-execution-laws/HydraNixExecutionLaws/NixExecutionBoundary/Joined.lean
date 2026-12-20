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
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp (by simpa [Option.bind_eq_bind] using decoded)
  split at rest
  case' h_1 => split at rest; case isTrue => cases rest
  all_goals
    obtain ⟨_, _, branch⟩ := Option.bind_eq_some_iff.mp rest
    split at branch
    case isFalse => cases branch
    rename_i accepted; cases branch; simpa [and_assoc] using accepted

section
set_option experimental.vcgen true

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
  cases hd; cases installed
  apply Triple.of_ok (P := _root_.id (∃ dir u w x y selected code,
      Boundary.reopen config.directory u = .ok dir v ∧
      id = dir.identity ⟨h.key, h.dispatch⟩ ∧
      dir.ledger s = .ok w x ∧
      dir.recoverResult ⟨h.key, h.dispatch⟩ x = .ok (some (failureRecord selected code)) y ∧
      resolve h.dispatch.descriptor y = .ok selected t ∧
      supports selected = true ∧ code ≠ 0 ∧ code < UInt32.size)) ok
  vcgen
  dsimp only [_root_.id]
  obtain ⟨format, _, nonzero, size⟩ :=
    decoded_failure ‹decodeRetained _ protect = some (.joinedFailure _)›
  simp_all only [Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨localStore, matching⟩ := ‹_ ∧ _›
  cases ‹JoinedFailure›
  simp only at matching
  subst_vars
  exact ⟨dir, u, _, _, _, _, _, reopened, rfl, ‹_›, ‹_›, ‹_›, localStore, nonzero, size⟩

end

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
