module

public import HydraNixExecution.LaunchScope
import all HydraNixExecution.LaunchScope

namespace Hydra.Agent.LaunchScope

open Hydra.Agent.ExecutionAuthority (NixSelection)
open Hydra.Agent.LaunchDescriptor (Expected)
open Hydra.Evaluator

/-- On acceptance, the launch's expected work is exactly what the retained
descriptor decodes to. -/
public theorem resolve_exact {scope : Scope} {descriptor : String} {expected : Expected}
    {launch : Launch scope expected} (accepted : resolve scope descriptor = .ok ⟨expected, launch⟩) :
    LaunchDescriptor.decode descriptor = .ok (.exact expected) := by
  unfold resolve resolveExact at accepted
  cases decoded : LaunchDescriptor.decode descriptor <;>
    simp [decoded, Bind.bind, Except.bind] at accepted
  rename_i decodedValue
  cases decodedValue <;> simp at accepted
  rename_i retained
  split at accepted <;> simp_all [Pure.pure, Except.pure]

/-- Even across different scope policies, accepting the same descriptor
preserves the same store addresses, derivation, and selected output. The
deployment supplies the pinned Nix executables and physical store identity. -/
public theorem Launch.same_work {first second : Scope} {expected : Expected}
    (left : Launch first expected) (right : Launch second expected) :
    left.selection.origin.store = right.selection.origin.store ∧
    left.selection.target.store = right.selection.target.store ∧
    left.selection.storeDir = right.selection.storeDir ∧
    left.selection.job = right.selection.job ∧ left.selection.output = right.selection.output := by
  have toOrigin := (Option.some.inj (left.route.2.1.symm.trans right.route.2.1))
  have toTarget := (Option.some.inj (left.route.2.2.1.symm.trans right.route.2.2.1))
  have directory := (Option.some.inj (left.route.2.2.2.symm.trans right.route.2.2.2))
  exact ⟨toOrigin, toTarget, congrArg System.FilePath.mk directory, rfl, rfl⟩

end Hydra.Agent.LaunchScope
