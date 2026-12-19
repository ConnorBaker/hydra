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
  cases decoded : LaunchDescriptor.decode descriptor with
  | error message => simp [resolve, decoded, Bind.bind, Except.bind] at accepted
  | ok decodedValue =>
    cases decodedValue with
    | legacy profile => simp [resolve, decoded, Bind.bind, Except.bind] at accepted
    | exact retained =>
      by_cases matched : acceptsRoute scope retained
      · cases checked : DerivationEvidence.request scope.storeDir (job retained) retained.outputName with
        | error message =>
          simp [resolve, resolveExact, decoded, matched, checked, Bind.bind, Except.bind] at accepted
        | ok request =>
          simp only [resolve, resolveExact, decoded, Bind.bind, Except.bind, dite_eq_left matched,
            checked, Pure.pure, Except.pure, Except.ok.injEq] at accepted
          cases congrArg Sigma.fst accepted
          rfl
      · simp [resolve, resolveExact, decoded, matched, Bind.bind, Except.bind] at accepted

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
