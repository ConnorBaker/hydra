module

public import HydraNixExecution.NixExecutionBoundary.Core
public import HydraNixExecution.ExecutionAuthority
public import HydraNixExecutionRecovery.Boundary
public import HydraFoundationProof.WP
import all HydraNixExecution.NixExecutionBoundary.Core
import all HydraNixExecution.ExecutionAuthority
import all HydraWorkerFilesystem.ExecutionBoundary
import all HydraNixExecutionRecovery.Boundary

namespace Hydra.Agent.NixExecutionBoundary

open Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionBoundary Hydra.Agent.Recovery Hydra.WP Std.WP
open scoped Hydra.WP

/-- Unpack a successful `openExecution` into the reopened boundary and installed callbacks. -/
public theorem openExecution_ok {config : Configuration} {resolve : String → IO NixSelection}
    {protect : Bool} {adapter : ManagedExecution UInt64 UInt64 String Store.Realization.Bundle}
    {a b : World} (opened : openExecution config resolve protect a = .ok adapter b) :
    ∃ dir u pin exec, Boundary.reopen config.directory u = .ok dir b ∧
      adapter = { dir.managed (Output := Store.Realization.Bundle) fun _ =>
          throw (IO.userError "managed Nix requires a detached executor") with
        pinLedger := pin
        recoverResult := some (recoverJoined dir resolve protect)
        recoverJoinedFailure := some fun expected (handle : Handle UInt64 UInt64 String) => do
          unless expected = (dir.managed (Output := Store.Realization.Bundle) fun _ =>
            throw (IO.userError "managed Nix requires a detached executor")).identity handle do
            return false
          discard dir.ledger
          let some encoded ← dir.recoverResult ⟨handle.key, handle.dispatch⟩ | return false
          let some (.joinedFailure failure) := decodeRetained encoded protect | return false
          (fun selected => supports selected && decide (failure.work = Work.ofSelection selected)) <$>
            resolve handle.dispatch.descriptor
        execute := exec } := by
  set_option experimental.vcgen true in
  (apply Triple.of_ok opened; unfold openExecution openExecutionFor openExecutionWith; vcgen)
  subst_vars
  exact ⟨_, _, _, _, ‹Boundary.reopen _ _ = _›, rfl⟩

/-- The extra feature requires a floating output under the requested name
in the selected entry of the observed derivation document. -/
public theorem BuildMode.floating_requires_declaration
    {storeDir : System.FilePath} {job : Evaluator.Iets.Job} {name : String}
    {request : Evaluator.DerivationEvidence.Request storeDir job name}
    {document : Evaluator.DerivationJson.Document}
    (observed : Evaluator.DerivationEvidence.Observation request document)
    (mode : ofDeclaration observed.declaration = .floating) :
    document.find? request.basename = some observed.derivation ∧
      ∃ algorithm method, (name, .floating algorithm method) ∈ observed.derivation.outputs := by
  refine ⟨observed.documents, ?_⟩
  have declared := observed.declares
  cases h : observed.declaration with
  | floating algorithm method => exact ⟨algorithm, method, h ▸ declared⟩
  | _ => simp [h, ofDeclaration] at mode

end Hydra.Agent.NixExecutionBoundary
