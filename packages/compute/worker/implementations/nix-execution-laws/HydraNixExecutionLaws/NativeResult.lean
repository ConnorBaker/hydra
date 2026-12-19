module

public import HydraNixExecution.NativeResult
import all HydraNixExecution.NativeResult

namespace Hydra.Agent.NativeResult

open Hydra.Protocol.WorkerControl (Evidence)

/-- A decoded historical result agrees with the selected named output
and any known path in the exact grant. -/
private theorem Receipt.selected_output {handle : Dispatch} {mode : DescriptorMode}
    (receipt : Receipt handle mode) {expected : LaunchDescriptor.Expected}
    (decoded : mode.decode handle.dispatch.descriptor = .ok (.exact expected)) :
    receipt.result.derivationPath = expected.derivationPath ∧
      receipt.result.outputName = expected.outputName ∧
      ∀ path, expected.outputPath = some path → receipt.result.path = path := by
  have accepted := receipt.accepted
  simp only [accepts, decoded, Except.toOption, Bool.and_eq_true, beq_iff_eq] at accepted
  rcases accepted with ⟨⟨⟨⟨⟨⟨⟨derivation, output⟩, _⟩, _⟩, _⟩, agrees⟩, _⟩, _⟩
  refine ⟨derivation.symm, output.symm, ?_⟩
  intro path given
  rw [given, Option.all_some, beq_iff_eq] at agrees
  exact agrees.symm

/-- Extract the selection from a receipt in the exact descriptor mode. -/
public theorem Receipt.known_output {handle : Dispatch} (receipt : Receipt handle)
    {expected : LaunchDescriptor.Expected}
    (decoded : LaunchDescriptor.decode handle.dispatch.descriptor = .ok (.exact expected)) :
    receipt.result.derivationPath = expected.derivationPath ∧
      receipt.result.outputName = expected.outputName ∧
      ∀ path, expected.outputPath = some path → receipt.result.path = path :=
  receipt.selected_output decoded

/-- A named receipt agrees with the exact work inside the original demand
descriptor. The encoded receipt still binds the full descriptor. -/
public theorem Receipt.named_output {handle : Dispatch} (receipt : Receipt handle .named)
    {work : String} {expected : LaunchDescriptor.Expected}
    (decoded : LaunchDescriptor.NamedCapacity.interpret handle.dispatch.descriptor = .ok (work, expected)) :
    receipt.result.derivationPath = expected.derivationPath ∧
      receipt.result.outputName = expected.outputName ∧
      ∀ path, expected.outputPath = some path → receipt.result.path = path :=
  receipt.selected_output (by
    rw [DescriptorMode.decode, decoded]
    rfl)

/-- Named evidence comes from the sole output of the checked bundle. -/
public theorem evidenceOf_exact {bundle : Store.Realization.Bundle} {evidence : Evidence}
    (observed : evidenceOf bundle = some evidence) :
    bundle.derivationPath = evidence.derivationPath ∧
      bundle.outputs.toList = [(evidence.outputName, evidence.outputPath)] := by
  unfold evidenceOf at observed
  split at observed
  · rename_i singleton
    obtain ⟨⟨name, path⟩, outputs⟩ := Array.size_eq_one_iff.mp singleton
    simp [outputs] at observed
    cases observed
    exact ⟨rfl, congrArg Array.toList outputs⟩
  · contradiction

end Hydra.Agent.NativeResult
