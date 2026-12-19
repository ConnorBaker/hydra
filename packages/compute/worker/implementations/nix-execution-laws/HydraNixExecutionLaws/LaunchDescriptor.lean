module

public import HydraNixExecution.LaunchDescriptor
import all HydraNixExecution.LaunchDescriptor

namespace Hydra.Agent.LaunchDescriptor

open Hydra.Agent.ExecutionAuthority

/-- An exact descriptor can select only the configured realization at its
bound alias and only when every specified part of the request agrees. -/
public theorem resolve_exact {lookup : String → Option NixSelection} {value : String}
    {expected : Expected} {selection : NixSelection}
    (decoded : decode value = .ok (.exact expected)) (accepted : resolve lookup value = some selection) :
    lookup expected.profile = some selection ∧
      expected.derivationPath = selection.job.drvPath ∧ expected.outputName = selection.output ∧
      (∀ path, expected.storeDir = some path → path = selection.storeDir.toString) ∧
      (∀ store, expected.originStore = some store → store = selection.origin.store) ∧
      (∀ store, expected.targetStore = some store → store = selection.target.store) ∧
      (∀ path, expected.outputPath = some path →
        (selection.job.outputs.find? (·.1 == expected.outputName)).bind Prod.snd = some path) := by
  have filtered : (lookup expected.profile).filter expected.matches = some selection := by
    simpa only [resolve, decoded, Except.toOption] using accepted
  obtain ⟨found, agrees⟩ := Option.filter_eq_some_iff.mp filtered
  simp only [Expected.matches, Bool.and_eq_true, Option.all_eq_true, beq_iff_eq, and_assoc] at agrees
  exact ⟨found, agrees⟩

end Hydra.Agent.LaunchDescriptor
