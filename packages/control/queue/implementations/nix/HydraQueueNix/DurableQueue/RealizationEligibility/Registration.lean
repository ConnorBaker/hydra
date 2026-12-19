module

public import HydraQueue.DurableQueue.RegistrationAdmission
public import Lean.Data.Json
import HydraWorker.LaunchDescriptor.Core

/-! Provision the logical registration policy without loading the Nix execution adapter. -/

namespace Hydra.Controller.DurableQueue.RealizationEligibility

open Hydra.Agent
open Lean (Json)

private def registration (fields : Json) (worker : String) (claimant : UInt64)
    (profile : String) : Except String RegistrationAdmission.ManagedPolicy := do
  let origin ← fields.getObjValAs? String "metadataOrigin"
  let systems ← fields.getObjValAs? (Array String) "systems"
  let policy : RegistrationAdmission.ManagedPolicy :=
    ⟨worker, claimant, profile, RegistrationAdmission.canonicalSystems systems, origin⟩
  unless LaunchDescriptor.validProfile profile && policy.valid do
    throw "invalid managed registration policy"
  return policy

/-- Provision only the logical policy. The metadata store address is local
to a scheduler and may change without changing the admission decision. -/
public def provisionManaged (json : Json) (worker : String) (claimant : UInt64)
    (profile : String) : Except String (Option RegistrationAdmission.ManagedPolicy) := do
  let some fields := (← json.getObj?).get? "realizationEligibility" | return none
  for (key, _) in (← fields.getObj?).toList do
    unless key == "systems" || key == "metadataOrigin" do
      throw s!"unsupported managed registration policy field: {key}"
  some <$> registration fields worker claimant profile

end Hydra.Controller.DurableQueue.RealizationEligibility
