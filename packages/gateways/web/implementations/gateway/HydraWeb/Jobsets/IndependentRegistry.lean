module

public import HydraRegistry.JobsetRunRegistry.Allocation
public import HydraRegistryRpc.JobsetRunRegistry.Grpc
public import HydraWeb.Jobsets.EvaluationAdmission

/-! Attach a direct evaluation pool to an independently served trigger registry. -/

@[expose] public section

namespace Hydra.Web.Jobsets.EvaluationAdmission

open Lean
open Hydra.Controller.JobsetRunRegistry (InvocationRange Allocation Assignment ScopeOwners)

/-- Independent registry selection. A replacement address must serve the
same owner under the same complete assignment. -/
structure RegistryRoute where
  authority : String
  invocationRanges : Array InvocationRange
  host : String
  port : Nat
  timeoutMs : Option Nat := none
  scopeOwners : Option Json := none

instance : FromJson RegistryRoute where
  fromJson? json := do
    let fields ← json.getObj?
    for (name, _) in fields.toList do
      unless #["authority", "invocationRanges", "host", "port", "timeoutMs", "scopeOwners"].contains name do
        throw s!"unknown independent registry setting {name}"
    return {
      authority := ← json.getObjValAs? String "authority"
      invocationRanges := ← json.getObjValAs? (Array InvocationRange) "invocationRanges"
      host := ← json.getObjValAs? String "host"
      port := ← json.getObjValAs? Nat "port"
      timeoutMs := (← (fields.get? "timeoutMs").mapM (fromJson? (α := Option Nat))).join
      scopeOwners := fields.get? "scopeOwners"
    }

/-- Only a successful lookup on the policy-qualified endpoint enables
registration. Every subsequent call uses the same qualified authority. -/
def RegistryRoute.open (route : RegistryRoute) (sqlite database : System.FilePath)
    (config : Config) (authorities : Array String) (managedExecution := false)
    (jobsets : Array Scope := #[]) :
    IO (Hydra.Controller.JobsetRunRegistry.Grpc.ByteRegistry × Pool) := do
  let timeout := route.timeoutMs.getD 2000
  unless !route.host.trimAscii.isEmpty && 0 < route.port && route.port < UInt16.size && timeout > 0 do
    throw (IO.userError "expected an independent trigger listener host, port and positive deadline")
  let allocation ← IO.ofExcept (Allocation.reserve route.authority route.invocationRanges)
  let owners ← IO.ofExcept <| route.scopeOwners.mapM (ScopeOwners.check route.authority route.invocationRanges)
  let probe ← match owners with
    | none => pure ByteArray.empty
    | some plan => do
      for jobset in jobsets do
        unless plan.allows (toJson jobset).compress.toUTF8 do
          throw (IO.userError "jobset is outside the configured registry scope ownership")
      let some scope := plan.scopes[0]? | throw (IO.userError "missing owned probe scope")
      pure scope
  let (pool, policy) ← openIndependent sqlite database route.invocationRanges config authorities managedExecution owners
  let assigned ← IO.ofExcept (Assignment.qualified allocation policy)
  let client := Hydra.Controller.JobsetRunRegistry.Grpc.client assigned.binding
    (pure ⟨route.host, route.port.toUInt16, timeout⟩)
  discard (client.lookup probe ByteArray.empty)
  return (client, pool)

end Hydra.Web.Jobsets.EvaluationAdmission
