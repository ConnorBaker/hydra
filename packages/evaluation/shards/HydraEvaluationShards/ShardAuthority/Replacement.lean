module

public import HydraEvaluation.ShardAuthority.Replacement
public import HydraEvaluationShards.ShardAuthority.IetsRun

/-! Compile a fixed Iets partition's initial claims and replacements to the
same durable authority commands. Each chunk and assignment epoch has a
distinct journal attempt in the parent's invocation namespace. The caller
establishes the worker's eligibility and execution capacity. A replacement
claim changes publication authority. Quiescence remains a worker observation. -/

namespace Hydra.Controller.ShardAuthority.Replacement

open Hydra.Evaluator.ShardPlanner (Geometry)

/-- A worker may offer a profile and journal authority. The controller derives
the attempt number from the immutable partition and comparison epoch. -/
public structure Offer where
  /-- The namespace serving the newly assigned journal. -/
  authority : String
  /-- The store containing this producer's derivation reports. -/
  originStore : String
  /-- The exact configured evaluation profile to start. -/
  profile : String

private def numbered (geometry : Geometry) (chunkFor : SQLite.Obligation → Option (Fin geometry.count))
    (obligation : SQLite.Obligation) : Option (Fin geometry.count) := do
  let number ← obligation.id.toNat?
  if bound : number < geometry.count then
    let chunk : Fin geometry.count := ⟨number, bound⟩
    if obligation.id == toString number && chunkFor obligation == some chunk then some chunk else none
  else none

/-- Submit an initial claim or replace an assigned producer at one numbered
scope in the retained fixed partition. All cooperating writers allocate
their attempts through this numbering. Each journal authority the deployment
can assign must reserve the invocation for this parent. Exact retries use
the original operation and comparison epoch. They can recover the recorded
assignment after later replacements. A fresh write under a superseded epoch
is refused by the SQLite comparison. -/
public def claim (service : IetsRun.Service StartFailure) (operation scopeId : String)
    (expectedEpoch : Nat) (offer : Offer) : IO SQLite.Result := do
  let config := service.config
  let some scopes := config.initialScopes
    | throw (IO.userError "numbered Iets claims require a retained fixed partition")
  unless scopes.all (fun scope => (numbered config.geometry config.chunkFor scope).isSome) do
    throw (IO.userError "fixed partition scope IDs must be their canonical chunk numbers")
  let some scope := scopes.find? (·.id == scopeId) | throw (IO.userError "unknown fixed partition scope")
  let some chunk := numbered config.geometry config.chunkFor scope | throw (IO.userError "invalid fixed partition scope")
  let some producer := attempt config.parentAttempt chunk expectedEpoch
    | throw (IO.userError "numbered Iets attempt space is exhausted")
  service.claim operation scopeId expectedEpoch ⟨offer.authority, producer, offer.originStore, offer.profile⟩

end Hydra.Controller.ShardAuthority.Replacement
