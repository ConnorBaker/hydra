import HydraWorkerRpc.NamedObservation
import HydraExecutionLaws.SuccessfulDispatch

namespace Hydra.Agent.NamedObservation

open Hydra.Completion Hydra.Completion.GrantRecovery
open Hydra.Agent.Control
open Hydra.Agent.Grpc.Activities (Rows)

/-- An optional historical read after arbitrary further authority steps.
Even if the provider returns an older operation's bytes under the winner's
index, the decoded observation is absent. The caller still has to preserve
the origin of the bytes and protect the history from replacement. -/
theorem read_after {s t : State UInt64 UInt64 String} {winner : DispatchHandle}
    (reachable : Relation.ReflTransGen State.Step State.empty s)
    (steps : Relation.ReflTransGen State.Step s t)
    (won : s.successfulDispatch winner.key = some winner.dispatch)
    (records : DispatchHandle → Option (ByteArray × Option ByteArray))
    (scope : String) {original : String} {issued : DispatchHandle}
    {ev : Evidence} {rows : Option Rows} {request : ByteArray} {reply : Option ByteArray}
    (written : encode original issued ev rows = some (request, reply))
    (read : records winner = some (request, reply)) :
    t.observation winner.key (fun key d =>
      (records ⟨key, d⟩).bind fun pair => decode scope ⟨key, d⟩ pair.1 pair.2) =
      if original = scope ∧ issued = winner then
        some (ev, if reply.isSome then rows else none)
      else none := by
  rw [State.observation_after reachable steps won]
  cases winner
  rw [read]
  exact replay written

end Hydra.Agent.NamedObservation
