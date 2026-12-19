module

public import HydraWorkerRpc.NamedObservation
public import HydraAuthorityLaws.Execution.SuccessfulDispatch
import all HydraWorkerRpc.NamedObservation

namespace Hydra.Agent.NamedObservation

open Hydra.Completion Hydra.Completion.GrantRecovery
open Hydra.Agent.Control
open Hydra.Agent.Grpc.Activities (Rows)

private theorem unpack {q : Grpc.Activities.Query} {rows : Rows} {bytes : ByteArray}
    (packed : pack q rows = some bytes) : Grpc.Activities.decodeReply q bytes = some rows := by
  simp [pack, guard, Bind.bind, pure, Option.bind_eq_some_iff] at packed
  obtain ⟨_, _, exactRows, rfl⟩ := packed
  exact exactRows

/-- After a successful encoding, reading the unchanged bytes checks
both scope and full dispatch. It recovers the exact path evidence and
all recorded rows, including their order and multiplicity. -/
public theorem replay {original requested : String} {issued asked : DispatchHandle}
    {ev : Evidence} {rows : Option Rows} {request : ByteArray} {reply : Option ByteArray}
    (written : encode original issued ev rows = some (request, reply)) :
    decode requested asked request reply =
      if original = requested ∧ issued = asked then
        some (ev, if reply.isSome then rows else none)
      else none := by
  simp [encode, guard, Bind.bind, pure, Option.bind_eq_some_iff] at written
  obtain ⟨q, rfl, rfl⟩ := written
  by_cases same : original = requested ∧ issued = asked
  · obtain ⟨rfl, rfl⟩ := same
    cases rows with
    | none => simp [decode, q, guard, Option.mapM, Bind.bind]
    | some rs =>
      cases stored : pack ⟨original, issued, ev⟩ rs with
      | none => simp [decode, q, guard, stored, Option.mapM, Bind.bind]
      | some bytes => simp [decode, q, guard, stored, Option.mapM, Bind.bind, unpack stored]
  · simp [decode, q, guard, same, Bind.bind]

/-- An optional historical read after arbitrary further authority steps.
Even if the provider returns an older operation's bytes under the winner's
index, the decoded observation is absent. The caller still has to preserve
the origin of the bytes and protect the history from replacement. -/
public theorem read_after {s t : State UInt64 UInt64 String} {winner : DispatchHandle}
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
