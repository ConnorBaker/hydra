module

public import HydraSessions.AuthorityCall.Projection
public import HydraRegistryLaws.Protocol.JobsetRegistryRead
import all HydraSessions.AuthorityCall
import all HydraRegistryLaws.Protocol.JobsetRegistryRead

/-! Registry observations attribute a result to a query even when the
payload alone does not identify that query. -/

namespace Hydra.Protocol.JobsetRegistryRead

open AuthorityCall

variable {Scope Trigger Request Binding Key : Type} [DecidableEq Trigger]
local notation "Query" => Command Scope Trigger
local notation "Response" => Σ q : Query, Reply Request Binding q

/-- At this snapshot the registry endpoint computes exactly the reply
relation used by the caller. -/
public theorem endpointLts_eq (view : Snapshot Scope Trigger Request Binding) :
    endpointLts (Request := Query) (Reply := Response) = serviceLts ∧
      initial (fun q answer => (perform view q).1 = answer) = initial (Accepts view) := by
  refine ⟨rfl, congrArg initial ?_⟩
  funext query response
  exact propext eq_comm

/-- For this attributed reply type, a check against any query with the same
key suffices exactly when the key identifies the entire query. -/
public theorem query_key_iff (view : Snapshot Scope Trigger Request Binding)
    (key : Query → Key) (old : Value Query Response) :
    (∀ sent events reply, (RequestReply.caller sent (AcceptsBy key (Accepts view))).MTr
      .ready events (.accepted reply) → Projected (Accepts view) sent old events) ↔
      Function.Injective key := by
  rw [acceptsBy_sound_iff]
  constructor
  · intro factors sent other same
    have valid : Accepts view other ⟨other, observe view other⟩ := rfl
    rw [← factors same] at valid
    exact congrArg Sigma.fst valid.symm
  · intro inj a b same
    rw [inj same]

/-- A collision admits the other query's attributed observation locally.
No completed synchronous exchange for the sent query has this trace. -/
public theorem misattributed_reply (view : Snapshot Scope Trigger Request Binding)
    (key : Query → Key) (sent other : Query) (same : key sent = key other) (changed : sent ≠ other)
    (old : Value Query Response) :
    let reply : Response := ⟨other, observe view other⟩
    let events := [RequestReply.Event.request sent, .response reply]
    (RequestReply.caller sent (AcceptsBy key (Accepts view))).MTr .ready events (.accepted reply) ∧
      ¬ Projected (Accepts view) sent old events := by
  intro reply events
  refine ⟨RequestReply.response_trace ⟨other, same, rfl⟩, ?_⟩
  intro projected
  obtain ⟨answer, trace⟩ := projected_iff.mp projected
  obtain ⟨eq, _⟩ := RequestReply.accepted_trace trace
  dsimp only [events] at eq
  cases eq
  exact wrong_query view sent other changed (observe view other) events trace

end Hydra.Protocol.JobsetRegistryRead
