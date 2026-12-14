import Batteries.Tactic.OpenPrivate
import Grpc.Client
import HydraCompletionApi.Completion
import HydraQueue.BuildIngress
import HydraQueue.BuildIngress.SQLite
import HydraQueueLaws.BuildIngress.Binding
import HydraQueueLaws.BuildIngress.Grpc
import HydraQueueLaws.BuildIngress.SQLite
import HydraQueueRpc.BuildIngress
import HydraQueueRpc.BuildIngress.Receive

/-! The exact item to confirm after a paired SQLite receipt. Matching the
observed inventory to the serving authority is a deployment premise. -/

namespace Hydra.Controller.BuildIngress.Native

open Hydra.Completion (Key)
open Session
open private decodeRequest submission query from HydraQueueRpc.BuildIngress

local notation "World" => ST.Internal.Void IO.RealWorld
variable {scope : Scope} {service : Service} {config : Lean.Json}
  {a b u v : World} {input : ByteArray} {messages : Array ByteArray}
  {reply : Grpc.CallResult} {key : Key}

/-- A registered Submit receipt is backed by the actual configured operation.
The frozen bytes, including any winning placements, select the inventory check. -/
theorem submit_binding
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (sent : messages[0]? = some input)
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Submit" messages
      reply.message reply.status a b)
    (accepted : acceptReceipt input reply = some (.registered key)) :
    ∃ id build bytes, decodeRequest submission input = .ok (id, build) ∧
      Invoked scope service.submit id build (.registered key) a b ∧
      SubmittedBy config scope service id build key bytes a b ∧ Confirmation id bytes key := by
  obtain ⟨_, id, build, decoded, called⟩ := accepted_result sent ran accepted
  obtain ⟨bytes, positive⟩ := submit_origin configured called
  exact ⟨id, build, bytes, decoded, called, positive, confirmation id bytes key⟩

/-- A successful registered Observe came from the indexed binding for this
query and agrees with any expected key. The inventory check concerns the
registration alone. A later decision or grant may differ. -/
theorem observe_binding {limit : Nat} {build : Build} {decision grant}
    (configured : SQLite.openService config u = .ok (scope, service) v)
    (sent : messages[0]? = some input)
    (ran : Ran scope service "/hydra.adhoc.v1.BuildIngress/Observe" messages
      reply.message reply.status a b)
    (good : reply.status.code = .ok)
    (bounded : reply.message.size ≤ limit) (native : limit < 2^64)
    (accepted : Observe.decodeAnswer limit input reply.message =
      some (.registered key build decision grant)) :
    ∃ id expected bytes mid, decodeRequest query input = .ok (id, expected) ∧
      Invoked scope service.observe id expected (.registered key build decision grant) a mid ∧
      (∀ k, expected = some k → k = key) ∧
      ObservedBy config scope service id build key bytes a ∧ Confirmation id bytes key := by
  obtain ⟨request, id, expected, result, mid, rfl, fits, decoded, called, encoded⟩ :=
    observe_ok ran good
  have same : request = input := Option.some.inj sent
  subst request
  have supported : Observe.Representable result := by
    cases result with
    | absent | keyMismatch => trivial
    | registered =>
      obtain ⟨noneHere, digest, dec, _, enc⟩ := registered_local configured called
      exact ⟨noneHere, digest, dec, enc⟩
  cases (Observe.roundtrip supported fits bounded native encoded).symm.trans accepted
  obtain ⟨agrees, bytes, positive⟩ := observe_origin configured called
  exact ⟨id, expected, bytes, mid, decoded, called, agrees, positive, confirmation id bytes key⟩

end Hydra.Controller.BuildIngress.Native
