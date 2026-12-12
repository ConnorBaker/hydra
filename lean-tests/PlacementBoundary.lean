import Hydra.Denotation.PlacementAuthority
import Hydra.Protocol.Placement.Exchange

-- The model and session can be checked in isolation from scheduler adapters.
#check_failure Hydra.Scheduler.Placement.plan
#check_failure Hydra.Scheduler.Placement.validate
#check_failure Hydra.Scheduler.Snapshot
#check_failure Hydra.Protocol.Placement.caller

open Hydra.Protocol.Placement.Exchange

private def acceptsLength (request : String) (reply : Nat) : Prop :=
  reply = request.length

example : (caller "abc" acceptsLength).MTr .ready [.request "abc", .response 3] (.accepted 3) :=
  response_trace rfl

example (trace : (caller "abc" acceptsLength).MTr .ready [.request "abd", .response 3] (.accepted 3)) :
    False := by
  have events := (accepted_trace trace).1
  have sameRequest : "abd" = "abc" := Event.request.inj (List.cons.inj events).1
  exact (by decide : "abd" ≠ "abc") sameRequest

example (trace : (caller "abc" acceptsLength).MTr .ready [.request "abc", .response 4] (.accepted 4)) :
    False :=
  (by decide : 4 ≠ "abc".length) (accepted_trace trace).2
