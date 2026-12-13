module

public import Hydra.Protocol.JobsetGateway.Service
public import Mathlib.Data.Set.Basic
import all Init.System.IO
import all Init.System.ST

/-! One decoded service invocation. A transport can lose the result.
The current session sees the answer but not the final IO state. Subsequent
commands may observe effects of error reporting. -/

namespace Hydra.Protocol.JobsetGateway

open Hydra.Jobset (Command Service)

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Select the service action with the complete decoded command. -/
public def invoke (service : Service) : (c : Command) → IO (ServiceReply c)
  | .list => service.list
  | .read p n => service.read p n
  | .trigger p n f k => service.trigger p n f k

/-- Check the service result before delivery. A reporting failure after a
service exception leaves the response unavailable. -/
public def handle (service : Service) (report : IO.Error → IO Unit) (c : Command) :
    IO (Result c) := do
  match ← (invoke service c).toBaseIO with
  | .ok reply => return checkReply c reply
  | .error cause =>
    discard (report cause).toBaseIO
    return .unavailable

/-- The post-state on exception includes the attempt to report it. -/
public theorem handle_outcome (service : Service) (report : IO.Error → IO Unit)
    (c : Command) (s : Token) :
    handle service report c s = match invoke service c s with
      | .ok raw t => .ok (checkReply c raw) t
      | .error cause t => .ok .unavailable ((report cause).toBaseIO t).state := by
  have applyBase {α β} (x : BaseIO α) (f : α → IO β) :
      (x.toIO >>= f) s = f (x s).val (x s).state := rfl
  unfold handle
  erw [applyBase]
  unfold EIO.toBaseIO
  cases invoke service c s <;> rfl

/-- Finite caller traces allowing loss. The response must be justified by
the observation relation. Pending calls and cuts require no response. -/
public def callerTraces (observes : Observes) (c : Command) : Set (List (Event c)) :=
  {events | (∃ last, (caller c).MTr .ready events last) ∧
    ∀ answer, .response answer ∈ events → observes c answer}

/-- A replacement preserves finite caller traces exactly when each answer
it can deliver has a matching synchronous exchange at the original service.
A cut does not certify that the service executed. -/
public theorem callerTraces_subset_iff (replacement original : Observes) (c : Command) (old : Value) :
    callerTraces replacement c ⊆ callerTraces original c ↔
      ∀ answer, replacement c answer → ∃ final,
        (endpointLts original).MTr (initial c old)
          [.com .caller .gateway (.command c), .com .gateway .caller (.result c answer)] final := by
  constructor
  · intro sub answer allowed
    have seen : [.request, .response answer] ∈ callerTraces replacement c := by
      refine ⟨⟨_, response_trace _⟩, ?_⟩
      simpa using allowed
    exact (exchange_trace _ c old answer ((sub seen).2 answer (by simp))).imp (fun _ h => h.1)
  · rintro matchesReplies events ⟨session, replies⟩
    refine ⟨session, fun answer member => ?_⟩
    obtain ⟨_, trace⟩ := matchesReplies answer (replies answer member)
    obtain ⟨_, _, _, _, _, result, eq, observed, _⟩ := exchange_inv trace
    cases eq
    exact observed

/-- The service answers visible for this invocation, hiding its final IO state. -/
public def replies (service : Service) (report : IO.Error → IO Unit) (s : Token) : Observes :=
  fun c answer => ∃ t, handle service report c s = .ok answer t

/-- On a fixed input state, the reporting policy cannot change this
invocation's visible reply. Its IO effects may affect subsequent calls. -/
public theorem replies_eq (service : Service) (first second : IO.Error → IO Unit) (s : Token) :
    replies service first s = replies service second s := by
  funext c answer
  apply propext
  unfold replies
  simp only [handle_outcome]
  cases invoke service c s <;> simp

end Hydra.Protocol.JobsetGateway
