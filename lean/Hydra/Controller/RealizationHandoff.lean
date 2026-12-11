module

public import Hydra.Denotation.RealizationHandoff
public import Hydra.Denotation.RealizationRegistration
public import Init.System.IO

/-! Recover realization registrations from committed accepted reports.
Planning, assignment, and realization can be invoked separately. -/

namespace Hydra.Controller.RealizationHandoff

/-- Find the committed realization citations in a configured scope. The source
supplies the same recoverable observations after losing process-local state or
all wake-ups. It may reconstruct citations from retained accepted reports and
the durable selection policy. A read succeeds with an empty array when that
observation has no applicable citations. -/
public structure Journal (Citation : Type) where
  /-- Return all recoverable citations in the configured finite scope from one
  committed view. -/
  observe : IO (Array Citation)

/-- Record a realization request for later scheduling. The adapter atomically
binds the immutable citation and selected request to a logical generation
that a planner can discover. Concurrent and retried calls for the same request
recover the same key, including after authority has changed or the request has
resolved. The adapter preserves exact identity and reports a conflicting
binding as an error. An I/O failure can leave the call's effect uncertain.
Scheduling checks current demand, eligibility, and authority separately. -/
public structure Registration (Citation : Type) where
  /-- Return the committed generation key. A dispatch still requires the
current assignment learned through the dispatch interface. -/
  ensure : Citation → IO Hydra.Completion.Key

/-- Durable bindings in a configured identity and key allocation scope. The
caller supplies the canonical accepted report and an immutable selection.
The registry retains logical intents independently of current scheduling. -/
public structure Registry (Attempt Name Selection Evidence : Type) where
  /-- Bind a fresh origin or replay its exact recorded binding atomically.
  A different ordinal or evidence conflicts. An I/O error leaves the effect
  uncertain, and exact replay can recover the committed generation. -/
  ensure : Hydra.Realization.Registration.Intent Attempt Name Selection Evidence →
    IO Hydra.Realization.Registration.Result
  /-- Observe the finite scope's committed bindings once each in one committed
  view, including intents that have yet to receive any grant. Current demand
  and assignment authority are checked through separate operations. -/
  observe : IO (Array (Hydra.Realization.Registration.Intent Attempt Name Selection Evidence ×
    Hydra.Completion.Key))

/-- Rebuild registrations by reading the committed scope anew. An observation
failure aborts this sweep before registration. Each attempted citation retains
its result, including an uncertain registration reply, and later citations
are still attempted. Repeating the sweep retries from the durable source. -/
public def recover {Citation : Type}
    (journal : Journal Citation) (registration : Registration Citation) :
    BaseIO (Except IO.Error (Array (Citation × Except IO.Error Hydra.Completion.Key))) := do
  match ← journal.observe.toBaseIO with
  | .error cause => return .error cause
  | .ok citations =>
    return .ok (← citations.mapM fun citation => do
      return (citation, ← (registration.ensure citation).toBaseIO))

end Hydra.Controller.RealizationHandoff
