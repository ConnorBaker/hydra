module

public import HydraCompletionApi.Completion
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
