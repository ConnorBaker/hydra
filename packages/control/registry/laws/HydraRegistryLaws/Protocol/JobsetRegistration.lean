module

public import HydraRegistryApi.JobsetRunRegistry
public import HydraSessions.AuthorityCall
public import HydraEvaluationLaws.Protocol.EvaluationPrelaunch
import Mathlib.Logic.Function.Basic

/-! Registration observes a logical request and its original allocated run.
The serving authority can move or resolve different launch inputs on retry.
The protected history determines which binding a replay observes. -/

namespace Hydra.Protocol.JobsetRegistration

open Cslib
open Hydra.Controller.JobsetRunRegistry (Registration Run)

/-- A trigger occurrence in the caller's logical registration scope. -/
public structure Call (Address Request : Type) where
  /-- The address includes the scope and caller's occurrence identity. -/
  address : Address
  /-- The exact submission for that occurrence. -/
  submission : Request

/-- The durable occurrences and the allocation policy serving them. -/
public structure Authority (Address Request Binding Attempt : Type) where
  /-- The retained binding for every accepted occurrence. -/
  history : Address → Option (Run Request Binding Attempt)
  /-- Resolve a new binding and fresh attempt against the retained history.
  The allocator's freshness and ordering constraints belong to its registry. -/
  allocate : (Address → Option (Run Request Binding Attempt)) → Call Address Request → Option (Binding × Attempt)

variable {Address Request Binding Attempt : Type} [DecidableEq Address] [DecidableEq Request]

/-- Interpret one registration effect at the logical authority. The retained
submission is compared before consulting the allocator. -/
public def Authority.perform (authority : Authority Address Request Binding Attempt) (call : Call Address Request) :
    Registration Request Binding Attempt × Authority Address Request Binding Attempt :=
  match authority.history call.address with
  | some run =>
    if run.request = call.submission then (.replayed run, authority) else (.conflict, authority)
  | none =>
    match authority.allocate authority.history call with
    | some (binding, attempt) =>
      let run : Run Request Binding Attempt := ⟨call.submission, binding, attempt⟩
      (.accepted run, { authority with history := Function.update authority.history call.address (some run) })
    | none => (.exhausted, authority)

/-- A replacement continues serving the exact protected registration history.
It can already know additional registrations and use a different allocator. -/
public def Preserves (before after : Authority Address Request Binding Attempt) : Prop :=
  ∀ address run, before.history address = some run → after.history address = some run

/-- An exact retry recovers the original run before considering new inputs. -/
public theorem Authority.replays {authority : Authority Address Request Binding Attempt} {call : Call Address Request}
    {run : Run Request Binding Attempt} (recorded : authority.history call.address = some run)
    (exactSubmission : run.request = call.submission) : authority.perform call = (.replayed run, authority) := by
  simp [Authority.perform, recorded, exactSubmission]

/-- After first registration, a cut and replacement can recover exactly the
same run, even if the new resolver would propose a different binding. The
successful retry changes neither the run nor the replacement's history. -/
public theorem lost_reply_replayed (before after : Authority Address Request Binding Attempt) (call : Call Address Request)
    (binding : Binding) (attempt : Attempt)
    (unrecorded : before.history call.address = none)
    (allocated : before.allocate before.history call = some (binding, attempt))
    (covered : Preserves (before.perform call).2 after) :
    let run : Run Request Binding Attempt := ⟨call.submission, binding, attempt⟩
    after.perform call = (.replayed run, after) ∧
      ∃ events : List (Option (AuthorityCall.Event (Call Address Request) (Registration Request Binding Attempt))),
        events.filterMap id = [.call call, .cut call, .call call, .response call (.replayed run)] ∧
        (AuthorityCall.network Authority.perform call Preserves).MTr
          (before, .ready) events (after, .answered (.replayed run)) := by
  let run : Run Request Binding Attempt := ⟨call.submission, binding, attempt⟩
  let recorded := { before with history := Function.update before.history call.address (some run) }
  have first : before.perform call = (.accepted run, recorded) := by
    simp [Authority.perform, unrecorded, allocated, run, recorded]
  have retained : after.history call.address = some run := by
    apply covered
    simp [first, recorded]
  have replayed : after.perform call = (.replayed run, after) := Authority.replays retained rfl
  exact ⟨replayed, AuthorityCall.recovered_reply_trace (request := call) before recorded after
    (Registration.accepted run) (Registration.replayed run) first (by simpa [first] using covered) replayed⟩

end Hydra.Protocol.JobsetRegistration
