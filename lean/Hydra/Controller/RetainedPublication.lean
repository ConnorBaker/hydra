module

public import Hydra.Controller.Recoverable
public import Hydra.Store.Retention

/-!
Publish a retained observation before committing a successful outcome. The
terminal history records the exact accepted reference. A fresh retention
observation answers whether that reference currently names retained evidence.
-/

namespace Hydra.Controller.RetainedPublication

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)

/-- Durable preparations for one completion authority and retention policy.
The retention store preserves preparations across replacement and keeps the
referenced observations retained through uncertain or rejected resolution.
Reclamation requires a separate protocol. -/
public structure Retention (Work Publication Reference Current : Type) where
  /-- Recover the immutable preparation bound to this exact generation and
  dispatch. A missing preparation permits work to be attempted. -/
  prepared : Key → Work → IO (Option Reference)
  /-- Durably retain the accepted publication and bind its reference to the
  exact dispatch before returning it. Exact retries return the same reference.
  Incompatible preparations conflict. An I/O error can hide a preparation. -/
  prepare : Key → Work → Publication → IO Reference
  /-- Check the current retention of this exact reference. The observation
  must concern the accepted publication identified by the reference. -/
  observe : Reference → IO (Option Current)

/-- The historical completion, with a separate current retention check for
historical success. A failed check still leaves the history observable. -/
public structure Observation (Reference Current : Type) where
  /-- The decision read from the configured completion authority. -/
  history : Evidenced.Observation Reference
  /-- The retention reply for the reference named by a successful decision. -/
  retention : match history with
    | .terminal (.succeeded _) => Except IO.Error (Option Current)
    | _ => Unit

/-- Read the completion history and, for success, check the same reference
at the retention store. These reads are distinct observations. -/
public def readWith (history : Key → IO (Evidenced.Observation Reference))
    (observe : Reference → IO (Option Current))
    (key : Key) : IO (Observation Reference Current) := do
  match ← history key with
  | .terminal (.succeeded reference) =>
    return ⟨.terminal (.succeeded reference), ← (observe reference).toBaseIO⟩
  | .terminal .failed => return ⟨.terminal .failed, ()⟩
  | .terminal .cancelled => return ⟨.terminal .cancelled, ()⟩
  | .pending => return ⟨.pending, ()⟩
  | .unknown => return ⟨.unknown, ()⟩

/-- Observe evidence-bearing completion through its history operations. -/
public def read (completion : EvidenceStore OperationId Claimant Descriptor Reference)
    (retention : Retention (Dispatch OperationId Claimant Descriptor) Publication Reference Current)
    (key : Key) : IO (Observation Reference Current) :=
  readWith completion.read retention.observe key

private def prepare (retention : Retention Work Publication Reference Current)
    (key : Key) (dispatch : Work) (work : IO (Option Publication)) : IO (Option Reference) := do
  if let some reference ← retention.prepared key dispatch then return some reference
  let some publication ← work | return none
  return some (← retention.prepare key dispatch publication)

private def accept (retention : Retention Work Publication Reference Current)
    (reference : Reference) : IO (Option (Evidenced.Decision Reference)) := do
  let retained ← retention.observe reference
  return if retained.isSome then some (.succeeded reference) else none

/-- Prepare and check a publication for a caller that already holds an exact
dispatch. This produces a proposal for the issuing completion authority.
The caller has accepted the supplied work against the dispatch and can
instead pass `pure none` to permit replay only. -/
public def propose (retention : Retention Work Publication Reference Current)
    (key : Key) (dispatch : Work) (work : IO (Option Publication)) :
    IO (Option (Evidenced.Decision Reference)) := do
  let some reference ← prepare retention key dispatch work | return none
  accept retention reference

/-- Prepare an accepted publication durably before trying the existing
guarded completion. A replay of a pending dispatch can use the original
preparation without running the publication again. If the preparation's
retention cannot be confirmed, resolution is withheld. Every attempted
resolution leaves the preparation retained, including after a lost reply.
The caller accepts the publication against the dispatched work before
returning it. This operation proposes successful decisions.
The work callback can still be attempted concurrently before either caller
prepares a reference. The retention store arbitrates those preparations. -/
public def run (completion : EvidenceStore OperationId Claimant Descriptor Reference)
    (retention : Retention (Dispatch OperationId Claimant Descriptor) Publication Reference Current)
    (key : Key)
    (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Publication)) :
    BaseIO (Recoverable.ClassifiedResult (Dispatch OperationId Claimant Descriptor) Reference
      (Evidenced.Decision Reference)) :=
  Recoverable.runEvidenced completion key
    (fun key dispatch => prepare retention key dispatch (work key dispatch))
    (fun _ _ => accept retention)

/-- Exact Nix binding name for a dispatch in a configured authority namespace. -/
public def nixKey (authority : UInt64) (key : Key) (operation : UInt64) : String :=
  s!"publication-{authority}-{key.request}-{key.generation}-{operation}"

/-- Retain the verified receiving closure in a colocated Nix registry. A
verified transfer supplies its destination receipt here. The completion
store must bind each operation identifier to one immutable dispatch for the
generation. Deployments allocate a distinct, persistent authority namespace
for each such store sharing the registry and keep it stable during recovery.
The observation action supplies an identifier for each live verification.
The registry's release authority must be withheld while this completion can
resolve or promises retention. -/
public def nixRetention (registry : Store.Retention.Registry) (authority : UInt64)
    (observation : IO String) :
    Retention (Dispatch UInt64 Claimant Descriptor) Store.PublicationEvidence.Receipt
      ByteArray Store.Retention.Retained where
  prepared key dispatch := do
    let some reference ← registry.lookupReference (nixKey authority key dispatch.operation)
      | return none
    let _ ← registry.resumeReference reference (← observation)
    return some reference
  prepare key dispatch publication := do
    let retained ← registry.ensure (nixKey authority key dispatch.operation) publication
    return retained.handle.reference
  observe reference := do
    match ← registry.observeReference reference (← observation) with
    | .retained receipt => return some receipt
    | .missing | .pending | .released => return none

end Hydra.Controller.RetainedPublication
