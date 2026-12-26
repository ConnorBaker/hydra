module

public import HydraAdmission.Recoverable
public import HydraDelivery.ManagedPublication

/-!
Publish a retained observation before committing a successful outcome. The
terminal history records the exact accepted reference. A fresh retention
observation answers whether that reference currently names retained evidence.
-/

public section

namespace Hydra.Controller.RetainedPublication

open Hydra.Completion
open Hydra.Completion.GrantRecovery (Dispatch)

/-- Durable preparations for one completion authority and retention policy.
The retention store preserves preparations across replacement and keeps the
referenced observations retained through uncertain or rejected resolution.
Reclamation requires a separate protocol. -/
structure Retention (Work Publication Reference Current : Type) where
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
structure Observation (Reference Current : Type) where
  /-- The decision read from the configured completion authority. -/
  history : Evidenced.Observation Reference
  /-- The retention reply for the reference named by a successful decision. -/
  retention : match history with
    | .terminal (.succeeded _) => Except IO.Error (Option Current)
    | _ => Unit

/-- Read the completion history and, for success, check the same reference
at the retention store. These reads are distinct observations. -/
def readWith (history : Key → IO (Evidenced.Observation Reference))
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
def read (completion : EvidenceStore OperationId Claimant Descriptor Reference)
    (retention : Retention (Dispatch OperationId Claimant Descriptor) Publication Reference Current)
    (key : Key) : IO (Observation Reference Current) :=
  readWith completion.read retention.observe key

private def prepareM (retention : Retention Work Publication Reference Current)
    (key : Key) (dispatch : Work) (work : IO (Option Publication)) : OptionT IO Reference :=
  OptionT.mk (retention.prepared key dispatch) <|> do
    let publication ← OptionT.mk work
    retention.prepare key dispatch publication

private def prepare (retention : Retention Work Publication Reference Current)
    (key : Key) (dispatch : Work) (work : IO (Option Publication)) : IO (Option Reference) :=
  (prepareM retention key dispatch work).run

private def accept (retention : Retention Work Publication Reference Current)
    (reference : Reference) : IO (Option (Evidenced.Decision Reference)) := do
  let retained ← retention.observe reference
  return if retained.isSome then some (.succeeded reference) else none

/-- Prepare and check a publication for a caller that already holds an exact
dispatch. This produces a proposal for the issuing completion authority.
The caller has accepted the supplied work against the dispatch and can
instead pass `pure none` to permit replay only. -/
def propose (retention : Retention Work Publication Reference Current)
    (key : Key) (dispatch : Work) (work : IO (Option Publication)) :
    IO (Option (Evidenced.Decision Reference)) := do
  let some reference ← prepare retention key dispatch work | return none
  accept retention reference

/-- View a `Retention` store as a `ManagedPublication.Preparation` with no
separate staging step (`retain` is trivially satisfied). -/
def Retention.toPreparation
    (retention : Retention Work Publication Reference Current) :
    ManagedPublication.Preparation Work Publication Reference Current where
  lookup := retention.prepared
  reserve := retention.prepare
  retain := fun _ _ _ => pure true
  observe := fun _ _ => retention.observe

/-- Prepare an accepted publication durably before trying the existing
guarded completion. A replay of a pending dispatch can use the original
preparation without running the publication again. If the preparation's
retention cannot be confirmed, resolution is withheld. Every attempted
resolution leaves the preparation retained, including after a lost reply.
The caller accepts the publication against the dispatched work before
returning it. This operation proposes successful decisions.
The work callback can still be attempted concurrently before either caller
prepares a reference. The retention store arbitrates those preparations. -/
def run (completion : EvidenceStore OperationId Claimant Descriptor Reference)
    (retention : Retention (Dispatch OperationId Claimant Descriptor) Publication Reference Current)
    (key : Key)
    (work : Key → Dispatch OperationId Claimant Descriptor → IO (Option Publication)) :
    BaseIO (Recoverable.ClassifiedResult (Dispatch OperationId Claimant Descriptor) Reference
      (Evidenced.Decision Reference)) :=
  ManagedPublication.run (ManagedPublication.unmanagedAuthority completion)
    retention.toPreparation
    key work

end Hydra.Controller.RetainedPublication
