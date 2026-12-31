module

public import HydraDelivery.NamedDelivery.Issuance
public import HydraWorker.Control

/-! An opt-in read of one scheduled delivery. The caller authenticates
the occurrence and successful dispatch. The provider pins the actual issue
event and the first receiver confirmation. Keep those histories immutable
and authorize the receiving route independently of the stored data. -/

public section

namespace Hydra.Controller.NamedDelivery.Publication

open Lean Store

/-- One selected occurrence and the independently read successful grant.
The registration identity is opaque to the reader. The current SQLite
issuer supports attempt zero only. -/
structure Query where
  /-- Exact registration, occurrence and output. -/
  selection : Issuance.Selection
  /-- Attempt selected by the caller. -/
  attempt : UInt64
  /-- Evaluator citation including the reservation history and launch scope. -/
  citation : Issue.Citation
  /-- Evidence read with the selected citation. -/
  evidence : Json
  /-- Successful generation, assignment and offer, including its descriptor. -/
  winner : Agent.Control.DispatchHandle
  /-- Logical name of the authorized destination. -/
  receiver : String
  /-- Require agreement with the worker path if supplied. -/
  workerPath : Option String := none
  /-- The complete registered launch, including any producer epoch. -/
  registration : Option Json := none

/-- Missing evidence, mismatched attribution, explicit refusal and a lost
observation all leave any existing historical worker result unchanged. -/
inductive Answer where
  /-- The protected association was absent. -/
  | missing
  /-- The stored event did not validate for the requested occurrence. -/
  | conflict
  /-- The receiver explicitly refused the observation. -/
  | refused
  /-- Lookup, validation of a reply or the receiving call failed. -/
  | unavailable
  /-- The pinned observation returned this one root. -/
  | observed (root : PublicationEvidence.Artifact)
  deriving DecidableEq

/-- Supply one observation, independently of storage and transport.
A caller requiring a joint observation cannot combine separate answers. -/
abbrev Reader := Query → BaseIO Answer

/-- One protected association saved by the issuer and sender. Preserve
the actual winner read during issuance, including its worker observation.
The first confirmation pins the canonical receiver reference on replay. -/
structure Entry where
  /-- Protected record of the original selection and order. -/
  issued : Issuance.Record
  /-- Winning dispatch and worker observation read at issuance. -/
  winner : Issue.Winner
  /-- First confirmed report for this receiving history. -/
  first : Json
  /-- The opaque launch read with this occurrence at issuance. -/
  registration? : Option Json := none
  deriving FromJson, ToJson

/-- A first confirmation belongs to the exact exported order. Keep the
parsed claim for the independent call, never the winner's later claim. -/
def pin (a : Issue.Assembled) (saved : Order) (first : Json) : Option (Issue.Assembled × String) := do
  guard (a.order == saved)
  let reference ← (NamedReceipt.Receiver.checkReport a.parsed.claim a.order.directory first).toOption
  return (a, reference)

/-- Reassemble for this query, not just the occurrence loaded from storage. -/
def bindChecked (q : Query) (e : Entry) : Option (Issue.Assembled × String) := do
  let r := e.issued.request
  guard (q.attempt = 0 ∧ q.selection = r.selection ∧ q.receiver = r.receiver ∧
    q.citation.history = r.history ∧ q.citation.scope = r.scope ∧
    q.winner = e.winner.handle ∧ q.workerPath.all (· == e.winner.path) = true)
  guard (e.issued.citation == q.citation && e.issued.evidence == q.evidence &&
    e.registration? == q.registration)
  let a ← (Issue.assembleChecked q.selection.job q.selection.output q.citation e.winner
    ⟨q.receiver, r.directory⟩ r.source e.issued.order.receipt).toOption
  pin a e.issued.order e.first

/-- Historical order and reference, without a live challenge. -/
def bindEntry (q : Query) (e : Entry) : Option (Order × String) :=
  (bindChecked q e).map fun (a, ref) => (a.order, ref)

/-- Challenge only the pinned receiver. The caller binds the call to its
authenticated peer. No publishing or installation route is needed. -/
def observe (order : Order) (reference : String) (call : Call)
    (validation : { r // r = order.check } := ⟨_, rfl⟩) : IO Answer := do
  let session ← IO.ofExcept (prepare order (some reference) validation)
  match ← session.send call .observe with
  | .refused => return .refused
  | .confirmed _ => return .observed session.claim.root

theorem observe_checked (a : Issue.Assembled) (ref : String) (call : Call) :
    observe a.order ref call a.validation = observe a.order ref call := by
  rw [show a.validation = ⟨_, rfl⟩ from Subtype.ext a.validation.property]

private def read (lookup : Query → IO (Option Entry)) (call : Call) (q : Query) : IO Answer := do
  let some entry ← lookup q | return .missing
  let some (a, reference) := bindChecked q entry | return .conflict
  observe a.order reference call a.validation

/-- A failed lookup, invalid reply or receiving error is inconclusive. -/
def reader (lookup : Query → IO (Option Entry)) (call : Call) : Reader := fun q => do
  return (← (read lookup call q).toBaseIO).toOption.getD .unavailable

end Hydra.Controller.NamedDelivery.Publication
