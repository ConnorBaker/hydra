module

public import HydraDelivery.NamedDelivery.Issuance
public import HydraWorker.Control
import HydraDelivery.NamedDelivery.Files

/-! An opt-in read of one scheduled delivery. The caller authenticates
the occurrence and successful dispatch. The provider pins the actual issue
event and the first receiver confirmation. Keep those histories immutable
and authorize the receiving route independently of the stored data. -/

namespace Hydra.Controller.NamedDelivery.Publication

open Lean Store

/-- One selected occurrence and the independently read successful grant.
The registration identity is opaque to the reader. The current SQLite
issuer supports attempt zero only. -/
public structure Query where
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
public inductive Answer where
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
public abbrev Reader := Query → BaseIO Answer

/-- One protected association saved by the issuer and sender. Preserve
the actual winner read during issuance, including its worker observation.
The first confirmation pins the canonical receiver reference on replay. -/
public structure Entry where
  /-- Protected record of the original selection and order. -/
  issued : Issuance.Record
  /-- Winning dispatch and worker observation read at issuance. -/
  winner : Issue.Winner
  /-- First confirmed report for this receiving history. -/
  first : Json
  /-- The opaque launch read with this occurrence at issuance. -/
  registration? : Option Json := none
  deriving FromJson, ToJson

/-- Reconstruct the full winning dispatch, including the outer descriptor. -/
public def handle (w : Issue.Winner) : Agent.Control.DispatchHandle :=
  ⟨⟨w.request, w.generation⟩, w.offer.operation, w.offer.claimant, w.assignment, w.offer.descriptor⟩

/-- Check the original occurrence, citation and dispatch, then reassemble
the order from the protected event. No new worker read is needed. -/
public def bindEntry (q : Query) (e : Entry) : Option (Order × String) := do
  let r := e.issued.request
  guard (q.attempt = 0 ∧ q.selection = r.selection ∧ q.receiver = r.receiver ∧
    q.citation.history = r.history ∧ q.citation.scope = r.scope ∧
    q.winner = handle e.winner ∧ q.workerPath.all (· == e.winner.path) = true)
  guard (e.issued.citation == q.citation && e.issued.evidence == q.evidence &&
    e.registration? == q.registration)
  let order ← (Issue.assemble q.selection.job q.selection.output q.citation e.winner
    ⟨q.receiver, r.directory⟩ r.source e.issued.order.receipt).toOption
  guard (order == e.issued.order)
  let reference ← (order.checkReport e.first).toOption
  return (order, reference)

/-- Challenge only the already pinned receiver. The caller binds the call
to its authenticated peer. No publishing or installation route is needed. -/
public def observe (order : Order) (reference : String) (call : Call) : IO Answer := do
  let session ← IO.ofExcept (prepare order (some reference))
  match ← session.send call .observe with
  | .refused => return .refused
  | .confirmed _ => return .observed session.claim.root

private def read (lookup : Query → IO (Option Entry)) (call : Call) (q : Query) : IO Answer := do
  let some entry ← lookup q | return .missing
  let some (order, reference) := bindEntry q entry | return .conflict
  observe order reference call

/-- A failed lookup, invalid reply or receiving error is inconclusive. -/
public def reader (lookup : Query → IO (Option Entry)) (call : Call) : Reader := fun q => do
  return (← (read lookup call q).toBaseIO).toOption.getD .unavailable

/-- Read the protected first event at an independently provisioned path.
Use one immutable file per occurrence and receiver, with no writable aliases.
Opening a callback and authenticating its peer are deployment operations. -/
public def fromFile (path : System.FilePath) (call : Call) : Reader :=
  reader (fun _ => do
    if ← Command.regular path then return some (← Command.readExact path)
    return none) call

end Hydra.Controller.NamedDelivery.Publication
