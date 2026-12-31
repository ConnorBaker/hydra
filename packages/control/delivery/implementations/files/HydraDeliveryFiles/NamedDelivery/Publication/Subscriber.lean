module

public import HydraAdmission.SharedSubscribers
public import HydraDeliveryFiles.NamedDelivery.Acknowledgement

/-! Pay one subscriber occurrence from an independently authorized named
publication. The deployment protects the issuance and first confirmation
together, authenticates the receiving peer and provisions the mapping from
the subscriber scope to the named successful result. The two reservation
histories need not use the same request identifiers. -/

namespace Hydra.Controller.NamedDelivery.Publication.Subscriber

open Hydra.Completion Hydra.Store

/-- Retain this association across retries, separately from the public ACK.
The query cites the registration, evidence, successful grant and worker path.
The receiving registry and expected exact artifact are fixed independently. -/
public structure Target where
  scope : SharedSubscribers.Scope
  key : Key
  occurrence : String
  query : Query
  source : String
  directory : String
  reference : String
  root : PublicationEvidence.Artifact

/-- Match the full protected issuance before asking the receiver anything. -/
public def Target.bind (target : Target) (event : Entry) : Option Issue.Assembled := do
  let (a, reference) ← bindChecked target.query event
  let order := a.order
  guard (target.query.registration.isSome ∧ target.query.workerPath = some target.root.path ∧
    order.source = target.source ∧ order.directory = target.directory ∧ reference = target.reference)
  return a

/-- Historical evidence for one occurrence. The verified root refers to
the receiving capture. A later use needs a fresh observation. -/
public structure Receipt where
  private mk ::
  scope : SharedSubscribers.Scope
  key : Key
  occurrence : String
  event : Entry
  root : PublicationEvidence.Artifact

/-- Even after a successful push, only a positive pinned observation can
supply evidence. Refusal and an unavailable reply leave payment outstanding. -/
public def capture (target : Target) (event : Entry) (call : Call) : IO (Option Receipt) := do
  let some a := target.bind event | return none
  let .observed root ← observe a.order target.reference call a.validation | return none
  unless root = target.root do return none
  return some ⟨target.scope, target.key, target.occurrence, event, root⟩

/-- Recover through the protected pair. A missing first confirmation cannot
be replaced by evidence that some bytes reached the receiving store. -/
public def recover (target : Target) (path : System.FilePath) (call : Call) : IO (Option Receipt) := do
  let some event ← loadAck path | return none
  capture target event call

/-- Install this verifier in the subscriber authority. Its policy resolves
the retained association independently and authenticates the delivery agent. -/
public def delivered (resolve : SharedSubscribers.Scope → Key → String → Option Target)
    (agent : String) (scope : SharedSubscribers.Scope) (principal : String)
    (key : Key) (occurrence : String) (receipt : Receipt) : Bool :=
  match resolve scope key occurrence with
  | none => false
  | some target =>
    decide (agent = principal ∧ receipt.scope = scope ∧ receipt.key = key ∧
      receipt.occurrence = occurrence ∧ target.scope = scope ∧ target.key = key ∧
      target.occurrence = occurrence ∧ receipt.root = target.root) &&
    (target.bind receipt.event).isSome

end Hydra.Controller.NamedDelivery.Publication.Subscriber
