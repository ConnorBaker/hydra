module

public import HydraDelivery.NamedDelivery.Publication
public import HydraQueue.BuildIngress

/-! A direct submission has a scoped token in place of a scheduled report.
The issuer authenticates the protected registration and its frozen offers,
the winning worker read and the original source receipt. A public order
alone cannot recover the token or the approved build. -/

namespace Hydra.Controller.NamedDelivery.Direct

open BuildIngress

/-- Preserve this event before exporting the order. The target and source
reference come from operator policy, independently of the worker receipt. -/
public structure Selection where
  /-- The authority, history, scope and token of the approved registration. -/
  identity : Identity
  /-- The request and generation recorded by the authority. -/
  key : Completion.Key
  /-- The exact approved derivation, output and store expectations. -/
  build : Build
  /-- The frozen set of eligible offers from the registration. -/
  offers : Array Issue.Offer
  /-- The winning assignment and its original offer. -/
  winner : Issue.Winner
  /-- The independently configured receiver and retention registry directory. -/
  target : Issue.Target
  /-- The operator-selected reference to the retained source. -/
  source : String
  /-- The original worker receipt for the joined output. -/
  receipt : Lean.Json

/-- Only the charge can change between successful reads of this assignment.
The path is still an expectation until the worker and receiver checks. -/
public abbrev Matches (q : CheckedExpectation) (target : Issue.Target) (s : Selection) : Prop :=
  q.identity = s.identity ∧ q.key = s.key ∧ q.build = s.build ∧
  q.build.destination = none ∧ q.build.expectedPath = some q.expectedPath ∧
  q.grant.operation = s.winner.offer.operation ∧ q.grant.assignment = s.winner.assignment ∧
  target.receiver = s.target.receiver ∧ target.directory = s.target.directory

/-- Use the direct registration name as the selection in the shared offer,
joined output and closure checks. Never derive eligible offers from the winner. -/
public def issue (q : CheckedExpectation) (target : Issue.Target) (s : Selection) :
    Except String Order :=
  let id := s.identity
  let job := ["hydra.adhoc.v1", id.authority, id.history, id.scope, id.token]
  let citation : Issue.Citation := ⟨id.history, id.scope, s.key.request, s.key.generation,
    job, s.build.outputName, s.build.derivationPath, s.build.expectedPath, s.offers⟩
  if Matches q target s then
    match Agent.LaunchDescriptor.NamedCapacity.interpret s.winner.offer.descriptor with
    | .ok (_, work) =>
      if work.storeDir = some s.build.storeDir then
        Issue.assemble job s.build.outputName citation s.winner target s.source s.receipt
      else .error "direct delivery store directory changed"
    | .error e => .error e
  else .error "direct delivery differs from the saved submission, grant or destination"

/-- A direct order is bound to the original scoped submission and the
independently selected receiving route, even for identical output paths. -/
public theorem issue_matches {q : CheckedExpectation} {target : Issue.Target}
    {s : Selection} {order : Order} (issued : issue q target s = .ok order) :
    Matches q target s := by
  unfold issue at issued
  dsimp only at issued
  split at issued
  · assumption
  · contradiction

/-- The protected first confirmation belongs to the exact exported order. -/
public structure Entry where
  /-- The protected event from which the order was issued. -/
  selection : Selection
  /-- The exact order originally exported to the recipient. -/
  order : Order
  /-- The first retained receiver confirmation for this order. -/
  first : Lean.Json

/-- Revalidate the original event before any receiving call. A lost reply,
invalid proof or unavailable receiver conveys no evidence of absence. -/
public def observe (q : CheckedExpectation) (target : Issue.Target) (entry : Entry)
    (call : Call) : BaseIO Publication.Answer := do
  let .ok order := issue q target entry.selection | return .conflict
  unless order == entry.order do return .conflict
  let .ok reference := order.checkReport entry.first | return .conflict
  return (← (Publication.observe order reference call).toBaseIO).toOption.getD .unavailable

end Hydra.Controller.NamedDelivery.Direct
