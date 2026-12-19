module

public import HydraDelivery.NamedDelivery
public import HydraWorker.LaunchDescriptor.NamedCapacity

public section

namespace Hydra.Controller.NamedDelivery.Issue

open Lean Store Agent.LaunchDescriptor

/-- One registered alternative, including the entire outer launch descriptor. -/
structure Offer where
  /-- Registered operation. -/
  operation : UInt64
  /-- Eligible claimant. -/
  claimant : UInt64
  /-- Complete outer reservation and launch descriptor. -/
  descriptor : String
  deriving FromJson, ToJson, DecidableEq

/-- Evidence supplied by the registration and positive report reader. -/
structure Citation where
  /-- Protected ledger history. -/
  history : String
  /-- Launch scope. -/
  scope : String
  /-- Realization request. -/
  request : UInt64
  /-- Generation of the registration. -/
  generation : UInt64
  /-- Exact path segments in the positive report. -/
  job : List String
  /-- Selected output name. -/
  output : String
  /-- Cited derivation path. -/
  derivation : String
  /-- Cited path, absent for a floating selection. -/
  path : Option String
  /-- Alternatives eligible under the registration. -/
  offers : Array Offer
  deriving FromJson, ToJson, BEq, ReflBEq, LawfulBEq, DecidableEq

/-- Successful dispatch, joined result and worker retention observation. -/
structure Winner where
  /-- Winning ledger history. -/
  history : String
  /-- Winning launch scope. -/
  scope : String
  /-- Successful request. -/
  request : UInt64
  /-- Generation of the grant. -/
  generation : UInt64
  /-- Recorded assignment number. -/
  assignment : Nat
  /-- Complete winning alternative. -/
  offer : Offer
  /-- Joined derivation path. -/
  derivation : String
  /-- Joined output name. -/
  output : String
  /-- Resolved store path. -/
  path : String
  /-- Worker retention observation at issue time. -/
  retained : Lean.Json
  deriving FromJson, ToJson, BEq

/-- Independently provisioned receiving endpoint. -/
structure Target where
  /-- Logical receiving authority. -/
  receiver : String
  /-- Expected receiving registry directory. -/
  directory : String
  deriving FromJson, ToJson, BEq, ReflBEq, LawfulBEq, DecidableEq

/-- Preserve the original report. A fresh observation can carry a different
tag, but must agree on the source, root and full table. -/
def assemble (job : List String) (output : String) (citation : Citation)
    (winner : Winner) (target : Target) (source : String) (receipt : Json) : Except String Order :=
  let order : Order := ⟨target.receiver, target.directory, winner.history, winner.scope,
    toString winner.request, toString winner.generation, toString winner.offer.operation,
    toString winner.assignment, toString winner.offer.claimant, winner.offer.descriptor,
    source, receipt⟩
  if citation.job = job ∧ citation.output = output ∧
      winner.history = citation.history ∧ winner.scope = citation.scope ∧
      winner.request = citation.request ∧ winner.generation = citation.generation ∧
      winner.offer ∈ citation.offers then
    match NamedCapacity.interpret winner.offer.descriptor, order.check, NamedReceipt.decode winner.retained source with
    | .ok (_, work), .ok original, .ok live =>
      if work.derivationPath = citation.derivation ∧ work.outputName = output ∧
          work.outputPath = citation.path ∧ winner.derivation = citation.derivation ∧
          winner.output = output ∧ (citation.path = none ∨ citation.path = some winner.path) then
        if original.reference = source ∧ live.reference = source ∧
            original.root.path = winner.path ∧ live.root = original.root ∧
            PublicationEvidence.sameMetadata original.table live.table = true then
          .ok order
        else .error "delivery retention differs from original selection"
      else .error "delivery selection differs from launch or joined result"
    | _, _, _ => .error "invalid delivery launch or retention report"
  else .error "delivery selection and winning grant disagree"

/-- A successful join preserves the exact registered offer and key,
agrees with the parsed launch and joined result, and retains the original
report with the same complete table as the worker observation. The readers
supply the selected citation and successful dispatch, including assignment. -/
theorem attributed {job : List String} {output source : String} {c : Citation}
    {w : Winner} {target : Target} {receipt : Json} {o : Order}
    (issued : assemble job output c w target source receipt = .ok o) :
    c.job = job ∧ c.output = output ∧ w.history = c.history ∧ w.scope = c.scope ∧
    w.request = c.request ∧ w.generation = c.generation ∧ w.offer ∈ c.offers ∧
    o = ⟨target.receiver, target.directory, w.history, w.scope, toString w.request,
      toString w.generation, toString w.offer.operation, toString w.assignment,
      toString w.offer.claimant, w.offer.descriptor, source, receipt⟩ ∧
    ∃ inner work original live, NamedCapacity.interpret o.descriptor = .ok (inner, work) ∧
      work.derivationPath = c.derivation ∧ work.outputName = output ∧ work.outputPath = c.path ∧
      w.derivation = c.derivation ∧ w.output = output ∧ (c.path = none ∨ c.path = some w.path) ∧
      o.check = .ok original ∧ NamedReceipt.decode w.retained source = .ok live ∧
      original.reference = source ∧ live.reference = source ∧
      original.root.path = w.path ∧ live.root = original.root ∧
      ∀ p : String, original.table[p]? = live.table[p]? := by
  unfold assemble at issued
  dsimp only at issued
  split at issued <;> try contradiction
  split at issued <;> try contradiction
  split at issued <;> try contradiction
  split at issued <;> try contradiction
  cases issued
  rename_i registration _ _ _ inner work original live launch checked decoded selection evidence
  obtain ⟨name, out, history, scope, key, generation, member⟩ := registration
  obtain ⟨drv, label, path, built, selected, known⟩ := selection
  obtain ⟨prior, current, resolved, root, rows⟩ := evidence
  exact ⟨name, out, history, scope, key, generation, member, rfl, inner, work, original, live,
    launch, drv, label, path, built, selected, known, checked, decoded, prior, current, resolved,
    root, fun _ => PublicationEvidence.sameMetadata_lookup rows⟩

end Hydra.Controller.NamedDelivery.Issue
