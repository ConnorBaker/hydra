module

public import HydraDelivery.NamedDelivery
public import HydraWorker.LaunchDescriptor.NamedCapacity
import all HydraDelivery.NamedDelivery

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

/-- The protected issuance JSON nests the selected offer. Only its projection
is used as an attempt identity. -/
def Winner.handle (w : Winner) : Agent.Control.DispatchHandle :=
  ⟨⟨w.request, w.generation⟩, w.offer.operation, w.offer.claimant, w.assignment, w.offer.descriptor⟩

/-- Independently provisioned receiving endpoint. -/
structure Target where
  /-- Logical receiving authority. -/
  receiver : String
  /-- Expected receiving registry directory. -/
  directory : String
  deriving FromJson, ToJson, BEq, ReflBEq, LawfulBEq, DecidableEq

/-- Project to the delivery wire's decimal identifiers, keeping its original
order (assignment before claimant) and the full outer descriptor. -/
@[expose] def Winner.order (w : Winner) (target : Target) (source : String) (receipt : Json) : Order :=
  let h := w.handle
  ⟨target.receiver, target.directory, w.history, w.scope, toString h.request, toString h.generation,
    toString h.operation, toString h.assignment, toString h.claimant, h.descriptor, source, receipt⟩

/-- Keep the actual validation of the exported order, not merely fields
which could be copied from another launch or worker receipt. -/
structure Assembled where
  order : Order
  parsed : CheckedOrder order
  valid : order.validate = .ok parsed

theorem Assembled.checked (a : Assembled) : a.order.check = .ok a.parsed.claim := by
  rw [Order.check, a.valid]; rfl

/-- Reuse the source evidence, never the outcome of a receiver challenge. -/
def Assembled.validation (a : Assembled) : { r // r = a.order.check } :=
  ⟨.ok a.parsed.claim, a.checked.symm⟩

theorem Assembled.checkReport (a : Assembled) (first : Json) :
    NamedReceipt.Receiver.checkReport a.parsed.claim a.order.directory first = a.order.checkReport first := by
  rw [Order.checkReport, a.checked]; rfl

/-- Preserve the original report. A fresh observation can carry a different
tag, but must agree on the source, root and full table. -/
def assembleChecked (job : List String) (output : String) (citation : Citation)
    (winner : Winner) (target : Target) (source : String) (receipt : Json) :
    Except String Assembled :=
  let order := winner.order target source receipt
  if citation.job = job ∧ citation.output = output ∧
      winner.history = citation.history ∧ winner.scope = citation.scope ∧
      winner.request = citation.request ∧ winner.generation = citation.generation ∧
      winner.offer ∈ citation.offers then
    match valid : order.validate, NamedReceipt.decode winner.retained source with
    | .ok checked, .ok live =>
      let work := checked.work
      let original := checked.claim
      if work.derivationPath = citation.derivation ∧ work.outputName = output ∧
          work.outputPath = citation.path ∧ winner.derivation = citation.derivation ∧
          winner.output = output ∧ (citation.path = none ∨ citation.path = some winner.path) then
        if original.reference = source ∧ live.reference = source ∧
            original.root.path = winner.path ∧ live.root = original.root ∧
            PublicationEvidence.sameMetadata original.table live.table = true then
          .ok ⟨order, checked, valid⟩
        else .error "delivery retention differs from original selection"
      else .error "delivery selection differs from launch or joined result"
    | _, _ => .error "invalid delivery launch or retention report"
  else .error "delivery selection and winning grant disagree"

/-- Preserve the original report. A fresh observation can carry a different
tag, but must agree on the source, root and full table. -/
@[expose] def assemble (job : List String) (output : String) (citation : Citation)
    (winner : Winner) (target : Target) (source : String) (receipt : Json) : Except String Order :=
  Assembled.order <$> assembleChecked job output citation winner target source receipt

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
  obtain ⟨a, made, rfl⟩ := Except.map_eq_ok.mp issued
  simp only [assembleChecked] at made
  repeat' first | contradiction | split at made
  rename_i registration _ checked live _ decoded selection evidence
  have valid := a.checked
  cases made
  obtain ⟨name, out, history, scope, key, generation, member⟩ := registration
  obtain ⟨drv, label, path, built, selected, known⟩ := selection
  obtain ⟨prior, current, resolved, root, rows⟩ := evidence
  exact ⟨name, out, history, scope, key, generation, member, rfl, checked.launch,
    checked.work, checked.claim, live, checked.bound ▸ checked.interpreted, drv, label, path, built,
    selected, known, valid, decoded, prior, current, resolved, root,
    fun _ => PublicationEvidence.sameMetadata_lookup rows⟩

end Hydra.Controller.NamedDelivery.Issue
