module

public import HydraQueue.NamedEvaluationMaterialization.Selection
public import HydraQueue.DurableQueue.RealizationEnrollment
public import HydraQueue.DurableQueue.RequestRange
public import HydraFoundation.Distinct
import HydraQueue.DurableQueue.EnrollmentPlacements
import HydraQueue.DurableQueue.Capacity.Placements
import all HydraQueue.DurableQueue.RealizationEnrollment

/-! Ordered alternatives for one selected output. A distinct worker per
alternative is a restriction of this policy, not of ordinary registration.
The caller authenticates the expected intent and supplies its allocated key. -/

public section

namespace Hydra.Controller.NamedEvaluationMaterialization

open DurableQueue Hydra.Completion Hydra.Agent.LaunchDescriptor
open RealizationHandoff (SelectedIntent)

local notation "Offer" => LiveAdmission.Placement UInt64 UInt64 String
local notation "Call" => Hydra.GrantProposal.Call UInt64 UInt64 String

/-- Each identity selects at most one preference index. -/
abbrev PlacementSet.Separated (a b : Placement) :=
  a.id ≠ b.id ∧ a.operation ≠ b.operation ∧ a.worker ≠ b.worker ∧ a.claimant ≠ b.claimant

/-- A nonempty rule with independent identities at each preference index. -/
structure PlacementSet (rule : Rule) : Type where
  nonempty : 0 < rule.placements.size
  named : ∀ i : Fin rule.placements.size,
    !rule.placements[i].id.trimAscii.isEmpty && !rule.placements[i].worker.trimAscii.isEmpty
  distinct : ∀ i j : Fin rule.placements.size, i = j ∨
    PlacementSet.Separated rule.placements[i] rule.placements[j]

namespace PlacementSet

variable {rule : Rule} {limits : Array ResourceReservation.Limit} {expected retained : SelectedIntent}

/-- Test the projections independently: distinct tuples alone permit shared claimants. -/
@[expose] def independent (ps : Array Placement) : Bool :=
  ps.allDistinctBy (·.id) && ps.allDistinctBy (·.operation) &&
  ps.allDistinctBy (·.worker) && ps.allDistinctBy (·.claimant)

theorem independent_iff (ps : Array Placement) : independent ps = true ↔
    ∀ i j : Fin ps.size, i = j ∨ Separated ps[i] ps[j] := by
  simp only [independent, Bool.and_eq_true, Array.allDistinctBy_iff_injective, Separated]
  grind

/-- Check the configured identities without changing their order. -/
def validate (r : Rule) : Except String (PlacementSet r) :=
  if h : 0 < r.placements.size then
    if named : ∀ i : Fin r.placements.size,
        (!r.placements[i].id.trimAscii.isEmpty && !r.placements[i].worker.trimAscii.isEmpty) = true then
      if distinct : independent r.placements then
        .ok ⟨h, named, (independent_iff _).mp distinct⟩
      else .error "repeated placement identity"
    else .error "blank placement or worker"
  else .error "empty placement set"

/-- Require the complete cited array before any eligibility filtering. -/
def decode (bounds : Array ResourceReservation.Limit) (item : SelectedIntent) :
    Except String (RealizationEnrollment.Citation × Array Offer) := do
  let some text := String.fromUTF8? item.evidence | throw "invalid placement evidence"
  let json ← Lean.Json.parse text
  if (← json.getObj?).contains "jointReport" || isJointSelection item.origin.selection then
    throw "expected one selected output"
  let some report ← RealizationEnrollment.citation json | throw "missing report citation"
  return (report, ← (Capacity.Mode.named bounds).decodePlacements json)

/-- Match the charged descriptor as well as the identity fields. -/
def agrees (r : Rule) (item : SelectedIntent) (report : RealizationEnrollment.Citation)
    (p : Placement) (o : Offer) : Bool :=
  match NamedCapacity.interpret o.descriptor with
  | .error _ => false
  | .ok (inner, work) =>
    o.id == p.id && o.worker == p.worker && o.operation == p.operation && o.claimant == p.claimant &&
    work.profile == p.profile && work.originStore == some r.originStore &&
    work.targetStore == some p.targetStore && work.storeDir == some r.storeDir &&
    report.matchesWork item work &&
    (ResourceReservation.Binding.encode ⟨inner, p.demand⟩).toOption == some o.descriptor

/-- Checked discovery of the complete retained set for one expected child. -/
structure Discovery (r : Rule) (bounds : Array ResourceReservation.Limit)
    (original saved : SelectedIntent) where
  roster : PlacementSet r
  exact : saved = original
  selected : saved.origin.name = r.name ∧ saved.origin.selection = r.output
  report : RealizationEnrollment.Citation
  offers : Array Offer
  decoded : decode bounds saved = .ok (report, offers)
  size : offers.size = r.placements.size
  checked : ∀ i : Fin r.placements.size,
    agrees r saved report r.placements[i] (offers[i.val]'(size.symm ▸ i.isLt)) = true

/-- Reject a changed citation, a partial set and any permutation. -/
def discover (r : Rule) (bounds : Array ResourceReservation.Limit)
    (original saved : SelectedIntent) : Except String (Discovery r bounds original saved) := do
  let roster ← validate r
  if exact : saved = original then
    if selected : saved.origin.name = r.name ∧ saved.origin.selection = r.output then
      match decoded : decode bounds saved with
      | .error reason => throw reason
      | .ok (report, offers) =>
        if size : offers.size = r.placements.size then
          if ok : ∀ i : Fin r.placements.size,
              agrees r saved report r.placements[i] (offers[i.val]'(size.symm ▸ i.isLt)) = true then
            return ⟨roster, exact, selected, report, offers, decoded, size, ok⟩
        throw "changed placement set"
  throw "changed selected intent"

namespace Discovery

variable (d : Discovery rule limits expected retained)

/-- The original offer at a policy index, with no replanning or filtering. -/
def offer (i : Fin rule.placements.size) : Offer :=
  d.offers[i.val]'(d.size.symm ▸ i.isLt)

/-- No decoded offer is omitted, even if another worker is preferred. -/
theorem covers (o : Offer) : o ∈ d.offers ↔ ∃ i, d.offer i = o := by
  rw [Array.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, d.size ▸ hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, d.size.symm ▸ i.isLt, rfl⟩

/-- The entire configured offer belongs to one cited job, including
the optional output path, profile, stores and canonical demand. -/
theorem launch (i : Fin rule.placements.size) :
    let p := rule.placements[i]
    let o := d.offer i
    o.id = p.id ∧ o.worker = p.worker ∧ o.operation = p.operation ∧ o.claimant = p.claimant ∧
    ∃ inner work, NamedCapacity.interpret o.descriptor = .ok (inner, work) ∧
      work.profile = p.profile ∧ work.originStore = some rule.originStore ∧
      work.targetStore = some p.targetStore ∧ work.storeDir = some rule.storeDir ∧
      d.report.matchesWork retained work ∧
      ResourceReservation.Binding.encode ⟨inner, p.demand⟩ = .ok o.descriptor := by
  have checked : agrees rule retained d.report rule.placements[i] (d.offer i) := d.checked i
  unfold agrees at checked
  split at checked
  · contradiction
  rename_i inner work parsed
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at checked
  obtain ⟨id, worker, op, who, profile, origin, target, dir, citation, charge⟩ := checked
  refine ⟨id, worker, op, who, inner, work, parsed, profile, origin, target, dir, citation, ?_⟩
  cases h : ResourceReservation.Binding.encode ⟨inner, rule.placements[i].demand⟩ <;>
    simp_all only [Except.toOption, reduceCtorEq, Option.some.injEq]

/-- One input to the first-grant enrollment interface. -/
structure Input where
  intent : SelectedIntent
  id : String
  worker : String
  call : Call

/-- Group by the original first-generation realization key. The caller
checks that the registry allocated this key to the retained intent. -/
def inputs (key : Key) : Except String (Fin rule.placements.size → Input) :=
  if firstRealization ≤ key.request ∧ key.generation = 0 then
    .ok fun i =>
      let p := rule.placements[i]
      ⟨retained, p.id, p.worker, ⟨key, p.operation, ⟨p.claimant, none, (d.offer i).descriptor⟩⟩⟩
  else .error "expected a first realization key"

/-- Every input repeats a cited launch with the configured charge and the
same registration. The evidence is retained verbatim. -/
theorem enrolled {key group} (ok : d.inputs key = .ok group) (i : Fin rule.placements.size) :
    firstRealization ≤ key.request ∧ key.generation = 0 ∧
    (group i).intent = expected ∧ (group i).id = rule.placements[i].id ∧
    (group i).worker = rule.placements[i].worker ∧ (group i).call.key = key ∧
    (group i).call.operation = rule.placements[i].operation ∧
    (group i).call.request.claimant = rule.placements[i].claimant ∧
    (group i).call.request.expected = none ∧
    hasExactOffer (RealizationEnrollment.filter retained (some d.report) d.offers) (group i).call := by
  unfold inputs at ok
  split at ok
  · rename_i valid
    cases ok
    refine ⟨valid.1, valid.2, d.exact, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    rw [RealizationEnrollment.exact_offer_iff]
    obtain ⟨_, _, operation, who, inner, work, parsed, _, _, _, _, citation, _⟩ := d.launch i
    refine ⟨rfl, ⟨d.offer i, (d.covers _).2 ⟨i, rfl⟩, operation, who, rfl⟩, inner, work, parsed, ?_⟩
    simpa only [RealizationEnrollment.Citation.matchesWork, Bool.and_eq_true, beq_iff_eq, and_assoc]
      using citation
  · contradiction

/-- Alternative inputs cannot alias one another at any of the four identities. -/
theorem separate {key group} (ok : d.inputs key = .ok group)
    {i j : Fin rule.placements.size} (different : i ≠ j) :
    (group i).id ≠ (group j).id ∧ (group i).call.operation ≠ (group j).call.operation ∧
    (group i).worker ≠ (group j).worker ∧
    (group i).call.request.claimant ≠ (group j).call.request.claimant := by
  unfold inputs at ok
  split at ok
  · cases ok
    exact (d.roster.distinct i j).resolve_left different
  · contradiction

end Discovery
end PlacementSet
end Hydra.Controller.NamedEvaluationMaterialization
