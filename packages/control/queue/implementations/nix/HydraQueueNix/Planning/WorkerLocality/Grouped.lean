module

public import HydraQueueNix.Planning.WorkerLocality
public import HydraPlanning.Locality.Grouped
import all HydraQueueNix.Planning.WorkerLocality
import HydraFoundation.Distinct
import Std.Data.ExtTreeMap

/-! Veto an additive placement change unless the missing inputs for the
same two plans also decrease when counted once per receiving store. -/

namespace Hydra.Controller.Planning.WorkerLocality

open Hydra.Scheduler Hydra.Completion
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Controller.NamedRealizationConsumer (Route)
open Hydra.GrantProposal (Call)

/-- Observe the union for a single receiving store under the original
comparison deadline. Preserve the captured request order. -/
public abbrev ObserveGroup := Route → String → Array (Call UInt64 UInt64 String) → Nat → IO (Option Nat)

namespace Grouped

open Hydra.Scheduler.Locality.Grouped (Reading Change improves)

/-- The checked route table already has distinct claimants and endpoints.
The operator must also assign distinct pins to distinct physical receivers. -/
public def validate (policy : Policy) : Except String Unit := do
  unless policy.routes.allDistinctBy Prod.snd do
    throw "grouped worker locality requires distinct receiving store scopes"

variable {offers : Capture} {policy : Policy}

private local instance {α β} [Ord α] [Ord β] : Ord (α × β) := lexOrd

private abbrev Batch (offers : Capture) (policy : Policy) := Array (Target offers policy)

-- Also compare scalar probes for unselected alternatives. The same
-- provisioned derivation at the same receiver must have one cost.
private def consistent (batch : Batch offers policy) (estimate : Locality.Estimate) : Bool := Id.run do
  let mut roots : Std.ExtTreeMap (UInt64 × String × String) Nat lexOrd.compare := {}
  for target in batch do
    let expected := target.selection.expected
    let key := (target.route.claimant, expected.profile, expected.derivationPath)
    let some bytes := estimate target.choice | return false
    if let some prior := roots[key]? then
      unless bytes == prior do return false
    else roots := roots.insert key bytes
  return true

private def scores (estimate : Locality.Estimate) (group : Batch offers policy) :
    Option (List (String × Nat)) := do
  let values ← group.toList.mapM fun target => do
    return (target.selection.expected.derivationPath, ← estimate target.choice)
  return values.distinct

private def read (clock : IO Nat) (observe : ObserveGroup) (deadline last : Nat)
    (estimate : Locality.Estimate) (group : Batch offers policy) :
    IO (Option (Nat × Reading)) := do
  let some values := scores estimate group | return none
  if group.size ≤ 1 then return some (last, ⟨values, (values.map Prod.snd).sum⟩)
  let some first := group[0]? | return none
  let now ← clock
  unless last ≤ now && now < deadline do return none
  let some total ← observe first.route first.scope (group.map (·.grant.val)) deadline | return none
  return some (now, ⟨values, total⟩)

/-- Price changed groups of the restored hard offers. An identical ordered
group cancels. Repeated derivations retain all their distinct grant keys in
the observation, but contribute only one individual bound per root. -/
public def costs (clock : IO Nat) (observe : ObserveGroup) (deadline last : Nat)
    (batch : Array (Target offers policy)) (estimate : Locality.Estimate)
    (incumbent proposed : Snapshot.Plan) : IO (Option (Nat × List Change)) := do
  unless consistent batch estimate do return none
  let targets := batch.lookupByKey (·.choice) (incumbent.selected.size + proposed.selected.size)
  let some old := incumbent.selected.mapM targets.get | return none
  let some new := proposed.selected.mapM targets.get | return none
  let mut changes := []
  let mut cut := last
  let stores := ((old ++ new).toList.map (·.route.claimant)).distinct
  let byStore := fun (rows : Batch offers policy) => rows.groupByKey (·.route.claimant)
  let prior := byStore old
  let proposed := byStore new
  for store in stores do
    let a := prior[store]?.getD #[]
    let b := proposed[store]?.getD #[]
    let both := a ++ b
    let some first := both[0]? | return none
    unless both.all (·.selection.expected.profile == first.selection.expected.profile) do return none
    if a.map (·.choice) == b.map (·.choice) then continue
    let some (middle, before) ← read clock observe deadline cut estimate a | return none
    let some (next, after) ← read clock observe deadline middle estimate b | return none
    changes := ⟨store, before, after⟩ :: changes
    cut := next
  return some (cut, changes)

/-- An optional second check of a strict additive improvement. It can
retain the incumbent, but cannot select a third placement. -/
public def decideChange {incumbent : Snapshot.Plan}
    (clock : IO Nat) (observe : ObserveGroup) (authority : LedgerLineage)
    (batch : Array (Target offers policy)) (estimate : Locality.Estimate)
    (after deadline : Nat) (advice : PhaseAdvice.Advice offers.snapshot incumbent) :
    IO (PhaseAdvice.Advice offers.snapshot incumbent) := do
  let (plan, effect) := advice.result
  unless effect == some .changed do return advice
  let some (last, changes) ← costs clock observe deadline after batch estimate incumbent plan
    | return .unavailable
  unless improves changes do return .unavailable
  authority.verify
  let final ← clock
  if after ≤ last && last ≤ final && final < deadline then return advice
  return .unavailable

/-- Require a strict improvement also under shared-input accounting.
Each claimant's pin must denote one distinct, stable receiving store.
All readings use the additive comparison's original absolute deadline. -/
public def refine (clock : IO Nat) (config : Config) (policy : Policy) (observe : Observe)
    (observeGroup : ObserveGroup) (lineage : Option LedgerLineage) (_pool : String)
    (planner : Snapshot → IO (Except String Snapshot.Plan)) :
    OfferedRefinement UInt64 UInt64 String :=
  attempt config policy lineage fun authority offers incumbent => do
    unless (validate policy).isOk do return .unavailable
    comparePlacement clock config policy observe authority planner offers incumbent
      (decideChange clock observeGroup authority)

end Grouped
end Hydra.Controller.Planning.WorkerLocality
