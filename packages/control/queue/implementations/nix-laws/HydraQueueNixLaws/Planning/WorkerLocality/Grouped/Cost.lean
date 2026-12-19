module

public import HydraPlanningLaws.Forecast.Locality.Grouped.Cost
public import HydraQueueNixLaws.Planning.WorkerLocality.Grouped.Trace
import HydraQueueNixLaws.Planning.WorkerLocality.Grouped.Groups
import HydraPlanningLaws.Forecast.Locality.Grouped.Coverage

/-! Account for every root of the two placements from the grouped refinement
and its captured offers under one interpretation of missing registrations. -/

namespace Hydra.Controller.Planning.WorkerLocality.Grouped

open Hydra.Scheduler Hydra.Completion
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Scheduler.Locality.Grouped (Inventory coverage improves improves_cost)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {offers : Capture} {policy : Policy}

/-- Interpret a selection through its original named proposal. The default
outside this domain is irrelevant for every captured probe target. -/
public def destination (offers : Capture) (choice : Snapshot.Selection) : UInt64 × String :=
  match offers.callFor choice.requestId choice.alternative.id with
  | none => default
  | some grant =>
    match Agent.LaunchDescriptor.NamedCapacity.interpret grant.val.request.descriptor with
    | .ok (_, expected) => (grant.val.request.claimant, expected.derivationPath)
    | .error _ => default

/-- The cost function names exactly the store and root used for the probe. -/
public theorem destination_target (target : Target offers policy) :
    destination offers target.choice =
      (target.route.claimant, target.selection.expected.derivationPath) := by
  simp [destination, target.captured, target.selection.decoded, target.claimant]

variable {incumbent : Snapshot.Plan} {clock : IO Nat} {group : ObserveGroup} {s t : Token}
  {advice : PhaseAdvice.Advice offers.snapshot incumbent}

/-- A changed placement admits these actual observations. Under one stable
inventory that explains both readings at each changed store, the full plan
cost decreases, counting each missing path once per receiving store. -/
public theorem moved_cost {config : Config} {observe : Observe}
    {lineage : Option LedgerLineage} {pool : String}
    {planner : Snapshot → IO (Except String Snapshot.Plan)}
    (ok : refine clock config policy observe group lineage pool planner offers incumbent s =
      .ok advice t)
    (valid : offers.snapshot.validate incumbent = .ok ())
    (changed : advice.result.1 ≠ incumbent) :
    ∃ authority u start a b batch estimate cut c after last changes x y final,
      let deadline := start + config.timeoutMs
      lineage = some authority ∧
      Compared clock config policy observe authority planner offers incumbent advice.result.1 s u ∧
      clock s = .ok start a ∧ authority.verify a = .ok () b ∧
      probe clock observe deadline start (offers := offers) (policy := policy) batch b =
        .ok (some (cut, estimate)) c ∧
      costs clock group deadline after batch.toArray estimate incumbent advice.result.1 u =
        .ok (some (last, changes)) x ∧ improves changes = true ∧
      authority.verify x = .ok () y ∧ clock y = .ok final t ∧ final < deadline ∧
      ∀ i : Inventory, (∀ c ∈ changes, i.reports c.store c.before ∧ i.reports c.store c.after) →
        i.cost (destination offers) advice.result.1 < i.cost (destination offers) incumbent := by
  obtain ⟨authority, u, start, a, b, batch, estimate, cut, c, after, last, changes, x, y, final,
    pinned, compared, first, checked, probed, _, priced, strict, again, timed, _, _, _, early⟩ :=
    refine_changed ok valid changed
  refine ⟨authority, u, start, a, b, batch, estimate, cut, c, after, last, changes, x, y, final,
    pinned, compared, first, checked, probed, priced, strict, again, timed, early, ?_⟩
  intro i reports
  obtain ⟨common, apart, old, new⟩ :=
    coverage (costs_groups priced (destination offers) (fun target _ => destination_target target))
  exact improves_cost strict apart ⟨old, fun c hc => (reports c hc).1⟩
    ⟨new, fun c hc => (reports c hc).2⟩

end Hydra.Controller.Planning.WorkerLocality.Grouped
