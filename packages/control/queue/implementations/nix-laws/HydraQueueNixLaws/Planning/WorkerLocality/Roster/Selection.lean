module

public import HydraQueueNix.Planning.WorkerLocality.Roster
public import HydraQueueNix.Planning.WorkerLocality.Roster.Refine
public import HydraPlanningLaws.Forecast.Locality.Coverage
public import HydraQueueNixLaws.Planning.WorkerLocality
public import HydraQueueNixLaws.Planning.WorkerLocality.Grouped
import all HydraQueueNixLaws.Planning.WorkerLocality.Grouped
import all HydraQueueNix.Planning.WorkerLocality.Roster
import all HydraQueueNix.Planning.WorkerLocality.Roster.Refine
import all HydraQueueNix.Planning.WorkerLocality
import all HydraQueue.Planning.WorkerLocality.Roster
import all HydraPlanningLaws.Forecast.Locality.Coverage
import Mathlib.Data.List.Monad
import Mathlib.Data.List.Sections
import Std.Data.HashSet.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Compare the pure selection and missing-path pricing inside a roster window
against the exhaustive reference and joint inventory for one accepted roster. -/

namespace Hydra.Controller.Planning.WorkerLocality.Roster

open Hydra.Scheduler Locality.Grouped Snapshot
open Hydra.Controller.DurableQueue.RealizationEligibility (Policy)
open Hydra.Controller.Planning.WorkerLocality.Grouped (destination)

/-- Every accepted row is for this exact read and these ordered proposals. -/
public theorem accepted {q : Request} (r : Accepted q) :
    r.val.map Reply.item = q.items ∧ ∀ row ∈ r.val, row.scope = q.scope := by
  have h := r.property
  simp only [matchesRequest, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2⟩

section CaptureObservation

variable {config : Config} {policy : Policy} {offers : Capture} {inc : Plan}
  {invocation cut : String} {q : Request}

/-- Preserve every captured coordinate including the resolved grant,
provisioned scope and the hard snapshot of these offers. -/
public theorem captured (made : request? config policy offers inc invocation cut = some q)
    (r : Accepted q) :
    q.scope = ⟨offers.snapshot, invocation, cut⟩ ∧
    ∀ row ∈ r.val, row.scope = q.scope ∧ ∃ t : Target offers policy,
      row.item = item t ∧ destination offers t.choice =
        (row.item.grant.request.claimant, row.item.root) := by
  obtain ⟨order, scope⟩ := accepted r
  simp [request?, Option.bind_eq_some_iff] at made
  obtain ⟨_, _, _, batch, _, _, rfl⟩ := made
  refine ⟨rfl, ?_⟩
  intro row hr
  have mem : row.item ∈ batch.map item := by
    rw [← show r.val.map Reply.item = batch.map item from order]
    exact Array.mem_map.mpr ⟨row, hr, rfl⟩
  obtain ⟨t, _, eq⟩ := Array.mem_map.mp mem
  refine ⟨scope row hr, t, eq.symm, ?_⟩
  rw [← eq, Grouped.destination_target, t.claimant]
  rfl

private def paths (r : Accepted q) (k : UInt64) (root : String) : Option (Finset String) :=
  (r.val.find? fun row =>
    row.item.grant.request.claimant == k && row.item.root == root).map fun row =>
      (row.missing.toList.map Prod.fst).toFinset

private def size (r : Accepted q) (p : String) : Option Nat :=
  ((r.val.flatMap Reply.missing).find? (·.1 == p)).map Prod.snd

/-- Lower the checked rows to the bounded reference. Only a measured
empty missing set can supply a zero-cost root. -/
public def observation (offers : Capture) (r : Accepted q) : Locality.Grouped.Observation where
  snapshotId := q.scope.snapshot.id
  destination := destination offers
  inventory := ⟨fun k root => (paths r k root).getD ∅, fun p => (size r p).getD 0⟩
  measured k root := (paths r k root).isSome

end CaptureObservation

/-- The roster comparison passed its realization, offer and product guards. -/
public def preflight (s : Snapshot) (inc : Snapshot.Plan) (limit budget : Nat) : Prop :=
  (choices s inc limit budget).isSome

variable {q : Request} (rows : Accepted q)

/-- Run the two pure stages of the comparison on the accepted request's snapshot.
The surrounding window may still refuse the result. -/
public def selectPlan (inc : Snapshot.Plan) (limit budget : Nat) : Option Snapshot.Plan := do
  let groups ← choices q.scope.snapshot inc limit budget
  choose rows groups inc

end Hydra.Controller.Planning.WorkerLocality.Roster
