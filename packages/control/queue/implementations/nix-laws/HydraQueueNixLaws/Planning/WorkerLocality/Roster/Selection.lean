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

/-- The provider's physical premise. Each reply reports the complete
missing set at one common observation and its exact NAR lengths. -/
private def Agrees (r : Accepted q) (i : Inventory) : Prop :=
  ∀ row ∈ r.val,
    (row.missing.toList.map Prod.fst).toFinset =
      i.missing row.item.grant.request.claimant row.item.root ∧
    ∀ pair ∈ row.missing, pair.2 = i.size pair.1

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

variable {r : Accepted q} {i : Inventory}

private theorem paths_eq (h : Agrees r i) {k root ps} (hp : paths r k root = some ps) :
    ps = i.missing k root := by
  obtain ⟨row, found, rfl⟩ := Option.map_eq_some_iff.mp hp
  have eq := Array.find?_some found
  simp only [Bool.and_eq_true, beq_iff_eq] at eq
  rw [← eq.1, ← eq.2]
  exact (h row (Array.mem_of_find?_eq_some found)).1

private theorem size_eq (h : Agrees r i) {p n} (e : size r p = some n) :
    n = i.size p := by
  obtain ⟨pair, found, rfl⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨row, hr, hm⟩ := Array.mem_flatMap.mp (Array.mem_of_find?_eq_some found)
  have selected := Array.find?_some found
  have eq : pair.1 = p := beq_iff_eq.mp selected
  rw [← eq]
  exact (h row hr).2 pair hm

private theorem cost (h : Agrees r i) {p : Plan}
    (hc : (observation offers r).covers p = true) :
    (observation offers r).inventory.cost (destination offers) p =
      i.cost (destination offers) p := by
  simp only [Locality.Grouped.Observation.covers, observation, Array.all_eq_true_iff_forall_mem,
    Bool.and_eq_true] at hc
  have root (x : UInt64 × String)
      (hx : x ∈ (p.selected.toList.map (destination offers)).toFinset) :
      (observation offers r).inventory.missing x.1 x.2 = i.missing x.1 x.2 ∧
      ∀ a ∈ i.missing x.1 x.2, (observation offers r).inventory.size a = i.size a := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have hh := hc s (by simpa using hs)
    obtain ⟨ps, hp⟩ := Option.isSome_iff_exists.mp hh.1.2
    have eq := paths_eq h hp
    constructor
    · simp [observation, hp, eq]
    · intro a ha
      have pos := ((of_decide_eq_true hh.2) a (by simpa [hp, eq] using ha)).2
      cases e : size r a with
      | none => simp [e] at pos
      | some n => simpa [observation, e] using size_eq h e
  apply Finset.sum_congr
  · apply Finset.biUnion_congr rfl
    intro x hx
    rw [(root x hx).1]
  · intro x hx
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact (root t ht).2 a ha

end CaptureObservation

-- The product orders can differ, so compare membership only.

private abbrev Batch := List Snapshot.Selection

variable {q : Request} (rows : Accepted q)

-- Keep the loop connected to the executable, including the strict tie rule.

-- Start with a validated plan. Only another validated plan can displace it.

private def alternatives (r : Snapshot.Request) : Batch :=
  r.alternatives.toList.map fun a => ⟨r.id, r.kind, a⟩

-- The runtime uses the first matching request. The reference flattens all matches.

-- Successful guards preserve the original request order after reversal.

/-- The roster comparison passed its realization, offer and product guards. -/
public def preflight (s : Snapshot) (inc : Snapshot.Plan) (limit budget : Nat) : Prop :=
  (choices s inc limit budget).isSome

/-- Run the two pure stages of the comparison on the accepted request's snapshot.
The surrounding window may still refuse the result. -/
public def selectPlan (inc : Snapshot.Plan) (limit budget : Nat) : Option Snapshot.Plan := do
  let groups ← choices q.scope.snapshot inc limit budget
  choose rows groups inc

section Price

-- Track the set and sum together, including duplicates within a row.

variable {config : Config} {policy : Policy} {offers : Capture} {inc : Plan}
  {invocation cut : String} {q : Request} {rows : Accepted q} {i : Inventory}

-- Only the request and alternative IDs drive the captured call lookup.

-- The two loops in targets preserve the complete ordered list of offers.

-- Use hard validation to connect each candidate selection to a resolved
-- proposal and accepted row, even when the candidate changes machines.

end Price

end Hydra.Controller.Planning.WorkerLocality.Roster
