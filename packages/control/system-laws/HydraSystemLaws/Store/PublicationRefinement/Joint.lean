module

import HydraWorkerSession.Protocol.WorkerControl.Joint
public import HydraSessions.JointObservation
public import HydraStoreNixLaws.PublicationEvidence.Capture
public import HydraSystemLaws.Store.PublicationTransfer
import all HydraSystemLaws.Store.PublicationRefinement
public import HydraFoundationProof.WP

/-!
# Checking the destination for one complete selection

The caller retains one selected answer, including its assignment of names
to exact artifacts. The receiving check concerns the set of those artifacts.
The deployment binds the selector to the intended destination and supplies
one coherent interpretation of each table. Tags alone cannot do this.
-/

namespace Hydra.Store.PublicationRefinement.Joint

open PublicationEvidence JobPublication
open Hydra.Protocol JointObservation

/-- A request to observe all the roots selected from one terminal bundle.
The transcript and origin index the caller's evidence for the selection. -/
public structure Query (request : Capabilities.Request String String)
    (transcript : Realization.ChainObservation) (origin : Receipt) where
  /-- Exact artifact for each requested name. -/
  selected : Selected request transcript origin
  /-- Intended receiving destination, observation label and path namespace. -/
  scope : Scope
  /-- Store selector expected for the receiving capture. -/
  selector : String

variable {request : Capabilities.Request String String}
  {transcript : Realization.ChainObservation} {origin : Receipt}
  {q : Query request transcript origin} {receiving : Receipt}

/-- A single receiving capture must answer the entire query. -/
@[expose] public def check (query : Query request transcript origin) (receipt : Receipt) : Bool :=
  checkDestination query.selected query.scope query.selector receipt

/-- For a successful Nix capture, delivery checks the actual scope, selector
and root arguments. All receiving rows, including dependencies, must agree
with the caller's original table. -/
public theorem capture_iff
    {nix : System.FilePath} {client : Nix.Client} {scope : Scope} {roots : Array Artifact}
    {expected : Option Table} {s t : Hydra.WP.World}
    (ok : capture nix client scope roots expected s = .ok receiving t) :
    Delivered check q receiving ↔
      scope.destination = q.scope.destination ∧ scope.observation = q.scope.observation ∧
      scope.storeDir = q.scope.storeDir ∧ scope.storeDir = origin.scope.storeDir ∧
      client.store = q.selector ∧ roots.toList.toFinset = q.selected.result.roots ∧
      agreesOnRows origin.table receiving.table = true := by
  obtain ⟨address, selector, captured⟩ := capture_result ok
  rw [delivered_iff]
  simp only [check, checkDestination, address, selector, captured, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, and_assoc]

/-- The roots are exactly the range of the caller's named selection. Two
names may denote one artifact, and order in the receipt is irrelevant. -/
public theorem roots_eq (delivery : Delivered check q receiving) :
    {x | x ∈ receiving.roots} = Set.range q.selected.result.output := by
  have roots := covered delivery
    (required := fun query => query.selected.result.roots)
    (present := fun receipt => receipt.roots.toList.toFinset) (by
      intro query receipt accepted
      simp only [check, checkDestination, Bool.and_eq_true, decide_eq_true_eq] at accepted
      exact accepted.1.2)
  rw [← q.selected.result.coe_roots, ← roots]
  ext x
  simp

/-- A receipt missing any selected artifact cannot finish this session,
even if another successful call supplied it at the same advertised tag. -/
public theorem missing (i : request.names) (absent : q.selected.result.output i ∉ receiving.roots) :
    ¬ Delivered check q receiving := by
  intro delivery
  apply absent
  change q.selected.result.output i ∈ {x | x ∈ receiving.roots}
  rw [roots_eq delivery]
  exact Set.mem_range_self i

/-- A delivered receipt interpreted at one receiving observation transfers
the entire named selection, with exact resolution of its dependencies. -/
public theorem transfer {worker receiver : DestinationObservation Artifact String}
    (delivery : Delivered check q receiving)
    (source : Coherent origin.table worker.references worker.resolve worker.accepted)
    (target : Coherent receiving.table receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver (Set.range q.selected.result.output) := by
  have ok := delivered_iff.mp delivery
  unfold check at ok
  have rows := (checkDestination_scope q.selected ok).2.2.2.2
  rw [← roots_eq delivery]
  exact transfer_of_receipt receiving rows source target

end Hydra.Store.PublicationRefinement.Joint
