module

public import Hydra.Store.NamedReceipt
public import Hydra.Denotation.JobPublication.Retained
public import Hydra.Store.PublicationRefinement
import all Hydra.Store.PublicationEvidence
import all Hydra.Store.PublicationRefinement

/-!
# From checked Nix receipts to job output transfer

The caller associates both captures with their respective stores and
observations. Every receiving row must match the origin. The origin can
additionally hold intermediate derivations used for the selection.
-/

namespace Hydra.Store.PublicationRefinement

open PublicationEvidence JobPublication

/-- Equal metadata, as checked for a named receipt, suffices for the
one-sided comparison used by the general selection adapter. -/
public theorem agreesOnRows_of_sameMetadata {origin receiving : Table}
    (same : sameMetadata origin receiving = true) : agreesOnRows origin receiving = true := by
  apply List.all_eq_true.mpr
  rintro ⟨path, metadata⟩ found
  exact decide_eq_true ((sameMetadata_lookup same).trans
    (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp found))

/-- A checked receipt and row comparison justify an address-total transfer
between coherent views. Only the receiving selection needs to be closed. -/
public theorem transfer_of_receipt {origin : Table} (receiving : Receipt)
    {worker receiver : DestinationObservation Artifact String}
    (same : agreesOnRows origin receiving.table = true)
    (source : Coherent origin worker.references worker.resolve worker.accepted)
    (target : Coherent receiving.table receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver {a | a ∈ receiving.roots} := by
  let paired : Set Artifact := {a | a ∈ receiver.accepted ∧
    worker.references a = receiver.references a ∧
    worker.resolve a.path = some a ∧ receiver.resolve a.path = some a}
  have certified : Coherent receiving.table worker.references (resolve receiving.table) paired := by
    intro p m row
    have left := source (agreesOnRows_lookup same row)
    have right := target row
    exact ⟨by simp [resolve, row],
      ⟨right.2.1, left.2.2.trans right.2.2.symm, left.1, right.1⟩, left.2.2⟩
  obtain ⟨objects, covered, rows, closed⟩ := (AddressedClosure.usable_iff_exists_closed_subset ..).mp
    (checkClosure_sound receiving.checked certified)
  refine ⟨objects, covered, fun _ hx => (rows hx).1, ?_⟩
  intro x hx
  refine ⟨(rows hx).2.1, ?_⟩
  intro p required
  obtain ⟨y, hy, resolved⟩ := closed hx required
  exact ⟨y, hy, resolve_path resolved ▸ (rows hy).2.2⟩

/-- A fresh confirmation of a named worker claim transfers its one exact
root. The caller authenticates the worker claim and identifies the two
observations. A later time requires its own coherent receiving evidence. -/
public theorem named_receipt_transfer {claim : NamedReceipt.Claim}
    (confirmation : NamedReceipt.Confirmed claim)
    {worker receiver : DestinationObservation Artifact String}
    (source : Coherent claim.table worker.references worker.resolve worker.accepted)
    (target : Coherent confirmation.retained.observation.table
      receiver.references receiver.resolve receiver.accepted) :
    Transfer worker receiver {claim.root} := by
  have copy := transfer_of_receipt confirmation.retained.observation
    (agreesOnRows_of_sameMetadata confirmation.exactMetadata) source target
  convert copy using 1
  rw [confirmation.roots]
  ext
  simp

end Hydra.Store.PublicationRefinement
