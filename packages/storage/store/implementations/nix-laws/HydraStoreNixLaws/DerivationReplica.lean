module

public import HydraStore.DerivationReplica

/-! Laws for staged derivation replicas. -/

namespace Hydra.Store.DerivationReplica

open Hydra.Evaluator
open PublicationEvidence

/-- Every address at the destination has the same registration metadata as
in the origin observation, including dependencies other than the root. -/
public theorem Receipt.metadata_eq {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    {selected : DerivationEvidence.Request storeDir job name} {origin : Origin selected}
    (receipt : Receipt origin) (address : String) :
    origin.table[address]? = receipt.destination.table[address]? :=
  sameMetadata_lookup receipt.destinationAgrees

/-- The derivation named by the report has a usable exact closure in a view
which coherently interprets the registered destination. Continued use
requires that the worker keep this closure available. -/
public theorem Receipt.confirms {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    {selected : DerivationEvidence.Request storeDir job name} {origin : Origin selected}
    (receipt : Receipt origin) {declared : Artifact → Set String}
    {resolution : String → Option Artifact} {accepted : Set Artifact}
    (coherent : Coherent receipt.destination.table declared resolution accepted) :
    origin.root.path = job.drvPath ∧
      AddressedClosure.usable declared resolution accepted {origin.root} := by
  refine ⟨origin.reported, ?_⟩
  have sameRoots : {artifact | artifact ∈ receipt.destination.roots} =
      ({origin.root} : Set Artifact) := by
    ext artifact
    change artifact ∈ receipt.destination.roots ↔ artifact ∈ ({origin.root} : Set Artifact)
    simp only [receipt.destinationRoots, Array.mem_singleton, Set.mem_singleton_iff]
  exact sameRoots ▸ receipt.destination.usable coherent

/-- Omitting, adding or changing an entry in the receiving observation
would contradict the receipt, including for paths already present. -/
public theorem AdvertisedReceipt.metadata_eq {storeDir : System.FilePath} {job : Iets.Job}
    {name : String} {selected : DerivationEvidence.Request storeDir job name} {source target : Endpoint}
    (receipt : AdvertisedReceipt selected source target) (address : String) :
    receipt.advertised[address]? = receipt.destination.table[address]? :=
  sameMetadata_lookup receipt.agrees
