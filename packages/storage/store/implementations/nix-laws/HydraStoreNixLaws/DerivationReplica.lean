module

public import HydraStore.DerivationReplica
public import HydraStore.DerivationFootprint
public import HydraStoreNixLaws.DerivationFootprint
import all HydraStore.DerivationReplica
import all HydraStore.PublicationEvidence
public import HydraFoundationProof.WP
import Std.Data.TreeMap.Lemmas

/-! Laws for staged derivation replicas and advertised closure checks.
A worker can use a checked local closure independently of continued
source availability. The source observation alone covers no archive bytes. -/

namespace Hydra.Store.DerivationReplica

open Hydra.Evaluator PublicationEvidence
open Hydra.WP Std.WP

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

variable {storeDir : System.FilePath} {job : Iets.Job} {name : String}
    {selected : DerivationEvidence.Request storeDir job name} {source target : Endpoint}
    {nix : System.FilePath} {s t : World}
    {receipt : AdvertisedReceipt selected source target}

section
set_option experimental.vcgen true

/-- The request to copy this derivation lies between the advertised
observation and the receiving store's independent capture. -/
public theorem stage_trace
    (ok : stageAdvertised nix source target selected s = .ok receipt t) :
    source.scope.storeDir = storeDir ∧ target.scope.storeDir = storeDir ∧
    ∃ a b, advertiseAt nix source.client source.scope job.drvPath s =
        .ok (receipt.root, receipt.advertised) a ∧
      source.client.copyDerivationTo nix target.client job.drvPath a = .ok () b ∧
      capture nix target.client target.scope #[receipt.root] (some receipt.advertised) b =
        .ok receipt.destination t := by
  apply Triple.of_ok ok
  unfold stageAdvertised
  vcgen <;> subst_vars <;> grind

/-- The two metadata reads enclosing the verification command agree.
The command takes all addresses in the agreed table on standard input. -/
public def Observed (nix : System.FilePath) (endpoint : Endpoint) (path : String)
    (table : Table) (flags : Array String) (s t : World) : Prop :=
  ∃ a b stdout before after,
    readCapture nix endpoint.client endpoint.scope #[path] s = .ok before a ∧
    sameObservation before table = true ∧
    invoke nix endpoint.client flags
      (some (String.intercalate "\n" (table.toList.map Prod.fst) ++ "\n")) a = .ok stdout b ∧
    readPaths nix endpoint.client endpoint.scope #[path] b = .ok after t ∧
    sameObservation table after = true

private theorem advertised {root : Artifact} {table : Table} {path : String}
    (ok : advertiseAt nix source.client source.scope path s = .ok (root, table) t) :
    resolve table path = some root ∧
      Observed nix source path table #["store", "verify", "--no-contents", "--stdin"] s t := by
  apply Triple.of_ok ok
  unfold advertiseAt verifyTrust
  vcgen
  all_goals subst_vars
  all_goals try grind
  · rename_i hEq
    cases hEq
    iterate 5 apply Exists.intro
    refine ⟨?_, sameObservation_self _, ?_, ?_, ?_⟩ <;> assumption

private theorem captured {root : Artifact} {table : Table} {result : PublicationEvidence.Receipt}
    (ok : capture nix target.client target.scope #[root] (some table) s = .ok result t) :
    result.scope = target.scope ∧
      Observed nix target root.path result.table #["store", "verify", "--stdin"] s t := by
  apply Triple.of_ok ok
  unfold capture verifyCaptured
  vcgen
  all_goals subst_vars
  all_goals try grind
  · simp only [Option.all, Option.getD,
      show Array.map Artifact.path { toList := [root] } = #[root.path] by simp] at *
    iterate 5 apply Exists.intro
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> assumption

end

/-- Both endpoints check the same reported derivation. Only the receiver
is asked to verify contents, including those already registered there. -/
public theorem stage_checks (ok : stageAdvertised nix source target selected s = .ok receipt t) :
    resolve receipt.advertised job.drvPath = some receipt.root ∧
    receipt.destination.scope = target.scope ∧
    ∃ a b, Observed nix source job.drvPath receipt.advertised
        #["store", "verify", "--no-contents", "--stdin"] s a ∧
      source.client.copyDerivationTo nix target.client job.drvPath a = .ok () b ∧
      Observed nix target job.drvPath receipt.destination.table
        #["store", "verify", "--stdin"] b t := by
  obtain ⟨_, _, a, b, ad, copy, received⟩ := stage_trace ok
  obtain ⟨root, first⟩ := advertised ad
  obtain ⟨scope, second⟩ := captured received
  rw [receipt.reported] at second
  exact ⟨root, scope, a, b, first, copy, second⟩

/-- Recomputing the missing registration score on the two observed tables
yields zero even without a positivity assumption on reported sizes. -/
public theorem AdvertisedReceipt.none_missing (r : AdvertisedReceipt selected source target) :
    DerivationFootprint.missing r.destination.table r.advertised.toList = some 0 := by
  have rows : ∀ row ∈ r.advertised.toList, r.destination.table[row.1]? = some row.2 := by
    rintro ⟨address, metadata⟩ present
    exact (r.metadata_eq address).symm.trans (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present)
  apply (DerivationFootprint.missing_eq_some_iff ..).mpr
  constructor
  · intro row present actual observed
    exact Option.some.inj (observed.symm.trans (rows row present))
  · have empty : (r.advertised.toList.filter fun row => r.destination.table[row.1]?.isNone) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro row present
      simp [rows row present]
    simp [empty]

variable {declared : Artifact → Set String} {resolution : String → Option Artifact}
    {accepted : Set Artifact}

/-- A successful staging operation identifies the selection's derivation
in the coherent receiving view. Its entire reference closure is usable
there, with no source availability premise. -/
public theorem stage_confirms (ok : stageAdvertised nix source target selected s = .ok receipt t)
    (coherent : Coherent receipt.destination.table declared resolution accepted) :
    resolution job.drvPath = some receipt.root ∧
    AddressedClosure.usable declared resolution accepted {receipt.root} := by
  have agrees : Coherent receipt.advertised declared resolution accepted := by
    intro address metadata row
    exact coherent ((receipt.metadata_eq address).symm.trans row)
  have found := (stage_checks ok).1
  unfold resolve at found
  obtain ⟨metadata, row, eq⟩ := Option.map_eq_some_iff.mp found
  refine ⟨(agrees row).1.trans (congrArg some eq), ?_⟩
  simpa only [Array.mem_singleton, Set.ofPred_eq_eq_singleton] using
    checkClosure_sound receipt.checked agrees

/-- Removing just one referenced body from acceptance invalidates
usability, even with unchanged addresses and a zero registration score. -/
public theorem AdvertisedReceipt.missing_body (r : AdvertisedReceipt selected source target)
    {address : String} {dependency : Artifact}
    (reference : address ∈ declared r.root) (resolved : resolution address = some dependency) :
    DerivationFootprint.missing r.destination.table r.advertised.toList = some 0 ∧
    ¬ AddressedClosure.usable declared resolution (accepted \ {dependency}) {r.root} := by
  refine ⟨r.none_missing, ?_⟩
  intro usable
  obtain ⟨_, roots, allowed, closed⟩ :=
    (AddressedClosure.usable_iff_exists_closed_subset ..).mp usable
  obtain ⟨target, present, same⟩ := closed (roots (Set.mem_singleton _)) reference
  exact (allowed present).2 (Option.some.inj (same.symm.trans resolved))

end Hydra.Store.DerivationReplica
