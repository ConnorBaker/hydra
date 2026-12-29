module

public import HydraStoreApi.AddressedClosure
public import HydraNixApi.Nix.Path
public import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet
public import HydraFoundation.Config

/-!
A finite certificate for the selected roots of one publication observation.
An address locates an object. An artifact identifies the NAR accepted at that
address. The table retains every immediate reference, even before its target
has been resolved.
-/

namespace Hydra.Store.PublicationEvidence

open Lean

/-- An accepted store path together with the identity of its NAR. -/
public structure Artifact where
  /-- The absolute path in the chosen store namespace. -/
  path : String
  /-- The NAR hash text reported by the pinned Nix adapter. -/
  narHash : String
  /-- The length of the NAR in bytes. -/
  narSize : Nat
  deriving DecidableEq, Repr, BEq, ReflBEq, LawfulBEq

/-- The NAR metadata and complete direct reference addresses for one path. -/
public structure Metadata where
  /-- The Nix NAR hash of the path. -/
  narHash : String
  /-- The length of that NAR in bytes. -/
  narSize : Nat
  /-- The declared references in the same store namespace. -/
  references : Array String
  deriving BEq, DecidableEq, Repr, Lean.FromJson, Lean.ToJson

/-- Restore the artifact identity carried by a path and its metadata. -/
@[expose] public def Metadata.artifact (metadata : Metadata) (path : String) : Artifact :=
  ⟨path, metadata.narHash, metadata.narSize⟩

/-- A finite set of candidate registrations, keyed by their addresses. -/
public abbrev Table := Std.TreeMap String Metadata

/-- The interpretation of registration lookup by path. -/
@[expose] public def resolve (table : Table) (address : String) : Option Artifact :=
  table[address]?.map (·.artifact address)

/-- The exact artifact resolved at an address carries that address. -/
public theorem resolve_path {table : Table} {address : String} {artifact : Artifact}
    (resolved : resolve table address = some artifact) : artifact.path = address := by
  unfold resolve at resolved
  obtain ⟨metadata, _, rfl⟩ := Option.map_eq_some_iff.mp resolved
  rfl

/-- Check a nonempty selection's exact root identities and that every
recorded reference of every candidate object resolves within the same table.
The table can be a closed superset of the requisite closure. -/
@[expose] public def checkClosure (table : Table) (roots : Array Artifact) : Bool :=
  !roots.isEmpty &&
    (roots.all fun root => decide (resolve table root.path = some root)) &&
    (table.toList.all fun (_, metadata) => metadata.references.all table.contains)

/-- The ordered selection is nonempty, resolves to the claimed identities,
and every direct reference has a target, including edges outside the selection. -/
public theorem checkClosure_iff (table : Table) (roots : Array Artifact) :
    checkClosure table roots = true ↔ (!roots.isEmpty) = true ∧
      (∀ root ∈ roots, resolve table root.path = some root) ∧
      ∀ (path : String) (row : Metadata), table[path]? = some row → ∀ ref ∈ row.references,
        ∃ target, resolve table ref = some target := by
  simp only [checkClosure, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem,
    List.all_eq_true, Prod.forall, Std.TreeMap.mem_toList_iff_getElem?_eq_some,
    and_assoc, ← Option.isSome_iff_exists, decide_eq_true_eq]
  simp only [Std.TreeMap.contains_eq_isSome_getElem?, resolve, Option.isSome_map]

/-- Compare exact receipt representations, including reference order. -/
@[expose] public def sameMetadata (first second : Table) : Bool :=
  decide (first.toList = second.toList)

/-- Equal metadata tables interpret every address the same way. -/
public theorem sameMetadata_lookup {first second : Table} {address : String}
    (checked : sameMetadata first second = true) :
    first[address]? = second[address]? :=
  (Std.TreeMap.equiv_iff_toList_eq.mpr (of_decide_eq_true checked)).getElem?_eq

/-- Give a freshly observed reference set a deterministic representation.
Never rewrite the bytes of an existing receipt. -/
@[expose] public def Metadata.normalized (row : Metadata) : Metadata :=
  { row with references := (Std.TreeSet.ofList row.references.toList).toArray }

/-- Normalization compares the NAR hash and size fields and the declared
edges. Reference order and repeated edges carry no information. -/
public theorem Metadata.normalized_eq_iff (a b : Metadata) :
    a.normalized = b.normalized ↔ a.narHash = b.narHash ∧ a.narSize = b.narSize ∧
      ∀ path, path ∈ a.references ↔ path ∈ b.references := by
  simp [normalized, Metadata.mk.injEq, ← Std.TreeSet.equiv_iff_toArray_eq,
    Std.TreeSet.equiv_iff_forall_mem_iff, Std.TreeSet.mem_ofList]

/-- Compare a live observation with a previously issued table, which may
use a different presentation of the direct references. -/
@[expose] public def sameObservation (first second : Table) : Bool :=
  sameMetadata (first.map fun _ row => row.normalized) (second.map fun _ row => row.normalized)


/-- This comparison checks every address, including absence on either side. -/
public theorem sameObservation_iff (first second : Table) :
    sameObservation first second = true ↔
      ∀ path : String, first[path]?.map Metadata.normalized = second[path]?.map Metadata.normalized := by
  unfold sameObservation
  constructor
  · intro h path
    simpa only [Std.TreeMap.getElem?_map] using sameMetadata_lookup (address := path) h
  · intro h
    apply decide_eq_true
    apply Std.TreeMap.Equiv.toList_eq
    apply Std.TreeMap.Equiv.of_forall_constGet?_eq
    intro path
    simpa only [Std.TreeMap.getElem?_map] using h path

/-- A freshly observed table agrees with itself. -/
public theorem sameObservation_self (table : Table) : sameObservation table table = true :=
  (sameObservation_iff table table).mpr fun _ => rfl

/-- The live destination view accepts the artifacts in the certificate and
agrees with their path resolutions and complete reference metadata. The
view supplies this evidence jointly at the observation in question. -/
@[expose] public def Coherent (table : Table) (declared : Artifact → Set String)
    (resolution : String → Option Artifact) (accepted : Set Artifact) : Prop :=
  ∀ ⦃path metadata⦄, table[path]? = some metadata →
    let artifact := metadata.artifact path
    resolution path = some artifact ∧ artifact ∈ accepted ∧
      declared artifact = {reference | reference ∈ metadata.references}

/-- An accepted finite certificate justifies the resolved closure of the
joint selected roots in one coherent destination observation. -/
public theorem checkClosure_sound {table : Table} {roots : Array Artifact}
    {declared : Artifact → Set String} {resolution : String → Option Artifact}
    {accepted : Set Artifact} (checked : checkClosure table roots = true)
    (coherent : Coherent table declared resolution accepted) :
    AddressedClosure.usable declared resolution accepted {root | root ∈ roots} := by
  obtain ⟨_, rootsChecked, referencesChecked⟩ := (checkClosure_iff ..).mp checked
  apply (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mpr
  refine ⟨{artifact | resolve table artifact.path = some artifact}, ?_, ?_, ?_⟩
  · exact fun _ requested => rootsChecked _ requested
  · intro artifact certified
    obtain ⟨_, selected, equal⟩ := Option.map_eq_some_iff.mp certified
    exact equal ▸ (coherent selected).2.1
  · intro artifact certified address reference
    obtain ⟨metadata, selected, equal⟩ := Option.map_eq_some_iff.mp certified
    rw [← equal, (coherent selected).2.2] at reference
    obtain ⟨_, found⟩ := referencesChecked _ _ selected _ reference
    obtain ⟨_, row, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨_, found, (coherent row).1⟩

/-- The caller's logical destination and observation, and the store
namespace shared by the candidate paths. -/
public structure Scope where
  /-- The destination the caller intends to observe. -/
  destination : String
  /-- The caller's identity for this observation. -/
  observation : String
  /-- The absolute store directory whose addresses appear in this observation. -/
  storeDir : System.FilePath

@[expose] public def validBasename (name : String) : Bool :=
  Hydra.Store.Nix.validBasename name

@[expose] public def validPath (storeDir : System.FilePath) (path : String) : Bool :=
  Hydra.Store.Nix.validPath storeDir path

/-- Decode one `info` row of Nix's version 2 path-info format into a
normalized `Metadata` entry, checking `version == 2`, `storeDir`, and Nix
store basenames. -/
@[expose] public def readMetadataRow (storeDir : System.FilePath) (basename : String) (row : Json) :
    Except String Metadata := do
  let (declaredStore, version, narHash, narSize, refs) ← Hydra.Config.decodeObj row fun rObj =>
    (fun ds v nh ns rf => (ds, v, nh, ns, rf)) <$>
      Hydra.Config.field (α := String) rObj "storeDir" <*>
      Hydra.Config.field (α := Nat) rObj "version" <*>
      Hydra.Config.field (α := String) rObj "narHash" <*>
      Hydra.Config.field (α := Nat) rObj "narSize" <*>
      Hydra.Config.field (α := Array String) rObj "references"
  unless version == 2 && storeDir.isAbsolute && declaredStore == storeDir.toString do
    throw s!"unexpected Nix path-info version or store directory for {basename}"
  unless validBasename basename && !narHash.isEmpty && refs.all validBasename do
    throw s!"invalid Nix path-info metadata for {basename}"
  let references := refs.map fun (reference : String) => (storeDir / reference).toString
  return (Metadata.mk narHash narSize references).normalized

/-- Decode the requested rows of a Nix version 2 `path-info --json --json-format 2`
envelope directly from JSON without re-serializing. Explicit `null` rows denote
absence when `allowMissing` is true. -/
@[expose] public def readPathInfoRows (storeDir : System.FilePath) (paths : Array String)
    (raw : String) (allowMissing : Bool) : Except String Table := do
  let json ← Json.parse raw
  let (version, directory, rows) ← Hydra.Config.decodeObj json fun obj =>
    (fun v d r => (v, d, r)) <$>
      Hydra.Config.field (α := Nat) obj "version" <*>
      Hydra.Config.field (α := String) obj "storeDir" <*>
      Hydra.Config.fieldWith obj "info" (Hydra.Config.Validate.ofExcept ∘ Json.getObj?)
  unless version == 2 && storeDir.toString == directory && rows.size == paths.size do
    throw "wrong path-info response"
  let mut table : Table := {}
  for path in paths do
    let some name := (System.FilePath.mk path).fileName | throw "invalid path"
    let some value := rows.get? name | throw "incomplete path-info response"
    if value == .null then
      unless allowMissing do throw "missing source registration"
    else
      table := table.insert (storeDir / name).toString (← readMetadataRow storeDir name value)
  return table

/-- Interpret the metadata rows of Nix's version 2 path-info format. Each
row is a registration observation. The conversion adds the verified store
prefix to each basename and reference and orders each reference set. -/
@[expose] public def readMetadata (storeDir : System.FilePath) (json : String) : Except String Table := do
  let doc ← Json.parse json
  let info ← Hydra.Config.decodeObj doc fun obj =>
    Hydra.Config.fieldWith obj "info" (Hydra.Config.Validate.ofExcept ∘ Json.getObj?)
  let mut table : Table := {}
  for (basename, row) in info.toArray do
    table := table.insert (storeDir / basename).toString (← readMetadataRow storeDir basename row)
  return table

/-- A successful capture retains its metadata, the exact roots that were
checked, and the command's store selector. The caller's observation scope is
distinct from that locator. -/
public structure Receipt where
  /-- The supplied logical destination and observation. -/
  scope : Scope
  /-- The actual selector passed to every capture command. -/
  selector : String
  /-- The metadata agreed by the reads before and after verification. -/
  table : Table
  /-- The artifact identities requested by the caller. -/
  roots : Array Artifact
  /-- The executable closure check succeeded. -/
  checked : checkClosure table roots = true

/-- The captured roots are usable under a coherent external interpretation
of the table at the named view. This includes accessibility and trust as
acceptance conditions. A deployment supplies any snapshot transaction or
lease guarantees separately. -/
public theorem Receipt.usable (receipt : Receipt) {declared : Artifact → Set String}
    {resolution : String → Option Artifact} {accepted : Set Artifact}
    (coherent : Coherent receipt.table declared resolution accepted) :
    AddressedClosure.usable declared resolution accepted {root | root ∈ receipt.roots} :=
  checkClosure_sound receipt.checked coherent

/-- The direct addresses recorded for a row. Query auditing separately
requires a registration at every address, including at each leaf. -/
@[expose] public def referencesAt (table : Table) (path : String) : List String :=
  (table[path]?.map (·.references.toList)).getD []

open Hydra.Availability

/-- Check each recursive query as a set against the recorded direct rows.
An internally closed but disconnected component cannot supply extra paths. -/
public def checkRequisites (table : Table) (root : String) (paths : Array String) : Bool :=
  checkClosedReachable (referencesAt table) table.contains root paths.toList

/-- The exact closure is necessary and sufficient provided every reported
path has metadata. A missing row is not evidence for a leaf. -/
public theorem checkRequisites_iff (table : Table) (path : String) (paths : Array String) :
    checkRequisites table path paths = true ↔
      {x | x ∈ paths} = referenceClosure (fun x y => y ∈ referencesAt table x) {path} ∧
        ∀ x ∈ paths, ∃ row, table[x]? = some row := by
  simp only [checkRequisites, checkClosedReachable_iff, Array.mem_toList_iff,
    Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]

/-- The checked answer is exactly the closure of the recorded direct rows.
This conclusion does not assume a discovery order from Nix. -/
public theorem checkRequisites_sound {table : Table} {path : String} {paths : Array String}
    (ok : checkRequisites table path paths = true) :
    {x | x ∈ paths} = referenceClosure (fun x y => y ∈ referencesAt table x) {path} :=
  ((checkRequisites_iff ..).mp ok).1

/-- Require the precise union, even when a closed table has extra components. -/
@[expose] public def exactCoverage (table : Table) (paths : List String) : Bool :=
  decide (table.keys = (Std.TreeSet.ofList paths).toList)

/-- Each covered path has a unique position among the direct queries. -/
public theorem exactCoverage_sound {table : Table} {paths : List String}
    (covered : exactCoverage table paths = true) :
    table.keys.Nodup ∧ {x | x ∈ table.keys} = {x | x ∈ paths} := by
  refine ⟨Std.TreeMap.nodup_keys, ?_⟩
  unfold exactCoverage at covered
  rw [of_decide_eq_true covered]
  ext
  simp [Std.TreeSet.mem_toList, Std.TreeSet.mem_ofList]


end Hydra.Store.PublicationEvidence
