module

public import HydraStoreApi.AddressedClosure
public import HydraNix.Nix
import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser
import Std.Data.TreeMap.Lemmas
import Std.Data.TreeSet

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
  deriving BEq, DecidableEq, Repr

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
public def Metadata.artifact (metadata : Metadata) (path : String) : Artifact :=
  ⟨path, metadata.narHash, metadata.narSize⟩

/-- A finite set of candidate registrations, keyed by their addresses. -/
public abbrev Table := Std.TreeMap String Metadata

/-- The interpretation of registration lookup by path. -/
public def resolve (table : Table) (address : String) : Option Artifact :=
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
public def checkClosure (table : Table) (roots : Array Artifact) : Bool :=
  !roots.isEmpty &&
    (roots.all fun root => decide (resolve table root.path = some root)) &&
    (table.toList.all fun (_, metadata) =>
      metadata.references.all fun address => (resolve table address).isSome)

/-- Compare exact receipt representations, including reference order. -/
public def sameMetadata (first second : Table) : Bool :=
  decide (first.toList = second.toList)

/-- Equal metadata tables interpret every address the same way. -/
public theorem sameMetadata_lookup {first second : Table} {address : String}
    (checked : sameMetadata first second = true) :
    first[address]? = second[address]? := by
  have rows : first.toList = second.toList := of_decide_eq_true checked
  apply Option.ext
  intro metadata
  rw [← Std.TreeMap.mem_toList_iff_getElem?_eq_some,
    ← Std.TreeMap.mem_toList_iff_getElem?_eq_some, rows]

/-- Give a freshly observed reference set a deterministic representation.
Never rewrite the bytes of an existing receipt. -/
public def Metadata.normalized (row : Metadata) : Metadata :=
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
public def sameObservation (first second : Table) : Bool :=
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
public def Coherent (table : Table) (declared : Artifact → Set String)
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
  simp only [checkClosure, Bool.and_eq_true] at checked
  obtain ⟨⟨_, rootsChecked⟩, referencesChecked⟩ := checked
  rw [Array.all_eq_true_iff_forall_mem] at rootsChecked
  rw [List.all_eq_true] at referencesChecked
  apply (AddressedClosure.usable_iff_exists_closed_subset _ _ _ _).mpr
  refine ⟨{artifact | resolve table artifact.path = some artifact}, ?_, ?_, ?_⟩
  · intro root requested
    exact of_decide_eq_true (rootsChecked root requested)
  · intro artifact certified
    change resolve table artifact.path = some artifact at certified
    unfold resolve at certified
    cases selected : table[artifact.path]? with
    | none => simp [selected] at certified
    | some metadata =>
      have equal : metadata.artifact artifact.path = artifact := by simpa [selected] using certified
      exact equal ▸ (coherent selected).2.1
  · intro artifact certified address reference
    change resolve table artifact.path = some artifact at certified
    unfold resolve at certified
    cases selected : table[artifact.path]? with
    | none => simp [selected] at certified
    | some metadata =>
      have equal : metadata.artifact artifact.path = artifact := by simpa [selected] using certified
      rw [← equal, (coherent selected).2.2] at reference
      have resolved := referencesChecked (artifact.path, metadata)
        (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr selected)
      have existsAt := (Array.all_eq_true_iff_forall_mem.mp resolved) address reference
      unfold resolve at existsAt
      cases target : table[address]? with
      | none => simp [target] at existsAt
      | some targetMetadata =>
        refine ⟨targetMetadata.artifact address, ?_, (coherent target).1⟩
        change resolve table address = some (targetMetadata.artifact address)
        simp [resolve, target, Metadata.artifact]

/-- The caller's logical destination and observation, and the store
namespace shared by the candidate paths. -/
public structure Scope where
  /-- The destination the caller intends to observe. -/
  destination : String
  /-- The caller's identity for this observation. -/
  observation : String
  /-- The absolute store directory whose addresses appear in this observation. -/
  storeDir : System.FilePath

private def validBasename (name : String) : Bool :=
  name.length > 33 && name.toList[32]? == some '-' &&
    (name.toList.take 32).all (fun c => "0123456789abcdfghijklmnpqrsvwxyz".contains c) &&
    name.toList.all (fun c => c.isAlphanum || "+-._?=".contains c)

private def validPath (storeDir : System.FilePath) (path : String) : Bool :=
  ((System.FilePath.mk path).fileName).any fun name =>
    validBasename name && (storeDir / name).toString == path

/-- Interpret the metadata rows of Nix's version 2 path-info format. Each
row is a registration observation. The conversion adds the verified store
prefix to each basename and reference and orders each reference set. -/
public def readMetadata (storeDir : System.FilePath) (json : String) : Except String Table := do
  let info ← (← (← Json.parse json).getObjVal? "info").getObj?
  let mut table : Table := {}
  for (basename, row) in info.toArray do
    let declaredStore ← row.getObjValAs? String "storeDir"
    let version ← row.getObjValAs? Nat "version"
    unless version == 2 && storeDir.isAbsolute && declaredStore == storeDir.toString do
      throw s!"unexpected Nix path-info version or store directory for {basename}"
    let narHash ← row.getObjValAs? String "narHash"
    let narSize ← row.getObjValAs? Nat "narSize"
    let refs ← row.getObjValAs? (Array String) "references"
    unless validBasename basename && !narHash.isEmpty && refs.all validBasename do
      throw s!"invalid Nix path-info metadata for {basename}"
    let references := refs.map fun (reference : String) => (storeDir / reference).toString
    table := table.insert (storeDir / basename).toString (Metadata.mk narHash narSize references).normalized
  return table

/-- A successful capture retains its metadata, the exact roots that were
checked, and the command's store selector. The caller's observation scope is
distinct from that locator. -/
public structure Receipt where
  private mk ::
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

private def invoke (nix : System.FilePath) (client : Nix.Client) (arguments : Array String)
    (input : Option String := none) : IO String := do
  let result ← IO.Process.output {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command", "--store", client.store] ++ arguments
  } input
  if result.exitCode != 0 then
    throw (IO.userError
      s!"nix {String.intercalate " " arguments.toList} exited with code {result.exitCode}\n{result.stderr}")
  return result.stdout

private def readPaths (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (paths : Array String) : IO Table := do
  let json ← invoke nix client (#["path-info", "--recursive", "--json", "--json-format", "2", "--"] ++ paths)
  return ← IO.ofExcept (readMetadata scope.storeDir json)

private def readCapture (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (paths : Array String) : IO Table := do
  unless !scope.destination.isEmpty && !scope.observation.isEmpty &&
      !paths.isEmpty && scope.storeDir.isAbsolute &&
      scope.storeDir.toString.toList.all (fun c => !c.isWhitespace && c != '\x00') do
    throw (IO.userError "expected a named destination and observation in an absolute store directory")
  unless paths.all (validPath scope.storeDir) do
    throw (IO.userError "expected absolute roots in the named Nix store directory")
  readPaths nix client scope paths

private def verifyTrust (nix : System.FilePath) (client : Nix.Client) (advertised : Table) : IO Unit := do
  let paths := String.intercalate "\n" (advertised.toList.map Prod.fst) ++ "\n"
  discard <| invoke nix client #["store", "verify", "--no-contents", "--stdin"] (some paths)

/-- Check the supplying store's advertised closure and trust against
independent evidence. This does not read its NAR contents and cannot
supply a receipt. The receiver must verify the actual contents locally. -/
public def checkAdvertisement (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (roots : Array Artifact) (expected : Table) : IO Unit := do
  let advertised ← readCapture nix client scope (roots.map Artifact.path)
  unless checkClosure advertised roots && sameObservation expected advertised do
    throw (IO.userError "advertised Nix closure differs from the expected exact closure")
  verifyTrust nix client advertised

/-- Observe a protected origin's recursive advertisement under the client's
Nix trust policy. This is a client metadata observation, with no assertion of
source contents, availability or particular signer. -/
public def advertiseAt (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (path : String) : IO (Artifact × Table) := do
  let table ← readCapture nix client scope #[path]
  let some root := resolve table path
    | throw (IO.userError "no advertisement for the requested address")
  unless checkClosure table #[root] do
    throw (IO.userError "incomplete advertised closure")
  verifyTrust nix client table
  unless sameObservation table (← readPaths nix client scope #[path]) do
    throw (IO.userError "Nix closure metadata changed during advertisement")
  return (root, table)

private def verifyCaptured (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (roots : Array Artifact) (before : Table) : IO Receipt := do
  if checked : checkClosure before roots = true then
    let verifyPaths := String.intercalate "\n" (before.toList.map Prod.fst) ++ "\n"
    let _ ← invoke nix client #["store", "verify", "--stdin"] (some verifyPaths)
    let after ← readPaths nix client scope (roots.map Artifact.path)
    unless sameObservation before after do
      throw (IO.userError "Nix closure metadata changed during publication observation")
    return ⟨scope, client.store, before, roots, checked⟩
  else
    throw (IO.userError "Nix publication observation has missing references or changed root identities")

/-- Collect a finite publication certificate at a configured Nix store.
Check that the expected roots match its registration metadata, ask Nix to
verify the NAR bytes and configured trust of each returned path, then compare
the closure metadata again. A caller can additionally require the metadata
of an exact previously observed closure. In that case retain its original
reference presentation in the receipt. The checks report these command
observations. The store can change and restore the same metadata between
reads. Correspondence to an atomic or retained destination observation
requires a guarantee from the deployment. -/
public def capture (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (roots : Array Artifact) (expectedClosure : Option Table := none) : IO Receipt := do
  let before ← readCapture nix client scope (roots.map Artifact.path)
  unless expectedClosure.all (sameObservation before) do
    throw (IO.userError "Nix publication metadata differs from the expected exact closure")
  verifyCaptured nix client scope roots (expectedClosure.getD before)

/-- Observe the exact artifact registered at an already accepted address.
The configured store supplies its NAR identity. The caller establishes the
relation between this live observation and the operation that selected the
address, and provides coherence of the store view. -/
public def captureAt (nix : System.FilePath) (client : Nix.Client) (scope : Scope)
    (path : String) : IO (Artifact × Receipt) := do
  let before ← readCapture nix client scope #[path]
  let some root := resolve before path
    | throw (IO.userError "Nix publication observation has no registration for the selected address")
  return (root, ← verifyCaptured nix client scope #[root] before)

end Hydra.Store.PublicationEvidence
