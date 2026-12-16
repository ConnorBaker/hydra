module

public import HydraStore.PublicationEvidence
import all HydraStore.PublicationEvidence
import Std.Data.TreeSet

/-! Estimate the uncompressed NAR bytes of a union of derivation reference closures
missing from a worker's local store. This samples metadata, not archive
traffic, artifact integrity, continued availability or build requirements. -/

namespace Hydra.Store.DerivationFootprint

open Lean PublicationEvidence

/-- Compare each requested registration with a local metadata table.
Absent paths contribute their logical NAR length. A disagreement makes
the estimate unavailable, even if the address is registered locally. -/
@[expose] public def missing (localRows : Table) : List (String × Metadata) → Option Nat
  | [] => some 0
  | (path, expected) :: rest => do
    let bytes ← missing localRows rest
    match localRows[path]? with
    | none => return expected.narSize + bytes
    | some actual => if actual = expected then return bytes else none

/-- The score is precisely the sum over absent rows, provided all
registrations that are present agree. Each path is counted once when
the rows are the entries of the source table. -/
public theorem missing_eq_some_iff (localRows : Table) (rows : List (String × Metadata))
    (bytes : Nat) :
    missing localRows rows = some bytes ↔
      (∀ row ∈ rows, ∀ observed, localRows[row.1]? = some observed → observed = row.2) ∧
      bytes = ((rows.filter fun row => localRows[row.1]?.isNone).map (·.2.narSize)).sum := by
  induction rows generalizing bytes with
  | nil => simp [missing, eq_comm]
  | cons row rest ih =>
    obtain ⟨path, expected⟩ := row
    simp only [List.forall_mem_cons]
    cases entry : localRows[path]? with
    | none =>
      simp only [missing, entry, Bind.bind, Option.bind_eq_some_iff, ih, List.filter_cons, Option.isNone_none,
        ↓reduceIte, List.map_cons, List.sum_cons]
      simp [eq_comm]
    | some actual =>
      by_cases same : actual = expected <;>
        simp [missing, entry, ih, same]

/-- For positive source sizes, zero means every measured source row
has an exact local registration. This is a statement about the rows
supplied to the comparison, not the physical contents of the store. -/
public theorem missing_zero_iff (localRows : Table) (rows : List (String × Metadata))
    (sizes : ∀ row ∈ rows, 0 < row.2.narSize) :
    missing localRows rows = some 0 ↔ ∀ row ∈ rows, localRows[row.1]? = some row.2 := by
  induction rows with
  | nil => simp [missing]
  | cons row rest ih =>
    obtain ⟨path, expected⟩ := row
    simp only [List.forall_mem_cons] at sizes ⊢
    specialize ih sizes.2
    rw [← ih]
    cases h : missing localRows rest <;> cases entry : localRows[path]? <;>
      simp [missing, h, entry, sizes.1.ne']

private def validSize (metadata : Metadata) : Bool :=
  let hash := metadata.narHash
  let digest := (hash.drop 7).toString
  metadata.narSize > 0 && metadata.narSize < UInt64.size &&
    hash.startsWith "sha256-" && digest.length == 44 && digest.endsWith "=" &&
    "AEIMQUYcgkosw048".contains ((digest.toList[42]?).getD '!') &&
    (digest.dropEnd 1).toString.toList.all (fun c => c.isAlphanum || c == '+' || c == '/')

-- Require one answer per requested path. An explicit JSON null from the
-- worker's local path-info is the only evidence we interpret as absence.
private def decode (dir : System.FilePath) (paths : Array String) (raw : String)
    (allowMissing : Bool) : Except String Table := do
  let json ← Json.parse raw
  let version ← json.getObjValAs? Nat "version"
  let directory ← json.getObjValAs? String "storeDir"
  let rows ← (← json.getObjVal? "info").getObj?
  unless version == 2 && dir.toString == directory && rows.size == paths.size do
    throw "wrong path-info response"
  let mut present := []
  for path in paths do
    let some name := (System.FilePath.mk path).fileName | throw "invalid path"
    let some value := rows.get? name | throw "incomplete path-info response"
    if value == .null then
      unless allowMissing do throw "missing source registration"
    else
      present := (name, value) :: present
  let parsed ← readMetadata dir (Json.mkObj [("info", Json.mkObj present)]).compress
  unless parsed.toList.all (fun (_, m) => validSize m) do throw "invalid NAR metadata"
  return parsed

private def maxPaths := 256
private def maxPathBytes := 267

private def readReply (handle : IO.FS.Handle) : IO String := do
  let mut data := ByteArray.empty
  repeat
    let chunk ← handle.read 65536
    if chunk.isEmpty then break
    if data.size + chunk.size > 1048576 then throw (IO.userError "excessive path-info response")
    data := data ++ chunk
  let some text := String.fromUTF8? data | throw (IO.userError "invalid path-info response")
  return text

private def query (nix : System.FilePath) (store : Nix.Client) (dir : System.FilePath)
    (paths : Array String) (allowMissing : Bool) (deadline : Nat) : IO Table := do
  unless !paths.isEmpty && paths.size ≤ maxPaths &&
      paths.all (fun path => path.utf8ByteSize ≤ maxPathBytes && validPath dir path) &&
      (← IO.monoMsNow) < deadline do throw (IO.userError "invalid or expired query")
  let child ← IO.Process.spawn {
    cmd := nix.toString
    args := #["--extra-experimental-features", "nix-command", "--offline", "--store", store.store,
      "--option", "substituters", "", "path-info", "--json", "--json-format", "2", "--"] ++ paths
    stdin := .null, stdout := .piped, stderr := .null }
  let reader ← IO.asTask (readReply child.stdout) (prio := .dedicated)
  repeat
    let done := (← IO.getTaskState reader) == .finished
    if (← IO.monoMsNow) ≥ deadline || (done && reader.get.toOption.isNone) then
      child.kill
      discard child.wait
      throw (IO.userError "Nix query exceeded its budget")
    if done then
      if let some exit ← child.tryWait then
        if exit != 0 then throw (IO.userError "Nix path-info failed")
        let text ← IO.ofExcept reader.get
        return ← IO.ofExcept (decode dir paths text allowMissing)
    IO.sleep 5

-- Query only fresh direct references, at most 16 frontiers in total.
-- Even a very large graph cannot induce an unbounded recursive query.
private def closure (nix : System.FilePath) (source : Nix.Client) (dir : System.FilePath)
    (drvs : Array String) (deadline : Nat) : IO Table := do
  let mut seen := Std.TreeSet.ofArray drvs
  let mut todo := seen.toArray
  let mut table : Table := {}
  for _ in [:16] do
    let rows ← query nix source dir todo false deadline
    todo := #[]
    for (path, metadata) in rows do
      table := table.insert path metadata
      for ref in metadata.references do
        if !seen.contains ref then
          if seen.size ≥ maxPaths then throw (IO.userError "derivation closure too large")
          seen := seen.insert ref
          todo := todo.push ref
    if todo.isEmpty then return table
  throw (IO.userError "derivation closure too deep")

private def estimateChecked (nix : System.FilePath) (source target : Nix.Client)
    (dir : System.FilePath) (drvs : Array String) (valid : String → Bool)
    (accept : Table → Bool) : IO (Option Nat) := do
  try
    let deadline := (← IO.monoMsNow) + 2000
    unless dir.toString == "/nix/store" && !drvs.isEmpty && drvs.size ≤ maxPaths &&
        drvs.all (fun root => root.utf8ByteSize ≤ maxPathBytes && valid root) do return none
    let expected ← closure nix source dir drvs deadline
    unless accept expected do return none
    let rows := expected.toList
    let actual ← query nix target dir (rows.map Prod.fst).toArray true deadline
    unless actual.toList.all (fun (_, m) => m.references.all (actual.contains ·)) do return none
    let some bytes := missing actual rows | return none
    return if bytes < UInt64.size && (← IO.monoMsNow) < deadline then some bytes else none
  catch _ => return none

/-- Measure the union of the provisioned derivations' reference closures
under one query budget. Both the input array and the distinct closure
are bounded by 256. Distinct jobs can name the same derivation. The
caller binds all roots to the same source, target and logical store.
Interpreting the result as one snapshot requires stable registrations.
Queries may contact a cache but do not fetch or verify NAR contents.
Only explicit nulls in a complete local reply denote missing paths. -/
public def estimateGroup (nix : System.FilePath) (source target : Nix.Client)
    (dir : System.FilePath) (drvs : Array String) : IO (Option Nat) :=
  estimateChecked nix source target dir drvs (·.endsWith ".drv") (fun _ => true)

/-- Estimate only the reference closure of one independently pinned NAR.
Check the root identity in the source table before querying the destination.
A fully registered closure can still require archive reads for verification. -/
public def estimateArtifact (nix : System.FilePath) (source target : Nix.Client)
    (root : Artifact) : IO (Option Nat) :=
  estimateChecked nix source target "/nix/store" #[root.path] (fun _ => true)
    (fun rows => decide (resolve rows root.path = some root))

/-- Measure a single provisioned derivation under the same registration
and budget conditions as a group. -/
public def estimate (nix : System.FilePath) (source target : Nix.Client)
    (dir : System.FilePath) (drv : String) : IO (Option Nat) :=
  estimateGroup nix source target dir #[drv]

/-- Missing addresses and lengths for one root, in ascending path order.
The caller supplies a common absolute monotonic deadline and must coordinate
a stable observation across all reads. A successful empty array reports
fully matching registrations. No archive is fetched or verified. -/
public def missingRoot (nix : System.FilePath) (source target : Nix.Client)
    (dir : System.FilePath) (drv : String) (deadline : Nat) :
    IO (Option (Array (String × Nat))) := do
  try
    unless dir.toString == "/nix/store" && drv.utf8ByteSize ≤ maxPathBytes &&
        drv.endsWith ".drv" do return none
    let untilMs := min deadline ((← IO.monoMsNow) + 2000)
    let rows := (← closure nix source dir #[drv] untilMs).toList
    let actual ← query nix target dir (rows.map Prod.fst).toArray true untilMs
    unless actual.toList.all (fun (_, m) => m.references.all (actual.contains ·)) do return none
    let some bytes := missing actual rows | return none
    let absent := rows.filterMap fun (path, m) =>
      if actual.contains path then none else some (path, m.narSize)
    return if bytes < UInt64.size && (← IO.monoMsNow) < untilMs then some absent.toArray else none
  catch _ => return none

end Hydra.Store.DerivationFootprint
