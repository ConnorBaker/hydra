module

public import HydraWeb.Jobsets.Publication
public import HydraWeb.Jobsets.PublicationPaths
import HydraDelivery.PublicationDispatch

/-! Joint publication reads for the reserved SQLite gateway. The trigger
registry supplies the attempt's original selections and the immutable
report-to-request association. The completion ledger supplies the winner.
Only the receiving registry can attest to current retention. -/

namespace Hydra.Web.Jobsets

open Hydra.Jobset Hydra.Evaluator

/-- Historical completion and any local activity determine build status
independently of current availability. -/
public def directStatus (history : Hydra.Completion.Observation) (active : Bool) : Status :=
  match history with
  | .terminal .succeeded => .succeeded
  | .terminal .failed => .failed
  | .terminal .cancelled => .cancelled
  | _ => if active then .running else .pending

namespace Publication

open Hydra.Completion Hydra.Controller Hydra.Store

/-- One selection recovered from the attempt's registration. Local evidence
can rule out a path but cannot replace the destination observation. -/
public structure Request where
  key : Key
  work : PublicationDispatch.Description
  outputs : Array (String × Option String)
  active : Bool := false
  cached : Option (Except String Realized) := none

public abbrev EvidencedPool := SharedRealization.Pool
  (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray)

private def Request.selection (request : Request) : Selection :=
  ⟨request.work.name, request.work.output⟩

private def Request.history (request : Request) (destination : String)
    (status : Observation) : Build :=
  let publication := match status with
    | .terminal .succeeded => some (⟨destination, false,
        some "Cannot confirm retention of all selected outputs"⟩ : Hydra.Jobset.Publication)
    | _ => none
  { selection := request.selection, status := directStatus status request.active
    derivationPath := request.work.derivationPath, publication
    worker := (request.cached.bind Except.toOption).bind (·.worker)
    message := request.cached.bind fun value => match value with
      | .error cause => some cause
      | .ok _ => none }

-- Keep one citation for each segmented job name. Require agreement with
-- every request, including its ordinal, origin and any literal restriction.
private def consistent (requests : Array Request) : Bool := Id.run do
  let mut jobs : Std.HashMap (List String) Request := {}
  let mut selections : Std.HashSet (List String × String) := {}
  for r in requests do
    let key := (r.work.name, r.work.output)
    if selections.contains key then return false
    selections := selections.insert key
    unless r.outputs.filter (·.1 == r.work.output) == #[(r.work.output, r.work.reportedPath)] do
      return false
    match jobs[r.work.name]? with
    | none => jobs := jobs.insert r.work.name r
    | some other =>
      unless r.work.origin == other.work.origin && r.work.ordinal == other.work.ordinal &&
          r.work.derivationPath == other.work.derivationPath && r.outputs == other.outputs do
        return false
  return true

private def matchesCapture (requests : Array Request) (roots : Array PublicationEvidence.Artifact)
    (builds : Array Build) : Bool :=
  let paths := Std.HashMap.ofArray ((requests.zip roots).map fun (r, root) =>
    ((r.work.name, r.work.output), root.path))
  let jobs := Std.HashMap.ofArray (requests.map fun r =>
    (r.work.name, (⟨r.work.derivationPath, r.outputs⟩ : Iets.Job)))
  jobs.toArray.all fun (name, job) =>
    PublicationReads.matchesBundle name job (fun output => paths[(name, output)]?) builds

/-- The names are bound by the winning grants, in the same order as the
retention handles and the capture roots. This destination mapping does not
establish that one Nix build at the origin produced all the outputs. -/
public def display (destination : String) (requests : Array Request) (history : Array Build)
    (receipt : PublicationEvidence.Receipt) : Option (Array Build) :=
  let builds := Array.zipWith (fun build root => { build with
    outputPath := some root.path
    publication := some ⟨destination, true, none⟩ }) history receipt.roots
  if receipt.roots.size = requests.size ∧ history.size = requests.size ∧
      receipt.scope.destination = destination ∧ consistent requests = true ∧
      ((requests.zip builds).all fun (request, build) =>
        request.selection == build.selection && build.status == .succeeded &&
          (request.cached.bind Except.toOption).all (fun r => some r.path == build.outputPath)) = true ∧
      matchesCapture requests receipt.roots builds = true then some builds
  else none

/-- A successful projection neither drops nor reorders roots. Every row
keeps its original decision and selection and displays exactly its own
receiving path and destination. Equal paths do not collapse two rows. -/
public theorem display_supported {destination requests history receipt builds}
    (shown : display destination requests history receipt = some builds) :
    receipt.scope.destination = destination ∧
    builds.size = history.size ∧ builds.size = receipt.roots.size ∧
      ∀ (i : Nat) (h : i < builds.size) (j : i < history.size) (k : i < receipt.roots.size),
        builds[i] = { history[i] with
          outputPath := some receipt.roots[i].path
          publication := some ⟨destination, true, none⟩ } := by
  dsimp only [display] at shown
  split at shown
  · rename_i checked
    cases shown
    obtain ⟨roots, rows, same, _⟩ := checked
    refine ⟨same, by simp [rows, roots], by simp [rows, roots], ?_⟩
    intro i h j k
    rw [Array.getElem_zipWith]
  · contradiction

/-- Check every reported path against one mapping for each segmented job
name, including overlaps on outputs that were not selected for transfer. -/
public def compatiblePaths (paths : Array ((List String × String) × String)) : Bool :=
  let all := Std.HashMap.ofArray paths
  paths.all fun (name, path) => all[name]? == some path

/-- Two observations in a compatible family agree wherever both give
a path. Agreement alone cannot establish one physical realization. -/
public theorem compatiblePaths_agree {paths : Array ((List String × String) × String)}
    (compatible : compatiblePaths paths = true) {name first second}
    (left : (name, first) ∈ paths) (right : (name, second) ∈ paths) :
    first = second := by
  unfold compatiblePaths at compatible
  rw [← Array.all_toList, List.all_eq_true] at compatible
  have a := eq_of_beq (compatible (name, first) (by simpa using left))
  have b := eq_of_beq (compatible (name, second) (by simpa using right))
  exact Option.some.inj (a.symm.trans b)

private def Destination.captureWinners (destination : Destination) (pool : EvidencedPool)
    (rows : Array (Request × Evidenced.Observation ByteArray)) :
    IO (Option PublicationEvidence.Receipt) := do
  let mut references := #[]
  let mut grants := #[]
  for (request, status) in rows do
    let .terminal (.succeeded reference) := status | return none
    let some winner ← pool.terminalDispatch request.key request.work.encode | return none
    unless request.work.matches winner.descriptor do return none
    references := references.push (request.key, reference)
    grants := grants.push (request, winner)
  let some (capture, origins) ← destination.captureSelectedOrigins references | return none
  unless grants.size == capture.roots.size && grants.size == origins.size do return none
  let mut paths := #[]
  for (request, winner) in grants, root in capture.roots, origin in origins do
    -- A legacy binding still contributes its selected receiving path.
    let name := request.work.name
    paths := paths.push ((name, request.work.output), root.path)
    if let some source := origin then
      unless source.supports request.key winner request.work.output root do return none
      for (output, path) in source.outputs do
        paths := paths.push ((name, output), path)
  return if compatiblePaths paths then some capture else none

/-- Read the historical decision of each registered request. Only disclose
paths when the entire original inventory has winning grants for those reports
and a joint receiving observation. Every available build report must agree
with its winning dispatch, selected artifact and overlapping paths. Legacy
bindings provide destination evidence only. A failed read cannot change
historical success. This requires an immutable registration and completion
history in one protected SQLite authority. In particular, the caller must
supply the registered key for this attempt. The same descriptor can be
issued to another invocation. -/
public def Destination.readSelected (destination : Destination) (pool : EvidencedPool)
    (selections : Array Selection) (requests : Array Request) : IO (Array Build) := do
  let rows ← requests.mapM fun request => do return (request, ← pool.read request.key)
  let history := rows.map fun (request, status) => request.history destination.name status.status
  unless exactSelections selections history do return history
  let .ok (some receipt) ← (destination.captureWinners pool rows).toBaseIO | return history
  return (display destination.name requests history receipt).getD history

end Publication

end Hydra.Web.Jobsets
