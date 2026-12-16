module

public import HydraEvaluationApi.Journal
public import HydraEvaluation.IetsGeometry
public import Lean.Data.Json
public import Mathlib.Data.Set.Basic

/-!
# Structural observations from a pinned Iets worker

The collector's public stream carries jobs and diagnostics. Its private worker
channel also carries the child names at an inspected branch. At the partition
boundary this inventory describes only the assigned slice. A caller retains the
actual worker's identity and matches each observation against its outstanding
command. Authenticating the worker and binding its exact profile happen at that
channel. This module checks and interprets the resulting branch observation.
-/

namespace Hydra.Evaluator.IetsInventory

open Lean
open ShardPlanner (Geometry)

/-- The exact attributed worker invocation and its effective input binding. -/
public structure Producer where
  /-- The trusted namespace serving this worker attempt. -/
  authority : String
  /-- The worker run under that authority. -/
  attempt : Journal.Attempt
  /-- The exact immutable evaluator configuration and input binding. -/
  binding : ByteArray
  deriving DecidableEq

/-- The branch the caller requested on a trusted worker executing the
indicated partition of this producer. -/
public structure Request (geometry : Geometry) where
  /-- The worker that received this command. -/
  producer : Producer
  /-- The chunk configured for that worker. -/
  chunk : Fin geometry.count
  /-- The queried branch, expressed as separate attribute names. -/
  path : List String

/-- A branch inventory interpreted at the request to which it replied. -/
public structure Frame (geometry : Geometry) where
  private mk ::
  /-- The matching outstanding branch query. -/
  request : Request geometry
  /-- The actual observed child names in the scope of this frame. -/
  children : Array String

private def decodeBranch {geometry : Geometry} (request : Request geometry) (frame : Json) :
    Except String (Frame geometry) := do
  if (frame.getObjVal? "error").isOk || (frame.getObjVal? "fatal").isOk ||
      (frame.getObjVal? "drvPath").isOk then
    throw "Iets response mixes a branch inventory with a job or diagnostic"
  let path ← frame.getObjValAs? (List String) "attrPath"
  unless path == request.path do throw "Iets inventory answers a different branch"
  let children ← frame.getObjValAs? (Array String) "attrs"
  return ⟨request, children⟩

/-- Decode a private worker response under its outstanding branch command.
Job rows, diagnostics, and worker control responses supply no inventory. -/
public def decode {geometry : Geometry} (request : Request geometry) (producer : Producer) (line : String) :
    Except String (Option (Frame geometry)) := do
  unless producer == request.producer do throw "Iets inventory came from a different producer"
  if ["next", "ok", "restart", "nix-config"].contains line.trimAscii.toString then return none
  let frame ← Json.parse line
  if (frame.getObjVal? "attrs").isOk then return some (← decodeBranch request frame)
  return none

/-- Decode the explicitly marked collector extension row. Its geometry must
match the attributed request, and ordinary rows supply no inventory. -/
public def decodeCollector {geometry : Geometry} (request : Request geometry) (producer : Producer) (line : String) :
    Except String (Option (Frame geometry)) := do
  unless producer == request.producer do throw "Iets inventory came from a different producer"
  let frame ← Json.parse line
  let .ok kind := frame.getObjValAs? String "kind" | return none
  unless kind == "branchInventory" do return none
  let version ← frame.getObjValAs? Nat "version"
  let chunk ← frame.getObjValAs? Nat "chunk"
  let chunks ← frame.getObjValAs? Nat "chunks"
  let depth ← frame.getObjValAs? Nat "chunkDepth"
  unless version == 1 && chunk == request.chunk.val && chunks == geometry.count && depth == geometry.depth.toNat do
    throw "Iets collector inventory version or partition disagrees with its binding"
  return some (← decodeBranch request frame)

/-- At the last branch before the split, the worker sends only children
whose partition owner is this worker. At other branches an emitted inventory
enumerates every child. -/
public def Frame.coversChild {geometry : Geometry} (frame : Frame geometry) (child : String) : Bool :=
  geometry.count == 1 || frame.request.path.length + 1 != geometry.depth.toNat ||
    geometry.owner (frame.request.path ++ [child]) == frame.request.chunk

private def includesSharedChildren {geometry : Geometry} (reported compared : Frame geometry) : Bool :=
  reported.children.all fun child =>
    !(reported.coversChild child && compared.coversChild child) || compared.children.contains child

private theorem includesSharedChildren_iff {geometry : Geometry} (reported compared : Frame geometry) :
    includesSharedChildren reported compared = true ↔
      ∀ child ∈ reported.children, reported.coversChild child = true ∧ compared.coversChild child = true →
        child ∈ compared.children := by
  rw [includesSharedChildren, Array.all_eq_true_iff_forall_mem]
  constructor
  · intro checked child present covered
    simpa [covered.1, covered.2, Array.contains_iff_mem] using checked child present
  · intro checked child present
    by_cases own : reported.coversChild child = true
    · by_cases other : compared.coversChild child = true
      · simpa [own, other] using checked child present ⟨own, other⟩
      · simp [own, Bool.eq_false_iff.mpr other]
    · simp [Bool.eq_false_iff.mpr own]

/-- Compare child membership where both frames enumerate it. The caller
compares frames for the same branch of one accepted evaluation. -/
public def Frame.agrees {geometry : Geometry} (first second : Frame geometry) : Bool :=
  includesSharedChildren first second && includesSharedChildren second first

/-- The finite comparison is exactly equality on the common enumerated scope. -/
public theorem Frame.agrees_iff_eqOn {geometry : Geometry} (first second : Frame geometry) :
    first.agrees second = true ↔
      Set.EqOn first.children.contains second.children.contains
        {child | first.coversChild child = true ∧ second.coversChild child = true} := by
  rw [agrees, Bool.and_eq_true_iff, includesSharedChildren_iff, includesSharedChildren_iff]
  constructor
  · intro compared child scope
    apply Bool.eq_iff_iff.mpr
    rw [Array.contains_iff_mem, Array.contains_iff_mem]
    exact ⟨fun present => compared.1 child present scope,
      fun present => compared.2 child present ⟨scope.2, scope.1⟩⟩
  · intro same
    constructor
    · intro child present scope
      exact Array.contains_iff_mem.mp ((Bool.eq_iff_iff.mp (same (x := child) scope)).mp
        (Array.contains_iff_mem.mpr present))
    · intro child present scope
      exact Array.contains_iff_mem.mp ((Bool.eq_iff_iff.mp (same (x := child) ⟨scope.2, scope.1⟩)).mpr
        (Array.contains_iff_mem.mpr present))

/-- An emitted inventory excludes descendants through an omitted in-slice
child. The branch itself and names outside its slice supply no such witness. -/
public def Frame.excludes {geometry : Geometry} (frame : Frame geometry) (target : List String) : Bool :=
  if frame.request.path.isPrefixOf target then
    match target.drop frame.request.path.length with
    | [] => false
    | child :: _ => frame.coversChild child && !frame.children.contains child
  else false

/-- The requested descendants justified by this structural observation. -/
public def Frame.coverage {geometry : Geometry} (frame : Frame geometry) : Set (List String) :=
  {target | frame.excludes target = true}

/-- The executable exclusion check decides membership in this local scope. -/
public theorem Frame.mem_coverage_iff {geometry : Geometry} (frame : Frame geometry) (target : List String) :
    target ∈ frame.coverage ↔ frame.excludes target = true := by
  simp [coverage]

/-- An exclusion exposes the exact covered omitted child, with the original
segmented path preserved. -/
public theorem Frame.excludes_elim {geometry : Geometry} (frame : Frame geometry) (target : List String)
    (excluded : frame.excludes target = true) :
    ∃ child suffix, target = frame.request.path ++ (child :: suffix) ∧
      frame.coversChild child = true ∧ child ∉ frame.children := by
  unfold excludes at excluded
  split at excluded
  · rename_i prefixCheck
    have pathPrefix : frame.request.path <+: target := List.isPrefixOf_iff_prefix.mp prefixCheck
    have joined : frame.request.path ++ target.drop frame.request.path.length = target := calc
      _ = target.take frame.request.path.length ++ target.drop frame.request.path.length :=
        congrArg (· ++ target.drop frame.request.path.length) (List.prefix_iff_eq_take.mp pathPrefix)
      _ = target := List.take_append_drop _ _
    cases suffix : target.drop frame.request.path.length with
    | nil => simp [suffix] at excluded
    | cons child rest =>
      rw [suffix] at excluded joined
      have checked := Bool.and_eq_true_iff.mp excluded
      exact ⟨child, rest, joined.symm, checked.1, by simpa using checked.2⟩
  · contradiction

/-- Agreement between the emitted slice and the actual child names in the
observed branch. A trusted, same-invocation Iets worker supplies this premise. -/
public def Frame.Represents {geometry : Geometry} (frame : Frame geometry) (actualChildren : Set String) : Prop :=
  ∀ child, frame.coversChild child = true → (child ∈ frame.children ↔ child ∈ actualChildren)

/-- A single worker owns every child, including at the configured split depth. -/
public theorem Frame.Represents.mem_iff {geometry : Geometry} {frame : Frame geometry}
    {actual : Set String} (faithful : frame.Represents actual) (one : geometry.count = 1)
    (child : String) : child ∈ frame.children ↔ child ∈ actual :=
  faithful child (by simp [Frame.coversChild, one])

/-- Structural coverage entails a genuinely missing segment under the
enumerated branch. In particular a job below the queried path would
contradict its required first edge at this branch. -/
public theorem Frame.coverage_sound {geometry : Geometry} (frame : Frame geometry) {actualChildren : Set String}
    (represents : frame.Represents actualChildren) {target : List String}
    (covered : target ∈ frame.coverage) :
    ∃ child suffix, target = frame.request.path ++ (child :: suffix) ∧ child ∉ actualChildren := by
  obtain ⟨child, suffix, path, inSlice, missing⟩ := frame.excludes_elim target covered
  exact ⟨child, suffix, path, fun existsChild => missing ((represents child inSlice).mpr existsChild)⟩

/-- A branch inventory agrees with a positive leaf when the collector can
inspect this branch without descending through the leaf or omitting an edge
to it. The reports being compared must refer to the same effective input. -/
public def Frame.compatibleWithJob {geometry : Geometry} (frame : Frame geometry)
    (job : List String) : Bool :=
  !job.isPrefixOf frame.request.path && !frame.excludes job

/-- The check compares the segmented leaf path and the frame's covered slice. -/
public theorem Frame.compatibleWithJob_iff {geometry : Geometry} (frame : Frame geometry)
    (job : List String) : frame.compatibleWithJob job = true ↔
    ¬job <+: frame.request.path ∧ job ∉ frame.coverage := by
  simp only [compatibleWithJob, coverage, Set.mem_ofPred_eq, Bool.and_eq_true_iff,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.isPrefixOf_iff_prefix]

/-- Frame and job observations of the same tree must agree. A job stops
traversal, and every edge to a job exists in that tree. -/
public theorem Frame.compatibleWithJob_of_tree {geometry : Geometry} (frame : Frame geometry)
    {actualChildren : Set String} (represents : frame.Represents actualChildren) (job : List String)
    (stops : ¬job <+: frame.request.path)
    (edges : ∀ child suffix, job = frame.request.path ++ (child :: suffix) → child ∈ actualChildren) :
    frame.compatibleWithJob job = true := by
  refine (frame.compatibleWithJob_iff job).mpr ⟨stops, fun excluded => ?_⟩
  obtain ⟨child, suffix, path, missing⟩ := frame.coverage_sound represents excluded
  exact missing (edges child suffix path)

end Hydra.Evaluator.IetsInventory
