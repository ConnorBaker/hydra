module

public import HydraEvaluationApi.Journal
public import HydraEvaluation.IetsGeometry
public import Lean.Data.Json
public import Mathlib.Data.Set.Basic
import Std.Data.HashSet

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

/-- At the last branch before the split, the worker sends only children
whose partition owner is this worker. At other branches an emitted inventory
enumerates every child. -/
public def Request.coversChild {g : Geometry} (r : Request g) (child : String) : Bool :=
  g.count == 1 || r.path.length + 1 != g.depth.toNat || g.owner (r.path ++ [child]) == r.chunk

-- Stop on the first invalid child, in collector order. Only force this
-- index when checking a journal or querying a branch, not at capture.
private def Request.addChild {g : Geometry} (r : Request g) (seen : Std.HashSet String)
    (child : String) : Except String (Std.HashSet String) :=
  let pair := seen.containsThenInsert child
  if pair.1 || !r.coversChild child then .error child else .ok pair.2

/-- A branch inventory interpreted at the request to which it replied. -/
public structure Frame (geometry : Geometry) where
  private mk ::
  /-- The matching outstanding branch query. -/
  request : Request geometry
  /-- The actual observed child names in the scope of this frame. -/
  children : Array String
  private index : Thunk (Except String (Std.HashSet String))
  private exactIndex : index.get = children.foldlM request.addChild {}

/-- First duplicate or out-of-slice child, if any. -/
public def Frame.invalidChild? {g : Geometry} (frame : Frame g) : Option String :=
  match frame.index.get with
  | .error child => some child
  | .ok _ => none

/-- Even a malformed standalone frame retains the original membership semantics. -/
public def Frame.hasChild {g : Geometry} (frame : Frame g) (child : String) : Bool :=
  match frame.index.get with
  | .ok children => children.contains child
  | .error _ => frame.children.contains child

private theorem Frame.hasChild_iff {g : Geometry} (frame : Frame g) (child : String) :
    frame.hasChild child = true ↔ child ∈ frame.children := by
  have mem (xs : List String) (seen found : Std.HashSet String)
      (ok : xs.foldlM frame.request.addChild seen = .ok found) :
      child ∈ found ↔ child ∈ seen ∨ child ∈ xs := by
    induction xs generalizing seen with
    | nil => cases ok; simp
    | cons x xs ih =>
      simp only [List.foldlM_cons, Request.addChild, Std.HashSet.containsThenInsert_snd] at ok
      split at ok
      · cases ok
      · rw [ih (seen.insert x) ok]
        simp only [Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
        rw [eq_comm (a := x), or_assoc, or_left_comm]
  unfold hasChild
  split
  · rename_i found eq
    rw [frame.exactIndex, ← Array.foldlM_toList] at eq
    simpa [← Std.HashSet.mem_iff_contains] using mem _ _ _ eq
  · simp

private structure BranchFrame where
  attrPath : List String
  attrs : Array String
  deriving FromJson

private structure CollectorHeader where
  kind : String
  version : Nat
  chunk : Nat
  chunks : Nat
  chunkDepth : Nat
  deriving FromJson

private def decodeBranch {geometry : Geometry} (request : Request geometry) (frame : Json) :
    Except String (Frame geometry) := do
  let obj ← frame.getObj?
  if obj.contains "error" || obj.contains "fatal" || obj.contains "drvPath" then
    throw "Iets response mixes a branch inventory with a job or diagnostic"
  let parsed : BranchFrame ← fromJson? frame
  unless parsed.attrPath == request.path do throw "Iets inventory answers a different branch"
  return ⟨request, parsed.attrs, ⟨fun _ => parsed.attrs.foldlM request.addChild {}⟩, rfl⟩

/-- Decode a private worker response under its outstanding branch command.
Job rows, diagnostics, and worker control responses supply no inventory. -/
public def decode {geometry : Geometry} (request : Request geometry) (producer : Producer) (line : String) :
    Except String (Option (Frame geometry)) := do
  unless producer == request.producer do throw "Iets inventory came from a different producer"
  if ["next", "ok", "restart", "nix-config"].contains line.trimAscii.toString then return none
  let frame ← Json.parse line
  if frame.getObj?.toOption.any (·.contains "attrs") then return some (← decodeBranch request frame)
  return none

/-- Decode the explicitly marked collector extension row. Its geometry must
match the attributed request, and ordinary rows supply no inventory. -/
public def decodeCollector {geometry : Geometry} (request : Request geometry) (producer : Producer) (line : String) :
    Except String (Option (Frame geometry)) := do
  unless producer == request.producer do throw "Iets inventory came from a different producer"
  let frame ← Json.parse line
  let .ok kind := frame.getObjValAs? String "kind" | return none
  unless kind == "branchInventory" do return none
  let header : CollectorHeader ← fromJson? frame
  unless header.version == 1 && header.chunk == request.chunk.val &&
      header.chunks == geometry.count && header.chunkDepth == geometry.depth.toNat do
    throw "Iets collector inventory version or partition disagrees with its binding"
  return some (← decodeBranch request frame)

private def includesSharedChildren {geometry : Geometry} (reported compared : Frame geometry) : Bool :=
  reported.children.all fun child =>
    !(reported.request.coversChild child && compared.request.coversChild child) || compared.hasChild child

/-- Compare child membership where both frames enumerate it. The caller
compares frames for the same branch of one accepted evaluation. -/
public def Frame.agrees {geometry : Geometry} (first second : Frame geometry) : Bool :=
  includesSharedChildren first second && includesSharedChildren second first

/-- An emitted inventory excludes descendants through an omitted in-slice
child. The branch itself and names outside its slice supply no such witness. -/
public def Frame.excludes {geometry : Geometry} (frame : Frame geometry) (target : List String) : Bool :=
  if frame.request.path.isPrefixOf target then
    match target.drop frame.request.path.length with
    | [] => false
    | child :: _ => frame.request.coversChild child && !frame.hasChild child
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
      frame.request.coversChild child = true ∧ child ∉ frame.children := by
  unfold excludes at excluded
  split at excluded
  · rename_i prefixCheck
    obtain ⟨rest, rfl⟩ := List.isPrefixOf_iff_prefix.mp prefixCheck
    cases rest with
    | nil => simp at excluded
    | cons child suffix =>
      simp only [List.drop_left, Bool.and_eq_true] at excluded
      exact ⟨child, suffix, rfl, excluded.1, by rw [← hasChild_iff]; simpa using excluded.2⟩
  · contradiction

/-- Agreement between the emitted slice and the actual child names in the
observed branch. A trusted, same-invocation Iets worker supplies this premise. -/
public def Frame.Represents {geometry : Geometry} (frame : Frame geometry) (actualChildren : Set String) : Prop :=
  ∀ child, frame.request.coversChild child = true → (child ∈ frame.children ↔ child ∈ actualChildren)

/-- A single worker owns every child, including at the configured split depth. -/
public theorem Frame.Represents.mem_iff {geometry : Geometry} {frame : Frame geometry}
    {actual : Set String} (faithful : frame.Represents actual) (one : geometry.count = 1)
    (child : String) : child ∈ frame.children ↔ child ∈ actual :=
  faithful child (by simp [Request.coversChild, one])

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

end Hydra.Evaluator.IetsInventory
