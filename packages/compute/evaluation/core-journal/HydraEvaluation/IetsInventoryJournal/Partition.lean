module

public import HydraEvaluation.IetsInventoryJournal.Reader
import all HydraEvaluation.IetsInventoryJournal.Reader
import all HydraEvaluation.IetsInventory
import HydraNixApi.Partition
import HydraFoundation.Distinct

/-! Check a static partition of complete mixed journals using their existing
segmented path indices. No coverage is recorded on a live parent. -/

namespace Hydra.Evaluator.IetsInventoryJournal

open ShardPlanner (Geometry)
open IetsInventory (Frame Producer)

variable {g : Geometry}

private def sliceAt (p : Projection g) (path : List String) (chunk : Fin g.count) : Bool :=
  (p.byPath.find? path).any fun entry => match entry.val.event with
    | .inventory frame => frame.request.path == path && frame.request.chunk == chunk
    | _ => false

-- Above and below the split one frame enumerates every child. At the
-- boundary each peer must explicitly enumerate its own slice, even if empty.
private def expanded (views : List (Projection g)) (frame : Frame g) : Bool :=
  (frame.request.path.length + 1 != g.depth.toNat ||
    views.all fun p => sliceAt p frame.request.path p.replay.invocation.chunk) &&
  frame.children.all fun child => seen views (frame.request.path ++ [child])

-- A terminal diagnostic stops descent just as a job does. Every observed
-- ancestor must permit the edge, even when the descendant's own journal
-- omitted the ancestor. Compare same-path inventories on overlapping slices.
private def compatible (p : Projection g) (row : Row g) : Bool :=
  (obstruction p.byPath row.event.path (peer := true)).isNone &&
    match p.byPath.find? row.event.path with
    | none => true
    | some prior => match prior.val.event, row.event with
      | .report _, _ => prior.val.producer == row.producer && prior.val.ordinal == row.ordinal
      | .inventory frame, .inventory other => frame.agrees other
      | .inventory _, .report _ => false

private def complete (views : List (Projection g)) : Bool :=
  seen views [] && views.all fun p => p.replay.rows.all fun row =>
    (views.all fun peer => compatible peer row) &&
    match row.event with
    | .report _ => true
    | .inventory frame => expanded views frame

/-- Check one separately attributed terminal journal per chunk in chunk order.
The caller pins the expected producers for a single immutable traversal.
A refusal leaves the individual projections and their finite answers intact. -/
public def partitionTree (expected : List Producer) (journals : List (Sealed g)) :
    Option (List (Projection g)) := do
  let views ← journals.mapM fun journal => journal.project.toOption
  if views.map (·.replay.invocation.chunk) == g.chunks.toList &&
      views.map (·.replay.invocation.producer) == expected &&
      expected.allDistinctBy (fun p => (p.authority, p.attempt)) &&
      complete views then some views else none

variable {views : List (Projection g)} {expected : List Producer} {journals : List (Sealed g)}

/-- The accepted family preserves the terminal journals and their order.
The checked roster distinguishes attempts under each logical authority. -/
public theorem partitionTree_roster (ok : partitionTree expected journals = some views) :
    views.map Projection.replay = journals ∧
    views.map (·.replay.invocation.chunk) = g.chunks.toList ∧
    views.map (·.replay.invocation.producer) = expected ∧
    (expected.map fun p => (p.authority, p.attempt)).Nodup := by
  simp [partitionTree, Option.bind_eq_some_iff, List.allDistinctBy_eq_true_iff_nodup] at ok
  obtain ⟨parsed, ⟨⟨chunks, producers⟩, distinct⟩, closed⟩ := ok
  refine ⟨?_, chunks, producers, distinct⟩
  clear chunks producers distinct closed
  induction journals generalizing views with
  | nil => simp at parsed; simp [← parsed]
  | cons journal rest ih =>
    cases h : journal.project with
    | error => simp [List.mapM_cons, h, Except.toOption] at parsed
    | ok p =>
      simp [List.mapM_cons, h, Except.toOption, Option.bind_eq_some_iff] at parsed
      obtain ⟨tail, good, rfl⟩ := parsed
      simp [Sealed.project_replay h, ih good]

private theorem complete.expanded {p : Projection g} {row : Row g} {frame : Frame g}
    (closed : complete views = true) (member : p ∈ views)
    (present : row ∈ p.replay.rows) (event : row.event = .inventory frame) :
    expanded views frame = true := by
  have rows := List.all_eq_true.mp (Bool.and_eq_true_iff.mp closed).2 p member
  have valid := (Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp rows _ present)).2
  simpa [event] using valid

-- A branch is either fully enumerated or we can select the peer that
-- owns the next edge. Its actual observation is cited in that peer's replay.
private theorem covering {p : Projection g} {row : Row g} {frame : Frame g}
    (roster : views.map (·.replay.invocation.chunk) = g.chunks.toList)
    (member : p ∈ views) (present : row ∈ p.replay.rows) (event : row.event = .inventory frame)
    (checked : expanded views frame = true) (child : String) :
    ∃ peer ∈ views, ∃ r ∈ peer.replay.rows, ∃ f,
      r.event = .inventory f ∧ f.request.path = frame.request.path ∧ f.request.coversChild child = true := by
  by_cases split : frame.request.path.length + 1 = g.depth.toNat
  · let owner := g.owner (frame.request.path ++ [child])
    have all := (Bool.and_eq_true_iff.mp checked).1
    simp only [split, bne_self_eq_false, Bool.false_or] at all
    have owns : owner ∈ views.map (·.replay.invocation.chunk) := by
      simp [roster, ShardPlanner.Geometry.chunks]
    obtain ⟨peer, included, assigned⟩ := List.mem_map.mp owns
    have found := List.all_eq_true.mp all peer included
    rw [assigned] at found
    obtain ⟨entry, _, slice⟩ := (Option.any_eq_true _ _).mp found
    cases eventAt : entry.val.event <;> simp [eventAt] at slice
    exact ⟨peer, included, entry.val, entry.property, _, eventAt, slice.1, by
      simp [IetsInventory.Request.coversChild, slice.1, slice.2, owner]⟩
  · exact ⟨p, member, row, present, frame, event, rfl, by simp [IetsInventory.Request.coversChild, split]⟩

/-- Every named report of a common traversal occurs in a checked journal,
and every answer in those journals is a report of that traversal. The
premises concern cited rows and the shape of the traversal. They do not
assume that an expected report was emitted. A diagnostic is a report,
and its descendants acquire no job membership evidence from this result. -/
public theorem partitionTree_sound (ok : partitionTree expected journals = some views)
    (actual : List String → Option (Except Iets.Diagnostic Iets.Job))
    (children : List String → Set String)
    (report : ∀ journal ∈ journals, ∀ row observed, journal.Cites row →
      row.event = .report observed → actual observed.name = some observed.result)
    (inventory : ∀ journal ∈ journals, ∀ row frame, journal.Cites row →
      row.event = .inventory frame → actual frame.request.path = none ∧
        frame.Represents (children frame.request.path))
    (leaf : ∀ path result, actual path = some result → ∀ child suffix,
      actual (path ++ child :: suffix) = none)
    (edge : ∀ path child suffix result, actual (path ++ child :: suffix) = some result →
      child ∈ children path) (name : List String) (result : Except Iets.Diagnostic Iets.Job) :
    (∃ p ∈ views, p.answer name = some result) ↔ actual name = some result := by
  have roster := (partitionTree_roster ok).2.1
  have retained : ∀ p ∈ views, p.replay ∈ journals := by
    rw [← (partitionTree_roster ok).1]
    exact fun _ h => List.mem_map_of_mem h
  simp [partitionTree, Option.bind_eq_some_iff, List.allDistinctBy_eq_true_iff_nodup] at ok
  have closed := ok.2.2
  refine projections_sound actual children (Bool.and_eq_true_iff.mp closed).1
    (fun p member => report _ (retained p member))
    (fun p member r f cited event => (inventory _ (retained p member) r f cited event).1)
    leaf edge ?_ name result
  intro p member r present frame event child listed
  obtain ⟨q, incl, row, observed, f, observedFrame, same, covers⟩ :=
    covering roster member present event (complete.expanded closed member present event) child
  have valid := (inventory _ (retained q incl) _ _ (Sealed.cites_of_mem observed) observedFrame).2
  have actualChild := (valid child covers).mpr (by rw [same]; exact listed)
  have checked := complete.expanded closed incl observed observedFrame
  rw [← same]
  exact Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp checked).2 child actualChild

end Hydra.Evaluator.IetsInventoryJournal
