module

public import HydraEvaluation.IetsInventoryJournal.Reader
import all HydraEvaluation.IetsInventoryJournal.Reader
import all HydraEvaluation.IetsInventory
import all HydraNixReportApi.Partition

/-! Check a static partition of complete mixed journals using their existing
segmented path indices. No coverage is recorded on a live parent. -/

namespace Hydra.Evaluator.IetsInventoryJournal

open ShardPlanner (Geometry)
open IetsInventory (Frame Producer)

variable {g : Geometry}

private def seen (views : List (Projection g)) (path : List String) : Bool :=
  views.any fun p => p.indexed path

private def sliceAt (p : Projection g) (path : List String) (chunk : Fin g.count) : Bool :=
  match p.byPath[path]? with
  | some entry => match entry.val.event with
    | .inventory frame => frame.request.path == path && frame.request.chunk == chunk
    | _ => false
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
  (List.range (row.event.path.length + 1)).all fun n =>
    let path := row.event.path.take n
    match p.byPath[path]? with
    | none => true
    | some entry => match entry.val.event with
      | .report _ => entry.val.producer == row.producer && entry.val.ordinal == row.ordinal
      | .inventory frame =>
        match row.event with
        | .report report => frame.compatibleWithJob report.name
        | .inventory other =>
          if path == other.request.path then frame.agrees other
          else !frame.excludes other.request.path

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
      decide (expected.map fun p => (p.authority, p.attempt)).Nodup &&
      complete views then some views else none

variable {views : List (Projection g)} {expected : List Producer} {journals : List (Sealed g)}

/-- The accepted family preserves the terminal journals and their order.
The checked roster distinguishes attempts under each logical authority. -/
public theorem partitionTree_roster (ok : partitionTree expected journals = some views) :
    views.map Projection.replay = journals ∧
    views.map (·.replay.invocation.chunk) = g.chunks.toList ∧
    views.map (·.replay.invocation.producer) = expected ∧
    (expected.map fun p => (p.authority, p.attempt)).Nodup := by
  simp [partitionTree, Option.bind_eq_some_iff] at ok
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
      r.event = .inventory f ∧ f.request.path = frame.request.path ∧ f.coversChild child = true := by
  by_cases split : frame.request.path.length + 1 = g.depth.toNat
  · let owner := g.owner (frame.request.path ++ [child])
    have all := (Bool.and_eq_true_iff.mp checked).1
    simp only [split, bne_self_eq_false, Bool.false_or] at all
    have owns : owner ∈ views.map (·.replay.invocation.chunk) := by
      simp [roster, ShardPlanner.Geometry.chunks]
    obtain ⟨peer, included, assigned⟩ := List.mem_map.mp owns
    have found := List.all_eq_true.mp all peer included
    rw [assigned] at found
    unfold sliceAt at found
    split at found
    · rename_i entry _
      split at found
      · rename_i f eventAt
        simp only [Bool.and_eq_true, beq_iff_eq] at found
        refine ⟨peer, included, entry.val, entry.property, f, eventAt, found.1, ?_⟩
        simp [Frame.coversChild, found.1, found.2, owner]
      · contradiction
    · contradiction
  · exact ⟨p, member, row, present, frame, event, rfl, by simp [Frame.coversChild, split]⟩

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
  simp [partitionTree, Option.bind_eq_some_iff] at ok
  have closed := ok.2.2
  constructor
  · rintro ⟨p, member, answer⟩
    obtain ⟨row, hit, event⟩ := Projection.answer_row answer
    exact report _ (retained p member) _ _ (Projection.report_cited hit) event
  · have step : ∀ path, seen views path = true →
        (actual path = some result → ∃ p ∈ views, p.answer path = some result) ∧
        ∀ child suffix, actual (path ++ child :: suffix) = some result →
          seen views (path ++ [child]) = true := by
      intro path observed
      obtain ⟨p, member, indexed⟩ := List.any_eq_true.mp observed
      unfold Projection.indexed at indexed
      cases hit : p.byPath[path]? with
      | none => simp [hit] at indexed
      | some entry =>
        have cited := Sealed.cites_of_mem entry.property
        cases event : entry.val.event with
        | report value =>
          simp [hit, event, Event.path] at indexed
          subst path
          have eq := report _ (retained p member) _ _ cited event
          constructor
          · intro wanted
            simp [eq] at wanted
            exact ⟨p, member, by simp [Projection.answer, Projection.reportAt, hit, event, wanted]⟩
          · intro child suffix wanted
            rw [leaf _ _ eq] at wanted
            contradiction
        | inventory frame =>
          simp [hit, event, Event.path] at indexed
          subst path
          constructor
          · simp [(inventory _ (retained p member) _ _ cited event).1]
          · intro child suffix wanted
            obtain ⟨q, incl, row, present, f, observedFrame, same, covers⟩ :=
              covering roster member entry.property event
                (complete.expanded closed member entry.property event) child
            have valid := (inventory _ (retained q incl) _ _
              (Sealed.cites_of_mem present) observedFrame).2
            have listed := (valid child covers).mpr (by rw [same]; exact edge _ _ _ _ wanted)
            have checked := complete.expanded closed incl present observedFrame
            rw [← same]
            exact Array.all_eq_true_iff_forall_mem.mp
              (Bool.and_eq_true_iff.mp checked).2 child listed
    have walk : ∀ path suffix, seen views path = true →
        actual (path ++ suffix) = some result →
        ∃ p ∈ views, p.answer (path ++ suffix) = some result := by
      intro path suffix observed wanted
      induction suffix generalizing path with
      | nil => simpa using (step path observed).1 (by simpa using wanted)
      | cons child suffix ih =>
        have next := (step path observed).2 child suffix wanted
        rw [List.append_cons] at wanted ⊢
        exact ih _ next wanted
    intro wanted
    simpa using walk [] name (Bool.and_eq_true_iff.mp closed).1 (by simpa using wanted)

end Hydra.Evaluator.IetsInventoryJournal
