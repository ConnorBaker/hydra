module

public import HydraAdmission.LiveAdmission
public import HydraQueue.DurableQueue.Cursor
public import HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraQueue.DurableQueue.RequestRange
public import Lean.Data.Json
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.DurableQueue

open Lean (FromJson Json ToJson fromJson? toJson)

local notation "Work" => LiveAdmission.Work UInt64 UInt64 String

/-- Persisted registration scan over sorted scopes and one realization source. -/
public structure PagePosition where
  /-- Index of the next source, including sources with no rows. -/
  nextSource : Nat
  /-- Last considered request per source. Zero begins a scan. -/
  after : Array UInt64
  /-- Legacy cursors retain every anchor but have no cuts yet. Zero means
  that a source has not started a round or had no rows at its last turn. -/
  through : Option (Array UInt64)
  deriving FromJson, ToJson

/-- Read a new upper key only for an uninitialized or completed round. -/
@[expose] public def freshCut (previous retained : UInt64) : Bool :=
  retained == 0 || previous == retained

/-- Exclusive lower key and inclusive upper key. A legacy anchor
finishes any remaining suffix before wrapping. -/
@[expose] public def registrationBounds (previous retained latest : UInt64) : UInt64 × UInt64 :=
  let cut := if freshCut previous retained then latest else retained
  (if previous == retained || previous == cut then 0 else previous, cut)

/-- Keep other sources' cuts when opening a page at the selected source. -/
@[expose] public def PagePosition.openAt (p : PagePosition) (cuts : Array UInt64) (cut : UInt64) :
    PagePosition :=
  { p with through := some (cuts.set! p.nextSource cut) }

/-- Marker submitted for comparison after considering a page. -/
@[expose] public def PagePosition.advance (p : PagePosition) (last : UInt64) : PagePosition :=
  { p with nextSource := (p.nextSource + 1) % p.after.size
           after := p.after.set! p.nextSource last }

/-- One source in the fixed roster. The registry supplies strictly ordered
pages from a single protected append-only history. -/
public structure RegistrationSource where
  /-- Greatest committed request at this source, if any. -/
  latest : IO (Option UInt64)
  /-- Project work strictly after the anchor, through the inclusive cut. -/
  readPage : (after through : UInt64) → IO (Array Work)

/-- Work observed for a single source turn and its uncommitted cut. -/
public structure RegistrationPage where
  /-- The original revision check. -/
  cursor : WindowCursor
  /-- Updated cuts before consideration. -/
  position : PagePosition
  /-- This source’s placements, in registration order. -/
  work : Array Work

/-- Reuse the unfinished cut or capture a high-water mark once when
opening a round. A reported zero cannot stand in for an empty source. -/
public def RegistrationSource.turn (source : RegistrationSource) (previous retained : UInt64) :
    IO (UInt64 × Array Work) := do
  let latest ← if freshCut previous retained then
      let latest ← source.latest
      if latest == some 0 then throw (IO.userError "registration zero is reserved for the initial anchor")
      pure (latest.getD 0)
    else pure 0
  let (after, cut) := registrationBounds previous retained latest
  if previous > cut then throw (IO.userError "registration history behind retained cursor")
  let work ← if cut == 0 then pure #[] else source.readPage after cut
  if work.isEmpty && after < cut then throw (IO.userError "missing retained registration suffix")
  return (cut, work)

/-- An unfinished turn reads the exact saved suffix, with no fresh
high-water observation. An absent suffix cannot silently wrap. -/
public theorem RegistrationSource.retained {source : RegistrationSource} {previous retained cut work u v}
    (keep : freshCut previous retained = false)
    (ok : source.turn previous retained u = .ok (cut, work) v) :
    cut = retained ∧ source.readPage previous retained u = .ok work v ∧ work.isEmpty = false := by
  have h := keep
  simp [freshCut] at h
  unfold turn at ok
  simp only [keep, Bool.false_eq_true, ↓reduceIte] at ok
  obtain ⟨_, _, init, ok⟩ := EST.bind_ok.mp ok
  cases init
  simp [registrationBounds, keep, h.1, h.2] at ok
  split at ok
  · contradiction
  obtain ⟨_, _, read, ok⟩ := EST.bind_ok.mp ok
  split at ok
  · contradiction
  cases ok
  exact ⟨rfl, read, by grind⟩

/-- A new turn reads the source's high-water mark before the page.
Legacy anchors still use the original scheduler bounds. -/
public theorem RegistrationSource.fresh {source : RegistrationSource} {previous retained cut work u v}
    (refresh : freshCut previous retained = true)
    (ok : source.turn previous retained u = .ok (cut, work) v) :
    ∃ high a, source.latest u = .ok high a ∧ high ≠ some 0 ∧ cut = high.getD 0 ∧
      (if cut == 0 then pure #[] else
        source.readPage (registrationBounds previous retained cut).1 cut) a = .ok work v := by
  unfold turn at ok
  simp only [refresh, ↓reduceIte] at ok
  obtain ⟨high, a, latest, ok⟩ := EST.bind_ok.mp ok
  split at ok
  · contradiction
  rename_i positive
  obtain ⟨_, _, returned, ok⟩ := EST.bind_ok.mp ok
  cases returned
  simp only [registrationBounds, refresh, ↓reduceIte] at ok
  split at ok
  · contradiction
  generalize anchor : (if (previous == retained || previous == high.getD 0) = true then 0 else previous) = low at ok
  split at ok <;> rename_i branch
  all_goals
    obtain ⟨_, _, read, ok⟩ := EST.bind_ok.mp ok
    split at ok
    · contradiction
    cases ok
    refine ⟨high, a, latest, by simpa using positive, rfl, ?_⟩
    simp_all only [registrationBounds, Bool.false_eq_true, ↓reduceIte]

/-- Capture one bounded turn at this observed revision. Only the planner
completion callback can advance this position after consideration. -/
public def registrationPage (observe : IO WindowCursor)
    (sources : Array RegistrationSource) : IO RegistrationPage := do
  let cursor ← observe
  let position ← match cursor.after with
    | none => pure (⟨0, Array.replicate sources.size 0, none⟩ : PagePosition)
    | some encoded => IO.ofExcept (Json.parse encoded >>= fromJson?)
  let cuts := position.through.getD (Array.replicate sources.size 0)
  let i := position.nextSource
  unless position.after.size == sources.size && cuts.size == sources.size && i < sources.size do
    throw (IO.userError "invalid retained registration scan position")
  let some source := sources[i]? | throw (IO.userError "missing registration source")
  let previous := position.after[i]!
  -- Anchor the round once, then let only consideration advance the cursor.
  -- On upgrade, finish any suffix above the old anchor before wrapping.
  let retained := cuts[i]!
  let (cut, work) ← source.turn previous retained
  return ⟨cursor, position.openAt cuts cut, work⟩

/-- The registry ports required for bounded admission. Each callback reads
one protected snapshot. Different sources need no common transaction. -/
public structure RegistrationReader where
  /-- Greatest invocation in the requested evaluation scope. -/
  latestInvocation : ByteArray → IO (Option UInt64)
  /-- Original trigger and run pairs in ascending invocation order. -/
  evaluationPage : ByteArray → UInt64 → UInt64 → Nat →
    IO (Array (ByteArray × JobsetRunRegistry.Run ByteArray ByteArray))
  /-- Greatest dedicated realization request. -/
  lastRequest : IO (Option UInt64)
  /-- Original selected intents and keys in ascending request order. -/
  realizationPage : UInt64 → UInt64 → Nat →
    IO (Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key))

/-- Validate the bounded provider reply before discarding arrivals beyond
the retained cut. A role mix-up or a reversed suffix must fail the read. -/
public def boundedRegistrations {α : Type} (key : α → UInt64) (minimum maximum : UInt64)
    (after through : UInt64) (limit : Nat) (rows : Array α) : Except String (Array α) := do
  unless 0 < limit && limit ≤ 256 && rows.size ≤ limit && (after == 0 || minimum ≤ after) &&
      after < through && minimum ≤ through && through ≤ maximum &&
      rows.all (fun row => minimum ≤ key row && key row ≤ maximum && after < key row) &&
      decide (rows.toList.IsChain (fun a b => key a < key b)) do
    throw "invalid registration page bounds, order or request range"
  return rows.filter (fun row => key row ≤ through)

/-- Fixed source order for SQLite and PostgreSQL. Preserve original attempt,
selection and placement evidence through the common enrollment decoder. -/
public def RegistrationReader.sources (reader : RegistrationReader) (mode : Capacity.Mode)
    (scopes : Array String) (limit : Nat) : Array RegistrationSource :=
  let evaluations : Array RegistrationSource :=
    (scopes.qsort (· < ·)).map fun scope => {
      latest := reader.latestInvocation scope.toUTF8
      readPage := fun after through => do
        let rows ← reader.evaluationPage scope.toUTF8 after through limit
        let kept ← IO.ofExcept (boundedRegistrations (·.2.attempt.invocation) 1 lastEvaluation
          after through limit rows)
        kept.mapM fun (_, run) => do
          return ⟨⟨run.attempt.invocation, run.attempt.number⟩, .evaluation,
            ← placements mode run.binding (some run.attempt)⟩ }
  evaluations.push {
    latest := reader.lastRequest
    readPage := fun after through => do
      let rows ← reader.realizationPage after through limit
      let kept ← IO.ofExcept (boundedRegistrations (·.2.request) firstRealization lastRealization
        after through limit rows)
      kept.mapM fun (intent, key) => do
        return ⟨key, .realization, ← placements mode intent.evidence (intent := some intent)⟩ }

/-- Exactly the provider rows in the retained interval survive, in their
original order. Missing or invented provider rows require separate evidence. -/
public theorem boundedRegistrations_exact {α : Type} {key : α → UInt64} {minimum maximum after through}
    {limit : Nat} {rows kept : Array α}
    (ok : boundedRegistrations key minimum maximum after through limit rows = .ok kept) :
    kept.size ≤ limit ∧ limit ≤ 256 ∧ minimum ≤ through ∧ through ≤ maximum ∧
    rows.toList.IsChain (fun a b => key a < key b) ∧
    kept = rows.filter (fun row => key row ≤ through) ∧
    ∀ row, row ∈ kept ↔ row ∈ rows ∧ minimum ≤ key row ∧ after < key row ∧ key row ≤ through := by
  unfold boundedRegistrations at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  split at ok
  · rename_i h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, maxLimit⟩, width⟩, _⟩, _⟩, low⟩, high⟩, valid⟩, ordered⟩ := h
    cases ok
    refine ⟨Nat.le_trans Array.size_filter_le width, maxLimit, low, high, ordered, rfl, ?_⟩
    intro row
    rw [Array.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨member, upper⟩
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
      have accepted := Array.all_eq_true.mp valid i hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted
      exact ⟨member, accepted.1.1, accepted.2, upper⟩
    · rintro ⟨member, _, _, upper⟩
      exact ⟨member, upper⟩
  · contradiction

end Hydra.Controller.DurableQueue
