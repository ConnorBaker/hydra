module

public import HydraAdmission.LiveAdmission
public import HydraQueue.DurableQueue.Cursor
public import HydraQueue.DurableQueue.EnrollmentPlacements
public import HydraQueue.DurableQueue.RequestRange
public import Lean.Data.Json.FromToJson.Basic
import Lean.Data.Json.Parser

public section

namespace Hydra.Controller.DurableQueue

open Lean (FromJson Json ToJson fromJson? toJson)

local notation "Work" => LiveAdmission.Work UInt64 UInt64 String

/-- Persisted registration scan over sorted scopes and one realization source. -/
structure PagePosition where
  /-- Index of the next source, including sources with no rows. -/
  nextSource : Nat
  /-- Last considered request per source. Zero begins a scan. -/
  after : Array UInt64
  /-- Legacy cursors retain every anchor but have no cuts yet. Zero means
  that a source has not started a round or had no rows at its last turn. -/
  through : Option (Array UInt64)
  deriving FromJson, ToJson

/-- Read a new upper key only for an uninitialized or completed round. -/
@[expose] def freshCut (previous retained : UInt64) : Bool :=
  retained == 0 || previous == retained

/-- Exclusive lower key and inclusive upper key. A legacy anchor
finishes any remaining suffix before wrapping. -/
@[expose] def registrationBounds (previous retained latest : UInt64) : UInt64 × UInt64 :=
  let cut := if freshCut previous retained then latest else retained
  (if previous == retained || previous == cut then 0 else previous, cut)

/-- Keep other sources' cuts when opening a page at the selected source. -/
@[expose] def PagePosition.openAt (p : PagePosition) (cuts : Array UInt64) (cut : UInt64) :
    PagePosition :=
  { p with through := some (cuts.setIfInBounds p.nextSource cut) }

/-- Marker submitted for comparison after considering a page. -/
@[expose] def PagePosition.advance (p : PagePosition) (last : UInt64) : PagePosition :=
  { p with nextSource := (p.nextSource + 1) % p.after.size
           after := p.after.setIfInBounds p.nextSource last }

/-- One source in the fixed roster over an arbitrary effect monad `m`. -/
structure RegistrationSourceM (m : Type → Type) where
  /-- Greatest committed request at this source, if any. -/
  latest : m (Option UInt64)
  /-- Project work strictly after the anchor, through the inclusive cut. -/
  readPage : (after through : UInt64) → m (Array Work)

/-- One source in the fixed roster. The registry supplies strictly ordered
pages from a single protected append-only history. -/
abbrev RegistrationSource := RegistrationSourceM IO

/-- Work observed for a single source turn and its uncommitted cut. -/
structure RegistrationPage where
  /-- The original revision check. -/
  cursor : WindowCursor
  /-- Updated cuts before consideration. -/
  position : PagePosition
  /-- This source’s placements, in registration order. -/
  work : Array Work

/-- Reuse the unfinished cut or capture a high-water mark once when
opening a round. A reported zero cannot stand in for an empty source. -/
def RegistrationSourceM.turn {m : Type → Type} [Monad m] [MonadExceptOf IO.Error m]
    (source : RegistrationSourceM m) (previous retained : UInt64) :
    m (UInt64 × Array Work) := do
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

/-- Reuse the unfinished cut or capture a high-water mark once when
opening a round. A reported zero cannot stand in for an empty source. -/
def RegistrationSource.turn (source : RegistrationSource) (previous retained : UInt64) :
    IO (UInt64 × Array Work) :=
  RegistrationSourceM.turn source previous retained

/-- Capture one bounded turn at this observed revision. Only the planner
completion callback can advance this position after consideration. -/
def registrationPage (observe : IO WindowCursor)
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
  let previous := position.after[i]?.getD 0
  -- Anchor the round once, then let only consideration advance the cursor.
  -- On upgrade, finish any suffix above the old anchor before wrapping.
  let retained := cuts[i]?.getD 0
  let (cut, work) ← source.turn previous retained
  return ⟨cursor, position.openAt cuts cut, work⟩

/-- The registry ports required for bounded admission over an arbitrary effect monad `m`. -/
structure RegistrationReaderM (m : Type → Type) where
  /-- Greatest invocation in the requested evaluation scope. -/
  latestInvocation : ByteArray → m (Option UInt64)
  /-- Original trigger and run pairs in ascending invocation order. -/
  evaluationPage : ByteArray → UInt64 → UInt64 → Nat →
    m (Array (ByteArray × JobsetRunRegistry.Run ByteArray ByteArray))
  /-- Greatest dedicated realization request. -/
  lastRequest : m (Option UInt64)
  /-- Original selected intents and keys in ascending request order. -/
  realizationPage : UInt64 → UInt64 → Nat →
    m (Array (RealizationHandoff.SelectedIntent × Hydra.Completion.Key))

/-- The registry ports required for bounded admission. Each callback reads
one protected snapshot. Different sources need no common transaction. -/
abbrev RegistrationReader := RegistrationReaderM IO

/-- Validate the bounded provider reply before discarding arrivals beyond
the retained cut. A role mix-up or a reversed suffix must fail the read. -/
def boundedRegistrations {α : Type} (key : α → UInt64) (minimum maximum : UInt64)
    (after through : UInt64) (limit : Nat) (rows : Array α) : Except String (Array α) := do
  unless 0 < limit && limit ≤ 256 && rows.size ≤ limit && (after == 0 || minimum ≤ after) &&
      after < through && minimum ≤ through && through ≤ maximum &&
      rows.all (fun row => minimum ≤ key row && key row ≤ maximum && after < key row) &&
      decide (rows.toList.IsChain (fun a b => key a < key b)) do
    throw "invalid registration page bounds, order or request range"
  return rows.filter (fun row => key row ≤ through)

/-- Fixed source order for SQLite and PostgreSQL. Preserve original attempt,
selection and placement evidence through the common enrollment decoder. -/
def RegistrationReader.sources (reader : RegistrationReader) (mode : Capacity.Mode)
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

end Hydra.Controller.DurableQueue
