module

public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
public import HydraEvaluationLaws.Remote.Poll
import all HydraEvaluationSession.Protocol.EvaluationPages
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! A report inventory visit can return without seeing the attempt. For
one selected grant, distinguish a successful sealed observation from a committed
frontier. Successful display of selected builds does not imply a drained checkpoint. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Protocol.EvaluationPages (Cursor)
open Filter

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Marker" => Journal.Terminal IetsJournal.TerminalOutcome

variable {ε : Type} {s u v t : Token} {endpoint : Endpoint ε} {grant : RecordedGrant}
    {work : Descriptor} {registry : Writer} {journal : SQLite.Journal}
    {limits : Array Limit} {rules : Array Rule} {limit : Nat} {page : Batch}
    {before : SQLite.Position} {marker : Marker}

/-- A successful poll carrying a new or retained seal cannot take the
idle branch of the selected visit. With no rows left it appends the
marker alone. With unread rows it supplies at least one of them. -/
public theorem Observed.sealed_page
    (done : Observed endpoint journal registry limits rules grant work limit s t)
    (start : journal.position grant s = .ok before u)
    (poll : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal limit u = .ok (.ok page) v)
    (known : page.terminal = some marker) :
    Appended journal registry limits rules grant work before page v t ∧
    before.next + page.reports.size ≤ marker.reportCount ∧
    (before.next < marker.reportCount → 0 < page.reports.size) := by
  obtain ⟨pos, _, result, _, position, seen, cases⟩ := done
  rw [start] at position
  cases position
  rw [poll] at seen
  cases seen
  rcases cases with ⟨h, _⟩ | ⟨_, h, idle | ⟨_, applied⟩⟩
  · contradiction
  · cases h
    simp [known] at idle
  cases h
  refine ⟨applied, ?_⟩
  let cursor : Cursor ByteArray IetsJournal.TerminalOutcome :=
    ⟨work.attempt, work.source, before.next, before.terminal⟩
  obtain ⟨_, raw, _, accepted, rfl⟩ := Remote.Poll.fresh (before := cursor) poll
  exact ⟨accepted.withinTerminal marker known, accepted.includesUnread marker known⟩

/-- The frontier accounts for every row and for the exact outcome. -/
@[expose] public def Complete (marker : Marker) (pos : SQLite.Position) : Prop :=
  pos.next = marker.reportCount ∧ pos.terminal = some marker

/-- Even at the exclusive count, an unmarked checkpoint leaves the
terminal observation outstanding. This includes a zero-report attempt. -/
public theorem unmarked_incomplete (marker : Marker) :
    ¬Complete marker ⟨marker.reportCount, none⟩ := by
  simp [Complete]

/-- A selected visit in a trace. Record just the calls needed to relate
the actual poll to the returned append. Handles can change on restart. -/
public structure Contact (ε : Type) where
  /-- Route used for this visit. -/
  endpoint : Endpoint ε
  /-- Report checkpoint handle used by the worker. -/
  journal : SQLite.Journal
  /-- Requested report limit. -/
  limit : Nat
  /-- Validated page, including any retained marker. -/
  page : Batch
  /-- IO state before the checkpoint lookup. -/
  start : Token
  /-- IO state before polling the evaluator. -/
  read : Token
  /-- IO state after the poll and before first-answer lookup. -/
  prior : Token
  /-- IO state after the selected visit returned. -/
  finish : Token

/-- The visit observed a page at this exact durable position. Its
effective terminal may have come from the previously saved position. -/
@[expose] public def Contact.Sealed (c : Contact ε) (registry : Writer)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor)
    (pos : SQLite.Position) (marker : Marker) : Prop :=
  Observed c.endpoint c.journal registry limits rules grant work c.limit c.start c.finish ∧
  c.journal.position grant c.start = .ok pos c.read ∧
  Remote.pollFresh (admittedReader c.journal grant work pos c.endpoint.reader) work.attempt work.source
    pos.next pos.terminal c.limit c.read = .ok (.ok c.page) c.prior ∧
  c.page.terminal = some marker

/-- If the grant stays unfinished, require arbitrarily late successful
visits with its seal. Persist those returned appends in the same history.
Other steps may stall or advance farther. No time bound follows. -/
public theorem eventually_complete {pos : Nat → SQLite.Position}
    {contact : Nat → Contact ε → Prop}
    (bounded : ∀ i, (pos i).next ≤ marker.reportCount)
    (forward : Monotone fun i => (pos i).next)
    (retained : ∀ i, (pos i).terminal = some marker → (pos (i+1)).terminal = some marker)
    (fair : (∀ i, ¬Complete marker (pos i)) → ∃ᶠ i in atTop, ∃ c, contact i c)
    (observed : ∀ i c, contact i c → c.Sealed registry limits rules grant work (pos i) marker)
    (stored : ∀ i c, contact i c → ∀ w,
      AppendResult c.journal grant (pos i) c.page.reports c.page.terminal w (.ok () c.finish) →
      (pos i).next + c.page.reports.size ≤ (pos (i+1)).next ∧
        (pos (i+1)).terminal = c.page.terminal) :
    ∀ᶠ i in atTop, Complete marker (pos i) := by
  classical
  suffices ∃ i, Complete marker (pos i) by
    obtain ⟨i, hi⟩ := this
    apply eventually_atTop.mpr
    refine ⟨i, fun j later => ⟨Nat.le_antisymm (bounded j) (hi.1 ▸ forward later), ?_⟩⟩
    induction j, later using Nat.le_induction with
    | base => exact hi.2
    | succ j _ ih => exact retained j ih
  by_contra! pending
  let reached : Nat → Prop := fun n => ∃ i, (pos i).next = n
  obtain ⟨i, hi⟩ := Nat.findGreatest_spec (P := reached) (bounded 0) ⟨0, rfl⟩
  obtain ⟨j, later, c, asked⟩ := frequently_atTop.mp (fair pending) i
  obtain ⟨visit, start, poll, known⟩ := observed j c asked
  obtain ⟨appended, _, step⟩ := visit.sealed_page start poll known
  obtain ⟨_, _, _, _, _, _, _, _, committed⟩ := appended
  obtain ⟨saved, markerSaved⟩ := stored j c asked _ committed
  have peak := Nat.le_findGreatest (P := reached) (bounded (j+1)) ⟨j+1, rfl⟩
  have beforePeak := forward later
  change (pos i).next ≤ (pos j).next at beforePeak
  apply pending (j+1)
  refine ⟨?_, markerSaved.trans known⟩
  have atMost := bounded (j+1)
  by_contra ne
  have := step (by omega)
  omega

end Hydra.Controller.NamedEvaluationMaterialization.Visit
