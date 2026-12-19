module

public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Runtime
public import HydraQueueLaws.Registry.ReportMaterialization.History
public import HydraEvaluationLaws.ReportRanges.JournalPull
public import HydraEvaluation.IetsJournal.Reader
import HydraFoundationProof.WP
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueue.ReportMaterialization
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
import all HydraEvaluation.IetsJournal.Reader
import all HydraIngestion.Remote
import all HydraEvaluationApi.Remote

/-! Early named selection from a protected single-report byte page.
The byte reader relays a range pull, then the actual Iets decoder and
remote poll supply the classifier. The restart uses the same checkpoint
and selection policy. The registry history across the lost reply is a
separate obligation. -/

namespace Hydra.Controller.ReportMaterialization.Streaming

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Controller.NamedEvaluationMaterialization (Rule selectedOutputs Answer Item)
open Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix (Offers offers_iff)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Realization.Registration (Intent Origin)
open Hydra.Controller.ReportMaterialization.Runtime
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Raw" => Journal.Reader ByteArray ByteArray ByteArray
local notation "Event" => Iets.Report × String
local notation "Cursor" => Remote.Cursor ByteArray Event IetsJournal.TerminalOutcome
local notation "Polled" => Remote.Progress ByteArray Event IetsJournal.TerminalOutcome

variable {raw : Raw} {cursor : Cursor} {report : ByteArray} {event : Event}
  {s t : Token}

section
set_option experimental.vcgen true

private theorem pure_apply {ε α : Type} (x : α) (s : Token) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] (a : α) (s : Token) :
    IO.ofExcept (Except.ok (ε := ε) a) s = .ok a s := by
  apply Triple.ok_of
  vcgen <;> grind

end

private theorem singleton {α β : Type} (f : α → IO β) (a : α) :
    Array.mapM f #[a] = (do let b ← f a; pure #[b]) := by
  simp [Array.mapM, Array.mapM.map]

private theorem decoded {actual : Attempt} {source : ByteArray}
    (read : raw.readPage cursor.attempt cursor.next 1 s = .ok (.page
      ⟨actual, source, cursor.next, #[⟨cursor.next, report⟩], none⟩) t)
    (parsed : IetsJournal.decodeReport report = .ok event) :
    (IetsJournal.reader raw).readPage cursor.attempt cursor.next 1 s = .ok (.page
      ⟨actual, source, cursor.next, #[⟨cursor.next, event⟩], none⟩) t := by
  simp only [IetsJournal.reader, IetsJournal.readWith, IetsJournal.payloadDecoder,
    Remote.PayloadDecoder.reader]
  erw [EIO.bind_of_ok _ read]
  dsimp only
  simp only [singleton, parsed, Except.mapError, bind_assoc, Option.mapM]
  erw [EIO.bind_of_ok _ (io_ofExcept_ok event t)]
  erw [EIO.bind_of_ok _ (pure_apply _ t)]
  erw [EIO.bind_of_ok _ (pure_apply _ t)]
  erw [EIO.bind_of_ok _ (pure_apply _ t)]
  exact pure_apply _ t

private theorem accepted
    (opened : cursor.terminal = none) :
    Remote.validatePage cursor.attempt cursor.source cursor.next cursor.terminal
      (⟨cursor.attempt, cursor.source, cursor.next, #[⟨cursor.next, event⟩], none⟩ :
        Journal.Page ByteArray Event IetsJournal.TerminalOutcome) 1 = .ok none := by
  simp [Remote.validatePage, opened]
  rfl

private theorem open_poll
    (read : raw.readPage cursor.attempt cursor.next 1 s = .ok (.page
      ⟨cursor.attempt, cursor.source, cursor.next, #[⟨cursor.next, report⟩], none⟩) t)
    (parsed : IetsJournal.decodeReport report = .ok event)
    (opened : cursor.terminal = none) :
    Remote.poll (IetsJournal.reader raw) cursor 1 s =
      .ok (.ok ⟨{ cursor with received := cursor.received ++ #[event], terminal := none },
        #[⟨cursor.next, event⟩]⟩) t := by
  have fresh : Remote.pollFresh (IetsJournal.reader raw) cursor.attempt cursor.source
      cursor.next cursor.terminal 1 s = .ok (.ok
        ⟨cursor.attempt, cursor.source, cursor.next, #[⟨cursor.next, event⟩], none⟩) t := by
    simp only [Remote.pollFresh, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    erw [EIO.bind_of_ok _ (decoded read parsed)]
    simp [accepted (event := event) opened]
    exact pure_apply _ t
  have incomplete : cursor.outcome = none := by
    simp [Remote.Cursor.outcome, Remote.Cursor.completedMarker, opened]
  simp only [Remote.poll, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    incomplete, Option.isSome_none]
  erw [EIO.bind_of_ok _ fresh]
  simp
  exact pure_apply _ t

open Hydra.Evaluator.ReportRanges
open Hydra.Evaluator.Remote.PageHistory (Snapshot Applied)
open Hydra.Evaluator.ReportRanges.History (Delivered Reads protected_pull)

variable {start : Hydra.AuthorityPromotion.State ByteArray} {journal : Snapshot → Prop}
  {rows : List ByteArray} {authority : Option String}

/-- One call of the raw reader returns the same unmarked page as a successful
range pull at the requested attempt and ordinal. The relay, delivery and
storage links are provider premises. This agreement does not establish
that the reader invoked the pull, or authenticate an authority label. -/
@[expose] public def OpenPull (start : Hydra.AuthorityPromotion.State ByteArray)
    (journal : Snapshot → Prop) (authority : Option String) (raw : Raw) (cursor : Cursor) (s t : Token) : Prop :=
  History.OpenRelay start journal authority raw cursor.attempt cursor.next s t

/-- Derive the exact decoded row, its original ordinal and the one-step
advance of the real poll. The zero-offset snapshot is open, regardless
of the marker observed by a later range in this pull. -/
public theorem OpenPull.poll (pull : OpenPull start journal authority raw cursor s t)
    (covered : cursor.source :: rows <+: start.protectedLog)
    (stored : rows[cursor.next]? = some report)
    (parsed : IetsJournal.decodeReport report = .ok event)
    (opened : cursor.terminal = none) :
    (∃ snap, journal snap ∧ Applied start snap ∧ snap.source = cursor.source ∧
      rows <+: snap.rows ∧ snap.outcome = none) ∧
    ∃ p : Polled, Remote.poll (IetsJournal.reader raw) cursor 1 s = .ok (.ok p) t ∧
      p.reports = #[⟨cursor.next, event⟩] ∧ p.cursor.next = cursor.next + 1 ∧
      p.cursor.received = cursor.received ++ #[event] ∧ p.cursor.terminal = none := by
  obtain ⟨_, r, _, _, _, _, _, _, _, _, page, _, attempt, ordinal, wire, store, ok, read, unmarked⟩ := pull
  obtain ⟨_, snap, legal, applied, source, prefixRows, _, eq⟩ :=
    protected_pull covered (r := r) (by rw [ordinal]; exact stored) wire store ok
  rw [attempt, ordinal] at eq
  cases eq
  have empty : snap.outcome = none := by simpa [Snapshot.terminal] using unmarked
  rw [show snap.terminal = none by simp [Snapshot.terminal, empty]] at read
  refine ⟨⟨snap, legal, applied, source, prefixRows, empty⟩,
    _, open_poll read parsed opened, rfl, ?_, rfl, rfl⟩
  simp [Remote.Cursor.next]

variable {Id Input Provenance Evidence : Type}
local notation "Page" => Progress ByteArray Id Input Provenance String Evidence
local notation "Citation" => AcceptedReport Id Input Provenance
local notation "Writer" => Registry Attempt (List String) String Evidence
local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) String Evidence
local notation "Note" => Item Evidence → Key → IO Unit

private def interpret (row : Event) : Answer := (row.1.name, row.1.result)
private def choose (rules : Array Rule) (r : Citation) := selectedOutputs rules r.name r.job

variable {registry : Registry Attempt (List String) String Evidence}
  {prior : State ByteArray Id Input Provenance} {rules : Array Rule}
  {make : AcceptedReport Id Input Provenance → String → Evidence}
  {note : Item Evidence → Key → IO Unit} {ordinal : Nat} {cause : IO.Error}
  {pairs : List (Item Evidence × Key)} {item : Item Evidence} {rest : List (Item Evidence)}

private theorem unanswered_offer :
    Unanswered interpret observeJob registry prior.cursor.attempt (choose rules) make note
      prior.table #[⟨prior.cursor.next, event⟩] s t ordinal cause pairs item rest →
    ordinal = prior.cursor.next ∧
      Offers rules make prior.cursor.attempt prior.table ⟨prior.cursor.next, interpret event⟩ item := by
  intro lost
  rcases lost with ⟨earlier, row, later, z, next, _, split, index, _, _, previous, _, appended, _⟩
  change [⟨prior.cursor.next, event⟩] = earlier ++ row :: later at split
  rcases List.append_eq_singleton_iff.mp split.symm with ⟨rfl, h⟩ | ⟨_, h⟩
  · cases h
    have e : (prior.table, ([] : List (Item Evidence))) = z := Option.some.inj previous
    subst z
    refine ⟨index.symm, ?_⟩
    unfold appendRow at appended
    cases sel : Core.selectRow observeJob prior.cursor.attempt prior.table
        ⟨prior.cursor.next, interpret event⟩ with
    | error err => simp [sel, Except.toOption] at appended
    | ok val =>
      obtain ⟨table, selected⟩ := val
      simp [sel, Except.toOption] at appended
      have mem : item ∈ requests (choose rules) make selected := by rw [appended.2]; simp
      cases selected with
      | none => contradiction
      | some citation =>
        obtain ⟨output, selected, eq⟩ := List.mem_map.mp mem
        exact ⟨citation, output, ⟨table, sel⟩, Array.mem_toList_iff.mp selected, eq.symm⟩
  · contradiction

/-- Locate the exact returned callback after a given registration prefix.
The prefix disambiguates repeated selections of the same output. -/
public theorem receipt_at {Selection : Type}
    {registry : Registry Attempt (List String) Selection Evidence}
    {note : Intent Attempt (List String) Selection Evidence → Key → IO Unit}
    {pairs delivered : List (Intent Attempt (List String) Selection Evidence × Key)}
    {item : Intent Attempt (List String) Selection Evidence} {key : Key}
    (rounds : Rounds registry note s delivered t)
    (prefixRows : pairs ++ [(item, key)] <+: delivered) :
    ∃ u v w, Rounds registry note s pairs u ∧
      registry.ensure item u = .ok (.registered key) v ∧ note item key v = .ok () w := by
  induction rounds with
  | nil => simp at prefixRows
  | @push prior u v w last k earlier registered returned ih =>
    obtain ⟨tail, eq⟩ := prefixRows
    cases tail using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at eq
      obtain ⟨rfl, same⟩ := List.append_inj' eq rfl
      cases same
      exact ⟨u, v, w, earlier, registered, returned⟩
    | append_singleton rest final =>
      rw [← List.append_assoc] at eq
      exact ih ⟨rest, List.append_inj_left' eq rfl⟩

variable [DecidableEq Evidence]

/-- A successful restart from the same open checkpoint recovers the
interrupted selection with its original receipt, before consuming any
later ordinal. The two open observations can use different readers and
range sizes. The encoding premise links the caller's input observation
to the protected source bytes. Rules are supplied for this producer.

The positive transition in the surviving registry history is a premise.
It can be a replay. Neither the IO error nor agreement of the page bytes
establishes which client allocated the key. The result is a proposed
checkpoint and returned callbacks, without assuming a final notification,
a durable cursor write or a dispatch. -/
public theorem recover {u x v y : Token} {retry : Raw} {other : Writer} {callback : Note}
    {page : Page} {rep view : Token → Model → Prop} {initial : Model}
    (encode : Hydra.Evaluation.InputObservation Id Input Provenance → ByteArray)
    (aligned : prior.cursor.source = encode prior.table.source)
    (covered : prior.cursor.source :: rows <+: start.protectedLog)
    (stored : rows[prior.cursor.next]? = some report)
    (parsed : IetsJournal.decodeReport report = .ok event)
    (opened : prior.cursor.terminal = none)
    (first : OpenPull start journal authority raw prior.cursor s u)
    (second : OpenPull start journal authority retry prior.cursor x v)
    (failed : step (IetsJournal.reader raw) registry prior 1
      (fun c => selectedOutputs rules c.name c.job) make note s =
        .ok (.error (.registrationIO ordinal cause)) t)
    (ok : step (IetsJournal.reader retry) other prior 1
      (fun c => selectedOutputs rules c.name c.job) make callback x = .ok (.ok page) y)
    (represented : rep u initial) (sound : Reflects rep registry note)
    (correct : Reflects view other callback)
    (known : Key)
    (survives : ∀ pairs item rest,
      Unanswered (fun row : Event => (row.1.name, row.1.result)) observeJob registry
        prior.cursor.attempt (fun c => selectedOutputs rules c.name c.job) make note
        prior.table #[⟨prior.cursor.next, event⟩] u t ordinal cause pairs item rest →
      ∀ w before, Rounds registry note u pairs w → rep w before →
        registry.ensure item w = .error cause t →
        ∃ earlier upper next later,
          (history before earlier).ensure upper item = (.registered known, next) ∧
          view v (history next later)) :
    (∃ snap, journal snap ∧ Applied start snap ∧ snap.source = encode prior.table.source ∧
      rows <+: snap.rows ∧ snap.outcome = none) ∧
    ordinal = prior.cursor.next ∧ prior.table.phase = .open ∧
    prior.table.reports[event.1.name]? = none ∧
    page.state.cursor.next = ordinal + 1 ∧ page.state.cursor.terminal = none ∧
    page.state.cursor.received = prior.cursor.received ++ #[event] ∧
    Rounds other callback v page.registrations.toList y ∧
    ∃ pairs job rule path, event.1.result = .ok job ∧ rule ∈ rules ∧
      rule.name = event.1.name ∧ (rule.output, path) ∈ job.outputs ∧
      let intent : Item Evidence := ⟨⟨prior.cursor.attempt, event.1.name, rule.output⟩,
        ordinal, make ⟨prior.cursor.attempt, prior.table.source, ordinal, event.1.name, job⟩ rule.output⟩
      (∃ w, Rounds registry note u pairs w ∧ registry.ensure intent w = .error cause t) ∧
      pairs ++ [(intent, known)] <+: page.registrations.toList := by
  obtain ⟨snap, p, poll, reports, _⟩ := first.poll covered stored parsed opened
  obtain ⟨_, q, again, fresh, advance, bytes, unmarked⟩ := second.poll covered stored parsed opened
  unfold step at failed ok
  obtain ⟨progress, token, pairs, item, rest, actual, lost⟩ :=
    step_lost _ interpret _ _ _ _ (choose rules) _ _ _ _ failed
  rw [poll] at actual
  cases actual
  rw [reports] at lost
  obtain ⟨index, offer⟩ := unanswered_offer lost
  obtain ⟨phase, absent, job, rule, path, result, member, same, provides, eq⟩ :=
    (offers_iff ..).mp offer
  obtain ⟨progress, token, _, actual, _, rounds, cursorEq, _⟩ :=
    step_returns interpret observeJob other (choose rules) make callback _ _ _ _ ok
  rw [again] at actual
  cases actual
  have replay := replay_hidden lost represented sound (IetsJournal.reader retry) other callback
    1 x y page view correct ok (by
      intro progress z h pre row tail partition _
      rw [again] at h
      cases h
      rw [fresh, partition]
      exact ⟨tail, by simp⟩) known (by
      intro w before progress z priorRounds model error polled
      rw [again] at polled
      cases polled
      exact survives pairs item rest lost w before priorRounds model error)
  obtain ⟨_, _, _, _, _, w, _, _, _, _, _, _, _, priorRounds, fail⟩ := lost
  rw [aligned] at snap
  rw [cursorEq, index]
  refine ⟨snap, rfl, phase, absent, advance, unmarked, bytes, rounds,
    pairs, job, rule, path, result, member, same, provides, ?_⟩
  rw [eq] at fail replay
  exact ⟨⟨w, priorRounds, fail⟩, replay⟩

end Hydra.Controller.ReportMaterialization.Streaming
