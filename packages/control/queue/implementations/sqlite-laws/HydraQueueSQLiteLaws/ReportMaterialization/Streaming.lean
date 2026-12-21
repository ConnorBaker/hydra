module

public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
public import HydraQueueLaws.Registry.ReportMaterialization.Runtime
public import HydraQueueLaws.Registry.PositiveDiscovery
public import HydraQueueLaws.Registry.ReportMaterialization.Recovery
public import HydraEvaluationLaws.ReportRanges.Reader
public import HydraEvaluation.IetsJournal.Reader
public import HydraFoundationProof.WP
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueueLaws.Registry.PositiveDiscovery
import all HydraQueue.ReportMaterialization
import all HydraQueue.ReportMaterialization.Core
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
import all HydraEvaluation.IetsJournal.Reader
import all HydraIngestion.Ingestion
import all HydraIngestion.EvaluationIngestion
import all HydraIngestion.Remote
import all HydraEvaluationApi.Remote
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryLaws.Protocol.ReportMaterialization

/-! Early named selection from protected single-report byte pages and replay
from zero over finite runs of open one-report pages. The byte reader relays
a range pull, then the actual Iets decoder and remote poll supply the
classifier. Steps connect through the checkpoint surviving the notification
gate, while registry history across lost replies remains a separate obligation. -/

namespace Hydra.Controller.ReportMaterialization.Streaming

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Controller.NamedEvaluationMaterialization (Rule selectedOutputs Answer Item mem_selectedOutputs_iff)
open Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix (Offers offers_iff advance)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Evaluator.Remote.PageHistory (Snapshot Applied)
open Hydra.Evaluator.ReportRanges.History (Delivered Reads protected_pull)
open Hydra.Realization.Registration (Intent Origin)
open Hydra.Controller.ReportMaterialization.Runtime
open Hydra.WP Std.WP

local notation "Raw" => Journal.Reader ByteArray ByteArray ByteArray
local notation "Event" => Iets.Report × String
local notation "Cursor" => Remote.Cursor ByteArray Event IetsJournal.TerminalOutcome
local notation "Polled" => Remote.Progress ByteArray Event IetsJournal.TerminalOutcome

variable {raw : Raw} {cursor : Cursor} {report : ByteArray} {event : Event}
  {s t : Hydra.WP.World}

private theorem decoded {actual : Attempt} {source : ByteArray}
    (read : raw.readPage cursor.attempt cursor.next 1 s = .ok (.page ⟨actual, source, cursor.next, #[⟨cursor.next, report⟩], none⟩) t)
    (parsed : IetsJournal.decodeReport report = .ok event) :
    (IetsJournal.reader raw).readPage cursor.attempt cursor.next 1 s = .ok (.page ⟨actual, source, cursor.next, #[⟨cursor.next, event⟩], none⟩) t := by
  dsimp only [IetsJournal.reader, IetsJournal.readWith, IetsJournal.payloadDecoder, Remote.PayloadDecoder.reader]
  rw [EIO.bind_of_ok _ read]; simp [parsed, Except.mapError, Option.mapM]; apply Triple.ok_of; set_option experimental.vcgen true in vcgen <;> grind

private theorem poll_one {actual : Attempt} {source : ByteArray} {res : Except Remote.Error (Option (Journal.Terminal IetsJournal.TerminalOutcome))} (opened : cursor.terminal = none)
    (read : raw.readPage cursor.attempt cursor.next 1 s = .ok (.page ⟨actual, source, cursor.next, #[⟨cursor.next, report⟩], none⟩) t)
    (parsed : IetsJournal.decodeReport report = .ok event)
    (valid : Remote.validatePage cursor.attempt cursor.source cursor.next cursor.terminal ⟨actual, source, cursor.next, #[⟨cursor.next, event⟩], none⟩ 1 = res) :
    Remote.poll (IetsJournal.reader raw) cursor 1 s = Except.casesOn res (fun e => .ok (.error e) t)
      (fun m => .ok (.ok ⟨{ cursor with received := cursor.received ++ #[event], terminal := m }, #[⟨cursor.next, event⟩]⟩) t) := by
  have fresh (r) (vr : Remote.validatePage cursor.attempt cursor.source cursor.next cursor.terminal ⟨actual, source, cursor.next, #[⟨cursor.next, event⟩], none⟩ 1 = r) :
      Remote.pollFresh (IetsJournal.reader raw) cursor.attempt cursor.source cursor.next cursor.terminal 1 s =
        Except.casesOn r (fun e => .ok (.error e) t) (fun m => .ok (.ok ⟨actual, source, cursor.next, #[⟨cursor.next, event⟩], m⟩) t) := by
    simp only [Remote.pollFresh, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    erw [EIO.bind_of_ok _ (decoded read parsed)]; dsimp only; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, vr]
    cases r with
    | error e => apply Triple.ok_of; set_option experimental.vcgen true in vcgen; simp_all [bind, Except.bind]
    | ok m => cases m <;> (apply Triple.ok_of; set_option experimental.vcgen true in vcgen; simp_all [bind, Except.bind, pure, Except.pure])
  have incomplete : cursor.outcome = none := by simp [Remote.Cursor.outcome, Remote.Cursor.completedMarker, opened]
  simp only [Remote.poll, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, incomplete, Option.isSome_none]
  cases valid
  cases h : Remote.validatePage cursor.attempt cursor.source cursor.next cursor.terminal ⟨actual, source, cursor.next, #[⟨cursor.next, event⟩], none⟩ 1 with
  | error e => rw [EIO.bind_of_ok _ (by simpa [h] using fresh _ h)]; apply Triple.ok_of; set_option experimental.vcgen true in vcgen
  | ok m => rw [EIO.bind_of_ok _ (by simpa [h] using fresh _ h)]; apply Triple.ok_of; set_option experimental.vcgen true in vcgen; simp

private theorem open_poll (read : raw.readPage cursor.attempt cursor.next 1 s = .ok (.page ⟨cursor.attempt, cursor.source, cursor.next, #[⟨cursor.next, report⟩], none⟩) t)
    (parsed : IetsJournal.decodeReport report = .ok event) (opened : cursor.terminal = none) :
    Remote.poll (IetsJournal.reader raw) cursor 1 s =
      .ok (.ok ⟨{ cursor with received := cursor.received ++ #[event], terminal := none }, #[⟨cursor.next, event⟩]⟩) t :=
  poll_one (res := .ok none) opened read parsed (by simp [Remote.validatePage, opened]; rfl)

variable {start : Hydra.AuthorityPromotion.State ByteArray} {journal : Snapshot → Prop}
  {rows : List ByteArray} {authority : Option String}

/-- One call of the raw reader returns the same unmarked page as a successful
range pull at the requested attempt and ordinal. The relay, delivery and
storage links are provider premises. This agreement does not establish
that the reader invoked the pull, or authenticate an authority label. -/
@[expose] public def OpenPull (start : Hydra.AuthorityPromotion.State ByteArray)
    (journal : Snapshot → Prop) (authority : Option String) (raw : Raw) (cursor : Cursor) (s t : Hydra.WP.World) : Prop :=
  Hydra.Evaluator.ReportRanges.History.OpenRelay start journal authority raw cursor.attempt cursor.next s t

/-- Derive the exact decoded row, its original ordinal and the one-step
advance of the real poll. The zero-offset snapshot is open, regardless
of the marker observed by a later range in this pull. -/
public theorem OpenPull.poll (pull : OpenPull start journal authority raw cursor s t)
    (covered : cursor.source :: rows <+: start.protectedLog) (stored : rows[cursor.next]? = some report)
    (parsed : IetsJournal.decodeReport report = .ok event) (opened : cursor.terminal = none) :
    (∃ snap, journal snap ∧ Applied start snap ∧ snap.source = cursor.source ∧
      rows <+: snap.rows ∧ snap.outcome = none) ∧
    ∃ p : Polled, Remote.poll (IetsJournal.reader raw) cursor 1 s = .ok (.ok p) t ∧
      p.reports = #[⟨cursor.next, event⟩] ∧ p.cursor.next = cursor.next + 1 ∧
      p.cursor.received = cursor.received ++ #[event] ∧ p.cursor.terminal = none := by
  obtain ⟨_, r, _, _, _, _, _, _, _, _, _, _, attempt, ordinal, wire, store, ok, read, unmarked⟩ := pull
  obtain ⟨_, snap, legal, applied, source, prefixRows, _, eq⟩ := protected_pull covered (r := r) (by rw [ordinal]; exact stored) wire store ok
  rw [attempt, ordinal] at eq; cases eq
  have empty : snap.outcome = none := by simpa [Snapshot.terminal] using unmarked
  rw [show snap.terminal = none by simp [Snapshot.terminal, empty]] at read
  exact ⟨⟨snap, legal, applied, source, prefixRows, empty⟩, _, open_poll read parsed opened, rfl, by simp [Remote.Cursor.next], rfl, rfl⟩

variable {Id Input Provenance Evidence : Type}
local notation "Page" => Progress ByteArray Id Input Provenance String Evidence
local notation "Citation" => AcceptedReport Id Input Provenance
local notation "Writer" => Registry Attempt (List String) String Evidence
local notation "Model" => Hydra.Realization.Registration.State Attempt (List String) String Evidence
local notation "Note" => Item Evidence → Key → IO Unit
local notation "Local" => State ByteArray Id Input Provenance
local notation "InputView" => Hydra.Evaluation.InputObservation Id Input Provenance
local notation "Pairs" => List (Item Evidence × Key)
local notation "Table" => Ingestion.ReportTable Id Input Provenance Iets.Job Iets.Diagnostic IetsJournal.TerminalOutcome

private def interpret (row : Event) : Answer := (row.1.name, row.1.result)
private def choose (rules : Array Rule) (r : Citation) := selectedOutputs rules r.name r.job

section Recover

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
  rintro ⟨earlier, row, later, z, _, _, split, index, _, _, previous, _, appended, _⟩
  change [⟨prior.cursor.next, event⟩] = earlier ++ row :: later at split
  rcases List.append_eq_singleton_iff.mp split.symm with ⟨rfl, h⟩ | ⟨_, h⟩
  · cases h; obtain rfl : (prior.table, ([] : List (Item Evidence))) = z := Option.some.inj previous
    refine ⟨index.symm, ?_⟩; unfold appendRow at appended
    cases sel : Core.selectRow observeJob prior.cursor.attempt prior.table ⟨prior.cursor.next, interpret event⟩ with
    | error => simp [sel, Except.toOption] at appended
    | ok val =>
      obtain ⟨table, selected⟩ := val; simp [sel, Except.toOption] at appended
      cases selected with
      | none => simp [requests] at appended
      | some citation =>
        obtain ⟨output, mem, eq⟩ := List.mem_map.mp (by rw [appended.2]; simp : item ∈ requests (choose rules) make (some citation))
        exact ⟨citation, output, ⟨table, sel⟩, Array.mem_toList_iff.mp mem, eq.symm⟩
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
  | @push _ u v w _ _ earlier registered returned ih =>
    obtain ⟨tail, eq⟩ := prefixRows
    cases tail using List.reverseRecOn with
    | nil => rw [List.append_nil] at eq; obtain ⟨rfl, same⟩ := List.append_inj' eq rfl; cases same; exact ⟨u, v, w, earlier, registered, returned⟩
    | append_singleton rest _ => rw [← List.append_assoc] at eq; exact ih ⟨rest, List.append_inj_left' eq rfl⟩

section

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
public theorem recover {u x v y : Hydra.WP.World} {retry : Raw} {other : Writer} {callback : Note}
    {page : Page} {rep view : Hydra.WP.World → Model → Prop} {initial : Model}
    (encode : Hydra.Evaluation.InputObservation Id Input Provenance → ByteArray)
    (aligned : prior.cursor.source = encode prior.table.source)
    (covered : prior.cursor.source :: rows <+: start.protectedLog) (stored : rows[prior.cursor.next]? = some report)
    (parsed : IetsJournal.decodeReport report = .ok event) (opened : prior.cursor.terminal = none)
    (first : OpenPull start journal authority raw prior.cursor s u) (second : OpenPull start journal authority retry prior.cursor x v)
    (failed : step (IetsJournal.reader raw) registry prior 1
      (fun c => selectedOutputs rules c.name c.job) make note s = .ok (.error (.registrationIO ordinal cause)) t)
    (ok : step (IetsJournal.reader retry) other prior 1
      (fun c => selectedOutputs rules c.name c.job) make callback x = .ok (.ok page) y)
    (represented : rep u initial) (sound : Reflects rep registry note) (correct : Reflects view other callback) (known : Key)
    (survives : ∀ pairs item rest,
      Unanswered (fun row : Event => (row.1.name, row.1.result)) observeJob registry
        prior.cursor.attempt (fun c => selectedOutputs rules c.name c.job) make note
        prior.table #[⟨prior.cursor.next, event⟩] u t ordinal cause pairs item rest →
      ∀ w before, Rounds registry note u pairs w → rep w before → registry.ensure item w = .error cause t →
        ∃ earlier upper next later, (history before earlier).ensure upper item = (.registered known, next) ∧
          view v (history next later)) :
    (∃ snap, journal snap ∧ Applied start snap ∧ snap.source = encode prior.table.source ∧
      rows <+: snap.rows ∧ snap.outcome = none) ∧
    ordinal = prior.cursor.next ∧ prior.table.phase = .open ∧ prior.table.reports[event.1.name]? = none ∧
    page.state.cursor.next = ordinal + 1 ∧ page.state.cursor.terminal = none ∧
    page.state.cursor.received = prior.cursor.received ++ #[event] ∧
    Rounds other callback v page.registrations.toList y ∧
    ∃ pairs job rule path, event.1.result = .ok job ∧ rule ∈ rules ∧
      rule.name = event.1.name ∧ (rule.output, path) ∈ job.outputs ∧
      let intent : Item Evidence := ⟨⟨prior.cursor.attempt, event.1.name, rule.output⟩,
        ordinal, make ⟨prior.cursor.attempt, prior.table.source, ordinal, event.1.name, job⟩ rule.output⟩
      (∃ w, Rounds registry note u pairs w ∧ registry.ensure intent w = .error cause t) ∧
      pairs ++ [(intent, known)] <+: page.registrations.toList := by
  obtain ⟨snap, _, poll, reports, _⟩ := first.poll covered stored parsed opened
  obtain ⟨_, _, again, fresh, advance, bytes, unmarked⟩ := second.poll covered stored parsed opened
  unfold step at failed ok
  obtain ⟨_, _, pairs, item, rest, actual, lost⟩ := step_lost _ interpret _ _ _ _ (choose rules) _ _ _ _ failed
  rw [poll] at actual; cases actual; rw [reports] at lost
  obtain ⟨index, offer⟩ := unanswered_offer lost
  obtain ⟨phase, absent, job, rule, path, result, member, same, provides, eq⟩ := (offers_iff ..).mp offer
  obtain ⟨_, _, _, actual, _, rounds, cursorEq, _⟩ := step_returns interpret observeJob other (choose rules) make callback _ _ _ _ ok
  rw [again] at actual; cases actual
  have replay := replay_hidden lost represented sound (IetsJournal.reader retry) other callback 1 x y page view correct ok
    (fun _ _ h _ _ tail partition _ => by rw [again] at h; cases h; rw [fresh, partition]; exact ⟨tail, by simp⟩)
    known (fun w before _ _ priorRounds model error polled => by
      rw [again] at polled; cases polled; exact survives pairs item rest lost w before priorRounds model error)
  obtain ⟨_, _, _, _, _, w, _, _, _, _, _, _, _, priorRounds, fail⟩ := lost
  rw [aligned] at snap; rw [cursorEq]; rw [eq] at fail replay; rw [← index] at fail replay advance
  exact ⟨snap, index, phase, absent, advance, unmarked, bytes, rounds, pairs, job, rule, path, result, member, same, provides, ⟨w, priorRounds, fail⟩, replay⟩

end

end Recover

section Pass

variable (attempt : Attempt) (source : Hydra.Evaluation.InputObservation Id Input Provenance)
    (rules : Array Rule) (make : AcceptedReport Id Input Provenance → String → Evidence)

/-- The original job, before any normalization, determines evidence.
Even a diagnostic at that name prevents a later first occurrence. -/
@[expose] public def firstRow (earlier : List Event) (event : Event) : List (Item Evidence) :=
  if earlier.any (fun e => e.1.name == event.1.name) then []
  else match event.1.result with
  | .error _ => []
  | .ok job =>
    (selectedOutputs rules event.1.name job).toList.map fun output =>
      ⟨⟨attempt, event.1.name, output⟩, earlier.length,
        make ⟨attempt, source, earlier.length, event.1.name, job⟩ output⟩

/-- Compute the ordered intents directly from the decoded prefix.
Repeated configured selections stay repeated. A name contributes at most
one row, at its original ordinal. -/
@[expose] public def intents (events : List Event) : List (Item Evidence) :=
  events.zipIdx.flatMap fun (e, i) => firstRow attempt source rules make (events.take i) e

/-- One more row cannot change an earlier citation. -/
public theorem intents_append (events : List Event) (event : Event) :
    intents attempt source rules make (events ++ [event]) =
      intents attempt source rules make events ++ firstRow attempt source rules make events event := by
  simp only [intents, List.zipIdx_append, List.flatMap_append, List.zipIdx_singleton, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Nat.zero_add, List.take_append_of_le_length (le_refl events.length), List.take_length]
  congr 1; apply List.flatMap_congr; rintro ⟨_, i⟩ mem
  rw [List.take_append_of_le_length (by have := (List.mem_zipIdx mem).2.1; omega : i ≤ events.length)]

variable {attempt source rules make}
private theorem first_row {prior next : Table} {event : Event} {selected : Option Citation}
    {events : List Event} (phase : prior.phase = .open) (input : prior.source = source)
    (domain : ∀ n, prior.reports[n]? = none ↔ ∀ e ∈ events, e.1.name ≠ n)
    (ok : Core.selectRow observeJob attempt prior ⟨events.length, interpret event⟩ = .ok (next, selected)) :
    requests (choose rules) make selected = firstRow attempt source rules make events event := by
  have seen : events.any (fun e => e.1.name == event.1.name) = false ↔ prior.reports[event.1.name]? = none := by
    rw [domain]; simp
  unfold firstRow; cases sel : selected with
  | some c =>
    rw [sel] at ok
    obtain ⟨_, absent, _, good, cited⟩ := (Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.cited_iff ..).mp ⟨next, ok⟩
    simp only [interpret] at absent good cited
    rw [seen.mpr absent, cited, good, input]; rfl
  | none =>
    rw [sel] at ok
    by_cases new : prior.reports[event.1.name]? = none
    · rw [seen.mpr new]; simp [Core.selectRow, interpret, Ingestion.ReportTable.offer, phase, new, Hydra.Evaluation.Phase.offerDisposition] at ok
      cases h : event.1.result <;> simp_all [Except.toOption, requests]
    · simp [Bool.eq_true_of_not_eq_false (mt seen.mp new), requests]

/-- A completed local checkpoint sequence. Each gate either returned
normally or skipped an empty batch. Consumption starts at ordinal zero. The predicate
does not require a single serving epoch, a sealed journal or uninterrupted
execution of the enclosing polling loop. -/
public inductive Run (attempt : Attempt) (source : InputView) (encode : InputView → ByteArray)
    (journal : Snapshot → Prop) (authority : Option String) (registry : Writer) (rules : Array Rule)
    (make : Citation → String → Evidence) (note : Note) (gate : Page → IO Unit) :
    List ByteArray → List Event → Pairs → Local → Prop where
  /-- No rows consumed and no calls made. -/
  | initial : Run attempt source encode journal authority registry rules make note gate [] [] [] (State.initial attempt source encode)
  /-- The new protected prefix includes every earlier report in order.
  The successful step uses the exact prior checkpoint and the next
  checkpoint comes from its actual notification gate. -/
  | push {bytes events pairs prior raw start report event s u t page next}
      (earlier : Run attempt source encode journal authority registry rules make note gate bytes events pairs prior)
      (covered : encode source :: (bytes ++ [report]) <+: start.protectedLog)
      (decoded : IetsJournal.decodeReport report = .ok event) (observed : OpenPull start journal authority raw prior.cursor s u)
      (done : step (IetsJournal.reader raw) registry prior 1 (fun c => selectedOutputs rules c.name c.job) make note s = .ok (.ok page) t)
      (kept : (Core.notify prior page gate t).val = (next, .ok ())) :
      Run attempt source encode journal authority registry rules make note gate
        (bytes ++ [report]) (events ++ [event]) (pairs ++ page.registrations.toList) next

variable {encode : Hydra.Evaluation.InputObservation Id Input Provenance → ByteArray}
  {journal : Snapshot → Prop} {authority : Option String}
  {registry : Registry Attempt (List String) String Evidence}
  {note : Item Evidence → Key → IO Unit}
  {gate : Progress ByteArray Id Input Provenance String Evidence → IO Unit}
  {bytes : List ByteArray} {events : List Event}
  {pairs : List (Item Evidence × Key)} {state : State ByteArray Id Input Provenance}

/-- Reconstruct the accepted table at the end of an open prefix by
classifying each exact answer in ordinal order. -/
@[expose] public def rebuild (attempt : Attempt) (source : InputView) (events : List Event) : Option Table :=
  events.zipIdx.foldlM (fun table pair =>
    (Core.selectRow observeJob attempt table ⟨pair.2, pair.1.1.name, pair.1.1.result⟩).toOption.map Prod.fst)
    (Ingestion.ReportTable.initial source)

/-- What a successful run preserves about the received reports and
ordered receipts, independently of registration history durability. -/
public structure Exact (attempt : Attempt) (source : InputView) (encode : InputView → ByteArray)
    (registry : Writer) (rules : Array Rule) (make : Citation → String → Evidence)
    (note : Note) (bytes : List ByteArray) (events : List Event) (pairs : Pairs) (state : Local) : Prop where
  /-- All events decode from these exact bytes, including original lines. -/
  decoded : bytes.map IetsJournal.decodeReport = events.map Except.ok
  /-- The whole local table agrees with replay. -/
  rebuilt : rebuild attempt source events = some state.table
  /-- The number of original reports equals the number of decoded reports. -/
  length : bytes.length = events.length
  /-- The checkpoint keeps its attempt. -/
  attemptEq : state.cursor.attempt = attempt
  /-- The cursor retains the encoded source. -/
  binding : state.cursor.source = encode source
  /-- The cursor stores all decoded reports in order. -/
  received : state.cursor.received.toList = events
  /-- No terminal marker was returned to this cursor. -/
  opened : state.cursor.terminal = none
  /-- The table retains the original input observation. -/
  input : state.table.source = source
  /-- The table is still open to further answers. -/
  phase : state.table.phase = .open
  /-- The table remembers every name in the prefix and no others. -/
  domain : ∀ n, state.table.reports[n]? = none ↔ ∀ e ∈ events, e.1.name ≠ n
  /-- The returned pairs carry exactly the ordered first-row requests. -/
  order : pairs.map Prod.fst = intents attempt source rules make events
  /-- Every pair has a positive call and a returned receipt callback.
  This pointwise witness does not count distinct effects. -/
  receipts : ∀ p ∈ pairs, ∃ u v w, registry.ensure p.1 u = .ok (.registered p.2) v ∧
    note p.1 p.2 v = .ok () w

private theorem rounds_returned {u t : World} (rounds : Rounds registry note u pairs t) :
    ∀ p ∈ pairs, ∃ u v w, registry.ensure p.1 u = .ok (.registered p.2) v ∧ note p.1 p.2 v = .ok () w := by
  induction rounds with
  | nil => simp
  | push _ called returned ih =>
    intro p hp; exact (List.mem_append.mp hp).elim (ih _) (fun h => by obtain rfl := List.mem_singleton.mp h; exact ⟨_, _, _, called, returned⟩)

private theorem extend {start : Hydra.AuthorityPromotion.State ByteArray} {raw : Raw} {report : ByteArray} {event : Event}
    {s u t : World} {page : Page} {next : Local}
    (before : Exact attempt source encode registry rules make note bytes events pairs state)
    (covered : encode source :: (bytes ++ [report]) <+: start.protectedLog) (decoded : IetsJournal.decodeReport report = .ok event)
    (observed : OpenPull start journal authority raw state.cursor s u)
    (done : step (IetsJournal.reader raw) registry state 1 (fun c => selectedOutputs rules c.name c.job) make note s = .ok (.ok page) t)
    (kept : (Core.notify state page gate t).val = (next, .ok ())) :
    Exact attempt source encode registry rules make note (bytes ++ [report]) (events ++ [event]) (pairs ++ page.registrations.toList) next := by
  have same : page.state = next := by
    rcases notify_result state page gate t with ⟨v, _⟩ | ⟨_, _, _, v⟩ <;> [exact (Prod.mk.inj (v.symm.trans kept)).1; simp_all]
  subst next
  have index : state.cursor.next = events.length := by simp [Remote.Cursor.next, ← before.received]
  obtain ⟨_, r, _, _, _, _, _, _, _, _, _, _, att, ordinal, wire, store, ok, read, unmarked⟩ := observed
  obtain ⟨_, snap, _, _, _, _, _, eq⟩ := protected_pull (before.binding ▸ covered) (r := r)
    (by rw [ordinal, index, ← before.length, List.getElem?_append_right (le_refl _)]; simp : (bytes ++ [report])[r.ordinal]? = some report) wire store ok
  rw [att, ordinal] at eq; cases eq
  have empty : snap.outcome = none := by simpa [Snapshot.terminal] using unmarked
  rw [show snap.terminal = none by simp [Snapshot.terminal, empty]] at read
  obtain ⟨_, _, table, polled, folded, rounds, cursor, applied⟩ :=
    step_returns interpret observeJob registry (choose rules) make note _ _ _ _ done
  rw [open_poll read decoded before.opened] at polled; cases polled; change page.state.table = table at applied
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at folded
  change appendRow interpret observeJob state.cursor.attempt (choose rules) make (state.table, [])
    ⟨state.cursor.next, event⟩ = some (table, page.registrations.toList.map Prod.fst) at folded
  rw [index, before.attemptEq] at folded; unfold appendRow at folded
  cases selected : Core.selectRow observeJob attempt state.table ⟨events.length, interpret event⟩ with
  | error => simp [selected, Except.toOption] at folded
  | ok val =>
    obtain ⟨_, _⟩ := val; simp [selected, Except.toOption] at folded
    obtain ⟨rfl, items⟩ := folded; obtain ⟨phase, input, _⟩ := advance selected before.phase []
    refine ⟨by simp [before.decoded, decoded], ?_, by simp [before.length], cursor ▸ before.attemptEq,
      cursor ▸ before.binding, by simp [cursor, before.received], by rw [cursor],
      by rw [applied, input, before.input], applied ▸ phase, ?_, ?_,
      fun p hp => (List.mem_append.mp hp).elim (before.receipts p) (rounds_returned rounds p)⟩
    · have prior := before.rebuilt; unfold rebuild at prior ⊢
      rw [List.zipIdx_append, List.foldlM_append, prior, applied]; unfold interpret at selected; simp [selected, Except.toOption]
    · intro n; rw [applied, (advance selected before.phase n).2.2, before.domain]; simp [interpret]; grind
    · rw [List.map_append, before.order, intents_append, ← items, first_row before.phase before.input before.domain selected]

/-- Apply the real poll, classifier, receipt loop and notification
gate repeatedly. Recover the full checkpoint and ordered intent sequence. -/
public theorem Run.exact
    (run : Run attempt source encode journal authority registry rules make note gate bytes events pairs state) :
    Exact attempt source encode registry rules make note bytes events pairs state := by
  induction run with
  | initial => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [State.initial, Core.State.initial, Ingestion.ReportTable.initial], rfl, by simp⟩
  | push _ covered decoded observed done kept ih => exact extend ih covered decoded observed done kept

/-- Two completed passes over the same protected bytes reconstruct the
same checkpoint and ordered intents. The readers, registration authorities
and callbacks may differ. Key equality requires separate registry evidence. -/
public theorem Run.replay {other : Writer} {callback : Note} {notify : Page → IO Unit}
    {entries : List Event} {again : Pairs} {after : Local}
    (first : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (second : Run attempt source encode journal authority other rules make callback notify bytes entries again after) :
    events = entries ∧ state = after ∧ pairs.map Prod.fst = again.map Prod.fst := by
  have a := first.exact; have b := second.exact
  obtain rfl : events = entries := (List.map_inj_right (fun _ _ => Except.ok.inj)).mp (a.decoded.symm.trans b.decoded)
  refine ⟨rfl, ?_, a.order.trans b.order.symm⟩
  rcases state with ⟨⟨_,_,_,_⟩,_⟩; rcases after with ⟨⟨_,_,_,_⟩,_⟩
  cases a.attemptEq.trans b.attemptEq.symm; cases a.binding.trans b.binding.symm
  cases a.opened.trans b.opened.symm; cases Array.toList_inj.mp (a.received.trans b.received.symm)
  cases Option.some.inj (a.rebuilt.symm.trans b.rebuilt); rfl

/-- The last page of a nonempty run has an applied open snapshot
witness for the whole consumed prefix. It need only have been open at the
first range of that page. -/
public theorem Run.applied
    (run : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (nonempty : bytes ≠ []) :
    ∃ start snap, journal snap ∧ Applied start snap ∧
      encode source :: bytes <+: start.protectedLog ∧
      snap.source = encode source ∧ bytes <+: snap.rows ∧ snap.outcome = none := by
  cases run with
  | initial => contradiction
  | @push bytes _ _ prior _ _ report _ _ _ _ _ _ earlier covered decoded observed _ _ =>
    have facts := earlier.exact
    have index : prior.cursor.next = bytes.length := by simp [Remote.Cursor.next, facts.length, ← facts.received]
    obtain ⟨⟨snap, legal, applied, src, prefixRows, empty⟩, _⟩ := observed.poll (facts.binding ▸ covered)
      (by rw [index, List.getElem?_append_right (le_refl _)]; simp) decoded facts.opened
    exact ⟨_, snap, legal, applied, covered, src.trans facts.binding, prefixRows, empty⟩

/-- Keeping only the length and final report loses the original
citation. Replacing a matching first answer with an unrelated diagnostic
moves the selected output to the second ordinal. -/
public theorem changed_prefix (attempt : Attempt) (source : InputView) (rules : Array Rule)
    (make : Citation → String → Evidence) (event other : Event) (job : Iets.Job)
    (good : event.1.result = .ok job) (different : other.1.name ≠ event.1.name)
    (diagnostic : ∃ cause, other.1.result = .error cause) (output : String) (selected : selectedOutputs rules event.1.name job = #[output]) :
    (intents attempt source rules make [event, event]).map (·.ordinal) = [0] ∧
    (intents attempt source rules make [other, event]).map (·.ordinal) = [1] := by
  obtain ⟨_, error⟩ := diagnostic
  have replay := intents_append attempt source rules make [event] event
  have fresh := intents_append attempt source rules make [other] event
  simp only [List.cons_append, List.nil_append] at replay fresh
  rw [replay, fresh]; simp [intents, firstRow, good, different, error, selected]

/-- Each returned pair identifies the first row at its name, an actual
matching rule and output, and the original evidence. A known output path
is unnecessary. -/
public theorem Exact.first_callback {item : Item Evidence} {key : Key}
    (result : Exact attempt source encode registry rules make note bytes events pairs state) (entry : (item,key) ∈ pairs) :
    (∃ u v w, registry.ensure item u = .ok (.registered key) v ∧ note item key v = .ok () w) ∧
    ∃ event : Event, state.cursor.received.toList[item.ordinal]? = some event ∧
      (∀ earlier ∈ state.cursor.received.toList.take item.ordinal, earlier.1.name ≠ item.origin.name) ∧
      ∃ job rule path, event.1.result = .ok job ∧ rule ∈ rules ∧ rule.name = event.1.name ∧ (rule.output,path) ∈ job.outputs ∧
        item = ⟨⟨attempt, event.1.name, rule.output⟩, item.ordinal, make ⟨attempt,source,item.ordinal,event.1.name,job⟩ rule.output⟩ := by
  refine ⟨result.receipts _ entry, ?_⟩; rw [result.received]
  have inIntents : item ∈ (events.zipIdx.flatMap fun (e, i) => firstRow attempt source rules make (events.take i) e) := by
    rw [← intents, ← result.order]; exact List.mem_map.mpr ⟨_, entry, rfl⟩
  obtain ⟨⟨e, i⟩, index, chosen⟩ := List.mem_flatMap.mp inIntents
  have row : events[i]? = some e := List.mem_zipIdx_iff_getElem?.mp index
  have bound : i < events.length := (List.getElem?_eq_some_iff.mp row).choose
  change item ∈ firstRow attempt source rules make (events.take i) e at chosen
  unfold firstRow at chosen; split at chosen
  · contradiction
  · rename_i fresh; cases good : e.1.result with
    | error => rw [good] at chosen; contradiction
    | ok job =>
      rw [good] at chosen; obtain ⟨_, sel, rfl⟩ := List.mem_map.mp chosen
      obtain ⟨⟨rule, mem, same, rfl⟩, path, provides⟩ := (mem_selectedOutputs_iff ..).mp (Array.mem_toList_iff.mp sel)
      simp only [List.length_take_of_le bound.le]
      exact ⟨e, row, by simpa using fresh, job, rule, path, good, mem, same, provides, rfl⟩

private theorem first_answer {table : Table}
    (classified : rebuild attempt source events = some table) (name : List String) :
    table.phase = .open ∧ table.reports[name]? =
      (events.find? (fun e => e.1.name == name)).map fun e => e.1.result := by
  induction events using List.reverseRecOn generalizing table with
  | nil => simp [rebuild] at classified; subst table; simp [Ingestion.ReportTable.initial]
  | append_singleton prior event ih =>
    unfold rebuild at classified; rw [List.zipIdx_append, List.foldlM_append] at classified
    cases before : rebuild attempt source prior with
    | none => unfold rebuild at before; simp [before] at classified
    | some prev =>
      obtain ⟨phase, lookup⟩ := ih before; unfold rebuild at before
      simp only [before, Option.bind_eq_bind, Option.bind_some, List.zipIdx_singleton, List.foldlM_cons, List.foldlM_nil, Nat.zero_add] at classified
      cases priorRow : prev.reports[event.1.name]? with
      | none =>
        simp [Core.selectRow, Ingestion.ReportTable.offer, phase, priorRow, Hydra.Evaluation.Phase.offerDisposition, Except.toOption] at classified
        subst table; refine ⟨rfl, ?_⟩
        by_cases same : event.1.name = name
        · subst name; rw [priorRow] at lookup; simp [List.find?_append, Option.map_eq_none_iff.mp lookup.symm]
        · simp [Std.HashMap.getElem?_insert, same, lookup, List.find?_append]
      | some old =>
        have eq : table = prev := by
          cases old <;> cases answer : event.1.result <;>
            simp [Core.selectRow, Ingestion.ReportTable.offer, phase, priorRow, answer, Hydra.Evaluation.Phase.offerDisposition, Except.toOption] at classified <;>
            split_ifs at classified <;> simp_all
        subst table; refine ⟨phase, ?_⟩
        by_cases same : event.1.name = name <;> [subst name; simp [same, lookup, List.find?_append]]
        rw [priorRow] at lookup; cases found : prior.find? (fun e => e.1.name == event.1.name) <;> simp_all [List.find?_append]

open Hydra.Controller.PositiveDiscovery (firstOrdinal check)

private theorem first_at {event : Event} {i : Nat} (row : state.cursor.received.toList[i]? = some event) :
    firstOrdinal state event.1.name = some i ↔ ∀ e ∈ state.cursor.received.toList.take i, e.1.name ≠ event.1.name := by
  obtain ⟨bound, atRow⟩ := List.getElem?_eq_some_iff.mp row
  rw [show firstOrdinal state event.1.name = state.cursor.received.toList.findIdx? (fun e => e.1.name == event.1.name) by
    rw [← List.findIdx?_toArray, Array.toArray_toList]; rfl, List.findIdx?_eq_some_iff_getElem]
  exact ⟨fun ⟨_, _, earlier⟩ e mem => let ⟨j, lt, eq⟩ := List.mem_take_iff_getElem.mp mem; eq ▸ by simpa using earlier j (Nat.lt_of_lt_of_le lt (Nat.min_le_left ..)),
    fun prior => ⟨bound, by simp [atRow], fun j h => by simpa using prior _ (List.mem_take_iff_getElem.mpr ⟨j, Nat.lt_min.mpr ⟨h, Nat.lt_trans h bound⟩, rfl⟩)⟩⟩

private theorem checked {n : List String} {i : Nat} {job : Iets.Job} {line : String}
    (result : Exact attempt source encode registry rules make note bytes events pairs state)
    (row : state.cursor.received.toList[i]? = some (⟨n, .ok job⟩, line))
    (prior : ∀ e ∈ state.cursor.received.toList.take i, e.1.name ≠ n) :
    ∃ c, check state attempt (encode source) i n = some c ∧ c.job = job := by
  obtain ⟨bound, atRow⟩ := List.getElem?_eq_some_iff.mp row
  have accepted : state.table.reports[n]? = some (.ok job) := by
    rw [(first_answer result.rebuilt n).2, ← result.received, List.find?_eq_some_iff_getElem.mpr
      ⟨by simp, i, bound, atRow, fun j h => by simpa using prior _ (List.mem_take_iff_getElem.mpr ⟨j, Nat.lt_min.mpr ⟨h, Nat.lt_trans h bound⟩, rfl⟩)⟩]; rfl
  have first := (first_at row).mpr prior
  rw [Array.getElem?_toList] at row; unfold check
  simp only [result.attemptEq, result.binding, first, ↓reduceDIte]
  split
  · rename_i same; rw [same] at row; cases row; simp [accepted]
  · simp_all

/-- At a completed open checkpoint, receipt membership together with its
returned callback is equivalent to successful positive citation, selection
and the exact evidence. A callback alone may precede a failed page gate.
Neither side requires an output path or end marker. -/
public theorem Run.receipt_iff
    (run : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (i : Nat) (name : List String) (output : String) (evidence : Evidence) :
    let item : Item Evidence := ⟨⟨attempt, name, output⟩, i, evidence⟩
    (∃ key u v w, (item, key) ∈ pairs ∧ registry.ensure item u = .ok (.registered key) v ∧ note item key v = .ok () w) ↔
    ∃ c, check state attempt (encode source) i name = some c ∧
      state.table.interpret.result.membership name = some (source, c.job) ∧
      output ∈ selectedOutputs rules name c.job ∧ evidence = make c.acceptedReport output := by
  intro item; have result := run.exact; constructor
  · rintro ⟨_, _, _, _, inPass, _⟩
    obtain ⟨_, ⟨⟨n, ans⟩, _⟩, row, first, job, rule, path, positive, member, same, provides, eq⟩ := result.first_callback inPass
    change ans = .ok job at positive; subst ans
    have hname : name = n := congrArg (·.origin.name) eq
    have hout : output = rule.output := congrArg (·.origin.selection) eq
    have hev : evidence = make ⟨attempt, source, i, n, job⟩ rule.output := by simpa [item] using congrArg (·.evidence) eq
    subst hname hout hev
    obtain ⟨c, ok, value⟩ := checked result row first
    exact ⟨c, ok, by rw [c.membership, result.input], value ▸ (mem_selectedOutputs_iff ..).mpr ⟨⟨rule, member, same, rfl⟩, path, provides⟩,
      by simp [PositiveDiscovery.Citation.acceptedReport, value, result.input]⟩
  · rintro ⟨c, _, _, chosen, eq⟩
    have row : state.cursor.received.toList[i]? = some (⟨name, .ok c.job⟩, c.line) := by rw [Array.getElem?_toList, c.received]
    have member : item ∈ pairs.map Prod.fst := by
      rw [result.order, ← result.received]; apply List.mem_flatMap.mpr
      refine ⟨(_, i), List.mem_zipIdx_iff_getElem?.mpr row, ?_⟩
      change item ∈ firstRow attempt source rules make (state.cursor.received.toList.take i) (⟨name, .ok c.job⟩, c.line)
      have absent : (state.cursor.received.toList.take i).any (fun e => e.1.name == name) = false := by simpa using (first_at row).mp c.first
      unfold firstRow; simp only [absent, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_map.mpr ⟨output, Array.mem_toList_iff.mpr chosen,
        by simp [item, List.length_take_of_le (List.getElem?_eq_some_iff.mp row).choose.le, eq, PositiveDiscovery.Citation.acceptedReport, result.input]⟩
    obtain ⟨⟨_, key⟩, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨u, v, w, ensured, returned⟩ := result.receipts _ mem; exact ⟨key, u, v, w, mem, ensured, returned⟩

/-- The first positive line at an unseen name supplies membership and
every selected receipt while the checkpoint remains open. The materializer reads
the relay at the old checkpoint and keeps its proposed notification. -/
public theorem Run.positive
    (prior : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    {start : Hydra.AuthorityPromotion.State ByteArray} {raw : Raw} {report : ByteArray}
    {name : List String} {job : Iets.Job} {line : String} {s u t : World} {page : Page} {next : Local}
    (covered : encode source :: (bytes ++ [report]) <+: start.protectedLog)
    (parsed : IetsJournal.decodeReport report = .ok (⟨name, .ok job⟩, line)) (fresh : state.table.reports[name]? = none)
    (relay : ReportRanges.History.OpenRelay start journal authority raw attempt bytes.length s u)
    (done : step (IetsJournal.reader raw) registry state 1 (fun c => selectedOutputs rules c.name c.job) make note s = .ok (.ok page) t)
    (kept : (Core.notify state page gate t).val = (next, .ok ())) :
    let seen := pairs ++ page.registrations.toList
    Run attempt source encode journal authority registry rules make note gate
      (bytes ++ [report]) (events ++ [(⟨name, .ok job⟩, line)]) seen next ∧
    next.cursor.terminal = none ∧ next.table.phase = .open ∧ next.table.interpret.result.membership name = some (source, job) ∧
    (∃ c, check next attempt (encode source) bytes.length name = some c ∧ c.job = job ∧ c.line = line) ∧
    ∀ output ∈ selectedOutputs rules name job,
      let item : Item Evidence := ⟨⟨attempt, name, output⟩, bytes.length, make ⟨attempt, source, bytes.length, name, job⟩ output⟩
      ∃ key a b d, (item, key) ∈ page.registrations.toList ∧ registry.ensure item a = .ok (.registered key) b ∧ note item key b = .ok () d := by
  intro seen; have facts := prior.exact
  have index : state.cursor.next = bytes.length := by simp [Remote.Cursor.next, facts.length, ← facts.received]
  have run := prior.push covered parsed (by unfold OpenPull; rw [facts.attemptEq, index]; exact relay) done kept
  have row : next.cursor.received.toList[bytes.length]? = some (⟨name, .ok job⟩, line) := by
    rw [run.exact.received, facts.length, List.getElem?_append_right (le_refl _)]; simp
  obtain ⟨c, valid, value⟩ := checked run.exact row (by
    rw [run.exact.received, facts.length, List.take_append_of_le_length (le_refl _), List.take_length]; exact (facts.domain name).mp fresh)
  have member := c.membership; rw [run.exact.input] at member; rw [Array.getElem?_toList, c.received] at row
  refine ⟨run, run.exact.opened, run.exact.phase, value ▸ member, ⟨c, valid, value, (Prod.mk.inj (Option.some.inj row)).2⟩, ?_⟩
  intro output selected item
  obtain ⟨key, a, b, d, inPass, calls⟩ := (run.receipt_iff bytes.length name output item.evidence).mpr
    ⟨c, valid, member, value ▸ selected, by simp [item, PositiveDiscovery.Citation.acceptedReport, run.exact.input, value]⟩
  exact ⟨key, a, b, d, (List.mem_append.mp inPass).resolve_left fun old => by
    obtain ⟨_, _, earlier, _⟩ := facts.first_callback old; simp [facts.received, facts.length] at earlier, calls⟩

/-- Even a decodable row at the right ordinal is refused before any
registration when the attempt or encoded source is crossed. -/
public theorem crossed {actual : Attempt} {binding report : ByteArray} {raw : Raw} {event : Event} {s u : World}
    (opened : state.cursor.terminal = none)
    (read : raw.readPage state.cursor.attempt state.cursor.next 1 s = .ok (.page
      ⟨actual, binding, state.cursor.next, #[⟨state.cursor.next, report⟩], none⟩) u)
    (parsed : IetsJournal.decodeReport report = .ok event) (wrong : actual ≠ state.cursor.attempt ∨ binding ≠ state.cursor.source) :
    step (IetsJournal.reader raw) registry state 1 (fun c => selectedOutputs rules c.name c.job) make note s =
      .ok (.error (.remote (if actual = state.cursor.attempt then .wrongSource else .wrongAttempt))) u := by
  have refused := poll_one (res := .error (if actual = state.cursor.attempt then .wrongSource else .wrongAttempt)) opened read parsed (by
    by_cases same : actual = state.cursor.attempt
    · simp [Remote.validatePage, opened, same, wrong.resolve_left (not_not.mpr same)]; rfl
    · simp [Remote.validatePage, opened, same]; rfl)
  unfold step Core.step; erw [EIO.bind_of_ok _ refused]; apply Triple.ok_of; set_option experimental.vcgen true in vcgen

open Hydra.Controller.ReportMaterialization.Runtime (history history_keeps)

/-- If the decoded prefix has no report at a name, even finishing that
table with a producer outcome supplies no evidence of absence. -/
public theorem Run.unseen
    (run : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (name : List String) (missing : ∀ e ∈ events, e.1.name ≠ name)
    (outcome : IetsJournal.TerminalOutcome) :
    state.table.interpret.result.discovery.lookup name = .unknown ∧
      (state.table.finish outcome).interpret.result.discovery.lookup name = .unknown := by
  simp [Ingestion.ReportTable.interpret, Ingestion.ReportTable.finish, Evaluation.Prefix.result,
    Evaluation.Prefix.discovery, Evaluation.Discovery.lookup, Evaluation.Phase.coverage,
    Evaluation.Phase.finish, run.exact.phase, (run.exact.domain name).mpr missing]

/-! ### Replay across restarted open passes -/

private theorem take_eq {α : Type} {xs ys : List α} {i : Nat}
    (pre : xs <+: ys) (inside : i < xs.length) :
    xs.take (i + 1) = ys.take (i + 1) := by
  obtain ⟨_, rfl⟩ := pre; exact (List.take_append_of_le_length inside).symm

/-- An open replay need only use applied snapshots above a cut protecting
the old source and bytes through the selected ordinal. The name, job and
original line survive exactly when the replay cursor has passed that row.
The two passes can use different routes, registries and callbacks. -/
public theorem Run.replay_citation {retry : Snapshot → Prop} {route : Option String}
    {other : Registry Attempt (List String) String Evidence} {callback : Item Evidence → Key → IO Unit}
    {notify : Progress ByteArray Id Input Provenance String Evidence → IO Unit} {rows : List ByteArray} {entries : List Event} {again : Pairs} {after : Local}
    (first : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (second : Run attempt source encode retry route other rules make callback notify rows entries again after)
    {i : Nat} {name : List String} (c : PositiveDiscovery.Citation state attempt (encode source) i name)
    (lineage : ∀ snap, retry snap → snap.source = encode source → snap.outcome = none →
      i < snap.rows.length → ∃ start, encode source :: bytes.take (i + 1) <+: start.protectedLog ∧ Applied start snap) :
    i < after.cursor.next ↔ ∃ d, check after attempt (encode source) i name = some d ∧ d.job = c.job ∧ d.line = c.line := by
  have a := first.exact; have b := second.exact
  have row : state.cursor.received.toList[i]? = some (⟨name, .ok c.job⟩, c.line) := by rw [Array.getElem?_toList, c.received]
  constructor
  · intro passed
    have bound : i < bytes.length := by rw [a.length, ← a.received]; exact (List.getElem?_eq_some_iff.mp row).choose
    have later : i < rows.length := by rw [b.length, ← b.received, Array.length_toList]; exact passed
    obtain ⟨_, snap, legal, _, _, src, pre, empty⟩ := second.applied (by intro e; simp [e] at later)
    obtain ⟨_, covered, _, _, steps, serves⟩ := lineage snap legal src empty (lt_of_lt_of_le later pre.length_le)
    obtain ⟨more, eq⟩ := covered.trans (AuthorityPromotion.State.served_prefix_of_steps steps serves)
    have same : bytes.take (i + 1) = rows.take (i + 1) := by
      rw [take_eq pre later, ← take_eq ⟨more, (List.cons.inj eq).2⟩ (by simp [bound] : i < (bytes.take (i + 1)).length)]; simp
    have sameRows : state.cursor.received.toList.take (i + 1) = after.cursor.received.toList.take (i + 1) := by
      rw [a.received, b.received]; apply (List.map_inj_right (fun _ _ => Except.ok.inj (ε := String))).mp
      rw [List.map_take, List.map_take, ← a.decoded, ← b.decoded, ← List.map_take, ← List.map_take, same]
    have found : after.cursor.received.toList[i]? = some (⟨name, .ok c.job⟩, c.line) := by
      simpa [List.getElem?_take, row] using congrArg (·[i]?) sameRows.symm
    have prefixEq : List.take i after.cursor.received.toList = List.take i state.cursor.received.toList := by
      simpa [List.take_take] using congrArg (List.take i) sameRows.symm
    obtain ⟨d, ok, job⟩ := checked b found (by rw [prefixEq]; exact (first_at row).mp c.first)
    rw [Array.getElem?_toList, d.received] at found; exact ⟨d, ok, job, (Prod.mk.inj (Option.some.inj found)).2⟩
  · rintro ⟨d, _⟩; exact (Array.getElem?_eq_some_iff.mp d.received).choose

/-- Compare two checked inventories containing the respective receipts for
this selection. If the later inventory extends the first, the restarted
pass returns the original item and key precisely when it reaches that row.
This concerns membership. Repeated selections can repeat the callback. -/
public theorem Run.replay_receipt [DecidableEq Evidence] {retry : Snapshot → Prop} {route : Option String}
    {other : Registry Attempt (List String) String Evidence} {callback : Item Evidence → Key → IO Unit}
    {notify : Progress ByteArray Id Input Provenance String Evidence → IO Unit} {rows : List ByteArray} {entries : List Event} {again : Pairs} {after : Local}
    (first : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (second : Run attempt source encode retry route other rules make callback notify rows entries again after)
    {i : Nat} {name : List String} {output : String} {evidence : Evidence} {key : Key} {lower upper : UInt64} {before current : Array (Item Evidence × Key)}
    (extendsInventory : Inventory.continues lower upper before current = true)
    (lineage : ∀ snap, retry snap → snap.source = encode source → snap.outcome = none →
      i < snap.rows.length → ∃ start, encode source :: bytes.take (i + 1) <+: start.protectedLog ∧ Applied start snap) :
    let item : Item Evidence := ⟨⟨attempt, name, output⟩, i, evidence⟩
    (item, key) ∈ pairs → (item, key) ∈ before → (∀ k, (item, k) ∈ again → (item, k) ∈ current) →
    ∀ k, (item, k) ∈ again ↔ i < after.cursor.next ∧ k = key := by
  intro item old saved observed
  have same (k : Key) (seen : (item, k) ∈ again) : k = key := by
    obtain ⟨model, _, prior, valid, _, done⟩ := Inventory.explains_receipt extendsInventory item k (observed k seen)
    rw [(history model prior).ensure_replay _ item key (history_keeps model prior _ _ ((Inventory.check_exact valid item key).mpr saved))] at done
    exact (Hydra.Realization.Registration.Result.registered.inj (Prod.mk.inj done).1).symm
  intro k; constructor
  · intro seen; obtain ⟨_, _, row, _⟩ := second.exact.first_callback seen
    exact ⟨by simpa [Remote.Cursor.next, item] using (List.getElem?_eq_some_iff.mp row).choose, same k seen⟩
  · rintro ⟨passed, rfl⟩
    obtain ⟨u, v, w, called, returned⟩ := first.exact.receipts _ old
    obtain ⟨c, _, _, selected, eq⟩ := (first.receipt_iff i name output evidence).mp ⟨_, u, v, w, old, called, returned⟩
    obtain ⟨d, ok, job, _⟩ := (first.replay_citation second c lineage).mp passed
    obtain ⟨k', _, _, _, member, _⟩ := (second.receipt_iff i name output evidence).mpr
      ⟨d, ok, by rw [d.membership, second.exact.input], job ▸ selected,
        by rw [eq]; simp [PositiveDiscovery.Citation.acceptedReport, first.exact.input, second.exact.input, job]⟩
    exact same k' member ▸ member

/-- Identical evidence replayed to two independent registries with disjoint
allocation ranges need not recover the same key. -/
public theorem independent_registries [DecidableEq Evidence] (item : Item Evidence) :
    let fresh := @Hydra.Realization.Registration.State.empty Attempt (List String) String Evidence
    ((fresh 1).ensure 2 item).1 = .registered ⟨1, 0⟩ ∧ ((fresh 2).ensure 3 item).1 = .registered ⟨2, 0⟩ := ⟨rfl, rfl⟩

/-- Protection through the cited position suffices to recover the
positive membership from two open passes. Only the common payload cut
and its length are supplied. Equality with the consumed bytes follows
from the last applied page of the original pass. -/
public theorem Run.replay_membership {retry : Snapshot → Prop} {route : Option String}
    {other : Registry Attempt (List String) String Evidence} {callback : Item Evidence → Key → IO Unit}
    {notify : Progress ByteArray Id Input Provenance String Evidence → IO Unit} {rows : List ByteArray} {entries : List Event} {again : Pairs} {after : Local}
    (first : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (second : Run attempt source encode retry route other rules make callback notify rows entries again after)
    {i : Nat} {name : List String} (c : PositiveDiscovery.Citation state attempt (encode source) i name) {cut : Hydra.AuthorityPromotion.State ByteArray}
    (original : ∀ snap, journal snap → Applied cut snap) (replacement : ∀ snap, retry snap → Applied cut snap) (protectedRow : i + 1 < cut.protectedLog.length) :
    i < after.cursor.next ↔ after.table.interpret.result.membership name = some (source, c.job) ∧
      ∃ d, check after attempt (encode source) i name = some d ∧ d.job = c.job ∧ d.line = c.line ∧ d.acceptedReport = c.acceptedReport := by
  have bound : i < bytes.length := by rw [first.exact.length, ← first.exact.received, Array.length_toList]; exact (Array.getElem?_eq_some_iff.mp c.received).choose
  obtain ⟨_, snap, legal, _, _, src, pre, _⟩ := first.applied (by intro e; simp [e] at bound)
  obtain ⟨_, _, steps, served⟩ := original snap legal
  have through : encode source :: bytes.take (i + 1) <+: cut.protectedLog := by
    have eq := (take_eq (List.cons_prefix_cons.mpr ⟨src.symm, pre⟩) (i := i + 1) (by simpa using bound)).trans (take_eq (AuthorityPromotion.State.served_prefix_of_steps steps served) protectedRow).symm
    change (encode source :: bytes).take (i + 1 + 1) <+: _; rw [eq]; exact List.take_prefix ..
  rw [first.replay_citation second c (fun a h _ _ _ => ⟨cut, through, replacement a h⟩)]
  exact ⟨fun ⟨d, checked, value, line⟩ => ⟨by rw [d.membership, value, second.exact.input], d, checked, value, line, by simp [PositiveDiscovery.Citation.acceptedReport, value, first.exact.input, second.exact.input]⟩,
    fun ⟨_, d, valid, job, line, _⟩ => ⟨d, valid, job, line⟩⟩

end Pass

end Hydra.Controller.ReportMaterialization.Streaming