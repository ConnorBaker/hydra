module

public import Hydra.Controller.ReportMaterialization.Streaming
import all Hydra.Controller.ReportMaterialization.Streaming
import all Hydra.Controller.ReportMaterialization.Runtime
import all Hydra.Controller.ReportMaterialization.Core
import all Hydra.Controller.ReportMaterialization
import all Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix
import all Hydra.Evaluator.Ingestion
import all Hydra.Evaluator.Remote
import all Hydra.Denotation.EvaluationIngestion
import all Hydra.Evaluator.IetsJournal

/-! Replay from zero over any finite run of open one-report pages.
Each step supplies a range conversation with the relay and storage premises
of OpenPull. Its protection cut must cover the consumed bytes as well as
the new row. The caller fixes the producer's rules and evidence builder.
Steps connect through the checkpoint that survives the notification gate.
IO tokens order actions within a page. The relation leaves other actions
between pages unspecified. -/

namespace Hydra.Controller.ReportMaterialization.Streaming

open Hydra.Completion (Key)
open Hydra.Controller.RealizationHandoff (Registry)
open Hydra.Controller.NamedEvaluationMaterialization (Rule selectedOutputs Item)
open Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix (advance)
open Hydra.Evaluator
open Hydra.Evaluator.Journal (Attempt ReportAt)
open Hydra.Controller.ReportMaterialization.Runtime
open Hydra.Evaluator.Grpc.ReportRanges.History (Snapshot protected_pull Applied)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Raw" => Journal.Reader ByteArray ByteArray ByteArray
local notation "Event" => Iets.Report × String

variable {Id Input Provenance Evidence : Type}
local notation "Page" => Progress ByteArray Id Input Provenance String Evidence
local notation "Citation" => AcceptedReport Id Input Provenance
local notation "Writer" => Registry Attempt (List String) String Evidence
local notation "Note" => Item Evidence → Key → IO Unit
local notation "Local" => State ByteArray Id Input Provenance
local notation "InputView" => Hydra.Evaluation.InputObservation Id Input Provenance
local notation "Pairs" => List (Item Evidence × Key)
local notation "Table" => Ingestion.ReportTable Id Input Provenance Iets.Job Iets.Diagnostic IetsJournal.TerminalOutcome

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
  simp only [intents, List.zipIdx_append, List.flatMap_append, List.zipIdx_singleton,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add,
    List.take_append_of_le_length (le_refl events.length), List.take_length]
  congr 1
  apply List.flatMap_congr
  rintro ⟨x, i⟩ mem
  have bound := (List.mem_zipIdx mem).2.1
  rw [List.take_append_of_le_length (by omega : i ≤ events.length)]

variable {attempt source rules make}
private theorem first_row {prior next : Table} {event : Event} {selected : Option Citation}
    {events : List Event}
    (phase : prior.phase = .open)
    (input : prior.source = source)
    (domain : ∀ n, prior.reports[n]? = none ↔ ∀ e ∈ events, e.1.name ≠ n)
    (ok : Core.selectRow observeJob attempt prior ⟨events.length, interpret event⟩ = .ok (next, selected)) :
    requests (choose rules) make selected = firstRow attempt source rules make events event := by
  have seen : events.any (fun e => e.1.name == event.1.name) = false ↔
      prior.reports[event.1.name]? = none := by
    rw [domain]
    simp
  unfold firstRow
  cases sel : selected with
  | some c =>
    rw [sel] at ok
    obtain ⟨_, absent, job, good, cited⟩ :=
      (Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.cited_iff ..).mp ⟨next, ok⟩
    simp only [interpret] at absent good cited
    rw [seen.mpr absent, cited, good, input]
    rfl
  | none =>
    rw [sel] at ok
    by_cases new : prior.reports[event.1.name]? = none
    · rw [seen.mpr new]
      simp [Core.selectRow, interpret, Ingestion.ReportTable.offer, phase, new,
        Hydra.Evaluation.Phase.offerDisposition] at ok
      cases h : event.1.result <;> simp_all [Except.toOption, requests]
    · simp [Bool.eq_true_of_not_eq_false (mt seen.mp new), requests]

/-- A completed local checkpoint sequence. Each gate either returned
normally or skipped an empty batch. Consumption starts at ordinal zero. The predicate
does not require a single serving epoch, a sealed journal or uninterrupted
execution of the enclosing polling loop. -/
public inductive Run (attempt : Attempt) (source : InputView) (encode : InputView → ByteArray)
    (journal : Snapshot → Prop) (authority : Option String)
    (registry : Writer) (rules : Array Rule) (make : Citation → String → Evidence)
    (note : Note) (gate : Page → IO Unit) :
    List ByteArray → List Event → Pairs → Local → Prop where
  /-- No rows consumed and no calls made. -/
  | initial : Run attempt source encode journal authority registry rules make note gate
      [] [] [] (State.initial attempt source encode)
  /-- The new protected prefix includes every earlier report in order.
  The successful step uses the exact prior checkpoint and the next
  checkpoint comes from its actual notification gate. -/
  | push {bytes events pairs prior raw start report event s u t page next}
      (earlier : Run attempt source encode journal authority registry rules make note gate
        bytes events pairs prior)
      (covered : encode source :: (bytes ++ [report]) <+: start.protectedLog)
      (decoded : IetsJournal.decodeReport report = .ok event)
      (observed : OpenPull start journal authority raw prior.cursor s u)
      (done : step (IetsJournal.reader raw) registry prior 1
        (fun c => selectedOutputs rules c.name c.job) make note s = .ok (.ok page) t)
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
@[expose] public def rebuild (attempt : Attempt) (source : InputView) (events : List Event) :
    Option Table :=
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

private theorem rounds_returned {u t : Token}
    (rounds : Rounds registry note u pairs t) :
    ∀ p ∈ pairs, ∃ u v w, registry.ensure p.1 u = .ok (.registered p.2) v ∧
      note p.1 p.2 v = .ok () w := by
  induction rounds with
  | nil => simp
  | push _ called returned ih =>
    intro p hp
    rcases List.mem_append.mp hp with prev | last
    · exact ih _ prev
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨_, _, _, called, returned⟩

private theorem extend {start : Hydra.AuthorityPromotion.State ByteArray} {raw : Raw}
    {report : ByteArray} {event : Event} {s u t : Token} {page : Page} {next : Local}
    (before : Exact attempt source encode registry rules make note bytes events pairs state)
    (covered : encode source :: (bytes ++ [report]) <+: start.protectedLog)
    (decoded : IetsJournal.decodeReport report = .ok event)
    (observed : OpenPull start journal authority raw state.cursor s u)
    (done : step (IetsJournal.reader raw) registry state 1
      (fun c => selectedOutputs rules c.name c.job) make note s = .ok (.ok page) t)
    (kept : (Core.notify state page gate t).val = (next, .ok ())) :
    Exact attempt source encode registry rules make note (bytes ++ [report]) (events ++ [event])
      (pairs ++ page.registrations.toList) next := by
  have same : page.state = next := by
    rcases notify_result state page gate t with ⟨value, _⟩ | ⟨_, _, _, value⟩
    · exact (Prod.mk.inj (value.symm.trans kept)).1
    · rw [kept] at value; cases value
  subst next
  have index : state.cursor.next = events.length := by
    simp [Remote.Cursor.next, ← before.received]
  obtain ⟨_, r, _, _, _, _, _, _, _, _, p, _, att, ordinal, wire, store, ok, read, unmarked⟩ := observed
  have stored : (bytes ++ [report])[r.ordinal]? = some report := by
    rw [ordinal, index, ← before.length, List.getElem?_append_right (le_refl _)]
    simp
  obtain ⟨_, snap, _, _, _, _, _, eq⟩ := protected_pull covered stored wire store ok
  rw [att, ordinal, ← before.binding] at eq
  cases eq
  rw [show snap.terminal = none from unmarked] at read
  have poll := open_poll read decoded before.opened
  unfold step at done
  obtain ⟨progress, token, table, polled, folded, rounds, cursor, applied⟩ :=
    step_returns interpret observeJob registry (choose rules) make note _ _ _ _ done
  rw [poll] at polled
  cases polled
  change page.state.table = table at applied
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at folded
  change appendRow interpret observeJob state.cursor.attempt (choose rules) make (state.table, [])
    ⟨state.cursor.next, event⟩ = some (table, page.registrations.toList.map Prod.fst) at folded
  rw [index, before.attemptEq] at folded
  unfold appendRow at folded
  cases selected : Core.selectRow observeJob attempt state.table ⟨events.length, interpret event⟩ with
  | error => simp [selected, Except.toOption] at folded
  | ok val =>
    obtain ⟨tab, cited⟩ := val
    simp [selected, Except.toOption] at folded
    obtain ⟨rfl, items⟩ := folded
    obtain ⟨phase, input, _⟩ := advance selected before.phase []
    refine ⟨by simp [before.decoded, decoded], ?_, by simp [before.length], by rw [cursor]; exact before.attemptEq,
      by rw [cursor]; exact before.binding, by simp [cursor, before.received], by rw [cursor],
      by rw [applied, input, before.input], by rw [applied, phase], ?_, ?_, ?_⟩
    · have prior := before.rebuilt
      unfold rebuild at prior ⊢
      rw [List.zipIdx_append, List.foldlM_append, prior, applied]
      unfold interpret at selected
      simp [selected, Except.toOption]
    · intro n
      rw [applied, (advance selected before.phase n).2.2, before.domain]
      simp only [List.forall_mem_append, List.forall_mem_singleton, interpret]
    · rw [List.map_append, before.order, intents_append, ← items,
        first_row before.phase before.input before.domain selected]
    · intro p hp
      rcases List.mem_append.mp hp with old | fresh
      · exact before.receipts p old
      · exact rounds_returned rounds p fresh

/-- Apply the real poll, classifier, receipt loop and notification
gate repeatedly. Recover the full checkpoint and ordered intent sequence. -/
public theorem Run.exact
    (run : Run attempt source encode journal authority registry rules make note gate bytes events pairs state) :
    Exact attempt source encode registry rules make note bytes events pairs state := by
  induction run with
  | initial =>
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, by simp⟩
    simp [State.initial, Core.State.initial, Ingestion.ReportTable.initial]
  | push _ covered decoded observed done kept ih =>
    exact extend ih covered decoded observed done kept

/-- Two completed passes over the same protected bytes reconstruct the
same checkpoint and ordered intents. The readers, registration authorities
and callbacks may differ. Key equality requires separate registry evidence. -/
public theorem Run.replay {other : Writer} {callback : Note} {notify : Page → IO Unit}
    {entries : List Event} {again : Pairs} {after : Local}
    (first : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (second : Run attempt source encode journal authority other rules make callback notify bytes entries again after) :
    events = entries ∧ state = after ∧ pairs.map Prod.fst = again.map Prod.fst := by
  have a := first.exact
  have b := second.exact
  have eq : events = entries := (List.map_inj_right (fun _ _ => Except.ok.inj)).mp
    (a.decoded.symm.trans b.decoded)
  subst entries
  refine ⟨rfl, ?_, a.order.trans b.order.symm⟩
  have table := Option.some.inj (a.rebuilt.symm.trans b.rebuilt)
  have sameAttempt := a.attemptEq.trans b.attemptEq.symm
  have sameSource := a.binding.trans b.binding.symm
  have sameTerminal := a.opened.trans b.opened.symm
  have sameRows := Array.toList_inj.mp (a.received.trans b.received.symm)
  rcases state with ⟨⟨_,_,_,_⟩,_⟩
  rcases after with ⟨⟨_,_,_,_⟩,_⟩
  cases sameAttempt
  cases sameSource
  cases sameTerminal
  cases sameRows
  cases table
  rfl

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
  | @push bytes events pairs prior raw start report event s u t page next earlier covered decoded observed done kept =>
    have facts := earlier.exact
    have index : prior.cursor.next = bytes.length := by
      simp [Remote.Cursor.next, facts.length, ← facts.received]
    have stored : (bytes ++ [report])[prior.cursor.next]? = some report := by
      rw [index, List.getElem?_append_right (le_refl _)]
      simp
    obtain ⟨⟨snap, legal, applied, src, prefixRows, empty⟩, _⟩ := observed.poll
      (by rw [facts.binding]; exact covered) stored decoded facts.opened
    exact ⟨start, snap, legal, applied, covered, src.trans facts.binding, prefixRows, empty⟩

/-- Keeping only the length and final report loses the original
citation. Replacing a matching first answer with an unrelated diagnostic
moves the selected output to the second ordinal. -/
public theorem changed_prefix (attempt : Attempt) (source : InputView) (rules : Array Rule)
    (make : Citation → String → Evidence) (event other : Event) (job : Iets.Job)
    (good : event.1.result = .ok job)
    (different : other.1.name ≠ event.1.name)
    (diagnostic : ∃ cause, other.1.result = .error cause)
    (output : String) (selected : selectedOutputs rules event.1.name job = #[output]) :
    (intents attempt source rules make [event, event]).map (·.ordinal) = [0] ∧
    (intents attempt source rules make [other, event]).map (·.ordinal) = [1] := by
  obtain ⟨cause, error⟩ := diagnostic
  have replay := intents_append attempt source rules make [event] event
  have fresh := intents_append attempt source rules make [other] event
  simp only [List.cons_append, List.nil_append] at replay fresh
  rw [replay, fresh]
  simp [intents, firstRow, good, different, error, selected]

open Hydra.Controller.NamedEvaluationMaterialization (mem_selectedOutputs_iff)

/-- Each returned pair identifies the first row at its name, an actual
matching rule and output, and the original evidence. A known output path
is unnecessary. -/
public theorem Exact.first_callback {item : Item Evidence} {key : Key}
    (result : Exact attempt source encode registry rules make note bytes events pairs state)
    (entry : (item,key) ∈ pairs) :
    (∃ u v w, registry.ensure item u = .ok (.registered key) v ∧ note item key v = .ok () w) ∧
    ∃ event : Event, state.cursor.received.toList[item.ordinal]? = some event ∧
      (∀ earlier ∈ state.cursor.received.toList.take item.ordinal, earlier.1.name ≠ item.origin.name) ∧
      ∃ job rule path, event.1.result = .ok job ∧ rule ∈ rules ∧
        rule.name = event.1.name ∧ (rule.output,path) ∈ job.outputs ∧
        item = ⟨⟨attempt, event.1.name, rule.output⟩, item.ordinal,
          make ⟨attempt,source,item.ordinal,event.1.name,job⟩ rule.output⟩ := by
  refine ⟨result.receipts _ entry, ?_⟩
  rw [result.received]
  have member : item ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨_, entry, rfl⟩
  rw [result.order, intents] at member
  obtain ⟨⟨e,i⟩, index, chosen⟩ := List.mem_flatMap.mp member
  have row : events[i]? = some e := List.mem_zipIdx_iff_getElem?.mp index
  have bound : i < events.length := (List.getElem?_eq_some_iff.mp row).choose
  change item ∈ firstRow attempt source rules make (events.take i) e at chosen
  unfold firstRow at chosen
  split at chosen
  · contradiction
  · rename_i fresh
    cases good : e.1.result with
    | error err => rw [good] at chosen; contradiction
    | ok job =>
      rw [good] at chosen
      obtain ⟨output, sel, rfl⟩ := List.mem_map.mp chosen
      obtain ⟨⟨rule, mem, same, rfl⟩, path, provides⟩ :=
        (mem_selectedOutputs_iff ..).mp (Array.mem_toList_iff.mp sel)
      simp only [List.length_take_of_le bound.le]
      refine ⟨e,row,?_,job,rule,path,good,mem,same,provides,rfl⟩
      simpa using fresh
end Hydra.Controller.ReportMaterialization.Streaming
