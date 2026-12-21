module

public import HydraQueueLaws.Registry.PositiveDiscovery
import all HydraQueueLaws.Registry.PositiveDiscovery
public import HydraQueueSQLiteLaws.ReportMaterialization.Streaming
import all HydraQueueSQLiteLaws.ReportMaterialization.Streaming
public import HydraQueueLaws.Registry.ReportMaterialization.Recovery
public import HydraFoundationProof.WP
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueue.ReportMaterialization.Core
import all HydraQueue.ReportMaterialization
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.OpenPrefix
import all HydraIngestion.Ingestion
import all HydraIngestion.Remote
import all HydraIngestion.EvaluationIngestion
import all HydraEvaluation.IetsJournal.Reader
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryLaws.Protocol.ReportMaterialization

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
open Hydra.Evaluator.Remote.PageHistory (Snapshot Applied)
open Hydra.Evaluator.ReportRanges.History (protected_pull)
open Hydra.WP Std.WP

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
  congr 1; apply List.flatMap_congr
  rintro ⟨x, i⟩ mem
  rw [List.take_append_of_le_length (by have := (List.mem_zipIdx mem).2.1; omega : i ≤ events.length)]

variable {attempt source rules make}
private theorem first_row {prior next : Table} {event : Event} {selected : Option Citation}
    {events : List Event}
    (phase : prior.phase = .open)
    (input : prior.source = source)
    (domain : ∀ n, prior.reports[n]? = none ↔ ∀ e ∈ events, e.1.name ≠ n)
    (ok : Core.selectRow observeJob attempt prior ⟨events.length, interpret event⟩ = .ok (next, selected)) :
    requests (choose rules) make selected = firstRow attempt source rules make events event := by
  have seen : events.any (fun e => e.1.name == event.1.name) = false ↔ prior.reports[event.1.name]? = none := by
    rw [domain]; simp
  unfold firstRow
  cases sel : selected with
  | some c =>
    rw [sel] at ok
    obtain ⟨_, absent, job, good, cited⟩ :=
      (Hydra.Controller.NamedEvaluationMaterialization.OpenPrefix.cited_iff ..).mp ⟨next, ok⟩
    simp only [interpret] at absent good cited
    rw [seen.mpr absent, cited, good, input]; rfl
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

private theorem rounds_returned {u t : World}
    (rounds : Rounds registry note u pairs t) :
    ∀ p ∈ pairs, ∃ u v w, registry.ensure p.1 u = .ok (.registered p.2) v ∧
      note p.1 p.2 v = .ok () w := by
  induction rounds with
  | nil => simp
  | push _ called returned ih =>
    intro p hp
    rcases List.mem_append.mp hp with prev | last
    · exact ih _ prev
    · obtain rfl := List.mem_singleton.mp last; exact ⟨_, _, _, called, returned⟩

private theorem extend {start : Hydra.AuthorityPromotion.State ByteArray} {raw : Raw}
    {report : ByteArray} {event : Event} {s u t : World} {page : Page} {next : Local}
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
  have index : state.cursor.next = events.length := by simp [Remote.Cursor.next, ← before.received]
  obtain ⟨_, r, _, _, _, _, _, _, _, _, p, _, att, ordinal, wire, store, ok, read, unmarked⟩ := observed
  have stored : (bytes ++ [report])[r.ordinal]? = some report := by
    rw [ordinal, index, ← before.length, List.getElem?_append_right (le_refl _)]; simp
  obtain ⟨_, snap, _, _, _, _, _, eq⟩ := protected_pull covered stored wire store ok
  rw [att, ordinal, ← before.binding] at eq; cases eq
  rw [show snap.terminal = none from unmarked] at read
  have poll := open_poll read decoded before.opened
  unfold step at done
  obtain ⟨progress, token, table, polled, folded, rounds, cursor, applied⟩ :=
    step_returns interpret observeJob registry (choose rules) make note _ _ _ _ done
  rw [poll] at polled; cases polled
  change page.state.table = table at applied
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at folded
  change appendRow interpret observeJob state.cursor.attempt (choose rules) make (state.table, [])
    ⟨state.cursor.next, event⟩ = some (table, page.registrations.toList.map Prod.fst) at folded
  rw [index, before.attemptEq] at folded; unfold appendRow at folded
  cases selected : Core.selectRow observeJob attempt state.table ⟨events.length, interpret event⟩ with
  | error => simp [selected, Except.toOption] at folded
  | ok val =>
    obtain ⟨tab, cited⟩ := val; simp [selected, Except.toOption] at folded
    obtain ⟨rfl, items⟩ := folded; obtain ⟨phase, input, _⟩ := advance selected before.phase []
    refine ⟨by simp [before.decoded, decoded], ?_, by simp [before.length], by rw [cursor]; exact before.attemptEq,
      by rw [cursor]; exact before.binding, by simp [cursor, before.received], by rw [cursor],
      by rw [applied, input, before.input], by rw [applied, phase], ?_, ?_, ?_⟩
    · have prior := before.rebuilt
      unfold rebuild at prior ⊢
      rw [List.zipIdx_append, List.foldlM_append, prior, applied]
      unfold interpret at selected; simp [selected, Except.toOption]
    · intro n
      rw [applied, (advance selected before.phase n).2.2, before.domain]
      simp only [List.forall_mem_append, List.forall_mem_singleton, interpret]
    · rw [List.map_append, before.order, intents_append, ← items, first_row before.phase before.input before.domain selected]
    · intro p hp; rcases List.mem_append.mp hp with old | fresh
      · exact before.receipts p old
      · exact rounds_returned rounds p fresh

/-- Apply the real poll, classifier, receipt loop and notification
gate repeatedly. Recover the full checkpoint and ordered intent sequence. -/
public theorem Run.exact
    (run : Run attempt source encode journal authority registry rules make note gate bytes events pairs state) :
    Exact attempt source encode registry rules make note bytes events pairs state := by
  induction run with
  | initial =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [State.initial, Core.State.initial, Ingestion.ReportTable.initial], rfl, by simp⟩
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
  have eq : events = entries := (List.map_inj_right (fun _ _ => Except.ok.inj)).mp (a.decoded.symm.trans b.decoded)
  subst entries
  refine ⟨rfl, ?_, a.order.trans b.order.symm⟩
  have h1 := a.attemptEq.trans b.attemptEq.symm; have h2 := a.binding.trans b.binding.symm
  have h3 := a.opened.trans b.opened.symm; have h4 := Array.toList_inj.mp (a.received.trans b.received.symm)
  have h5 := Option.some.inj (a.rebuilt.symm.trans b.rebuilt)
  rcases state with ⟨⟨_,_,_,_⟩,_⟩; rcases after with ⟨⟨_,_,_,_⟩,_⟩
  cases h1; cases h2; cases h3; cases h4; cases h5; rfl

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
    have index : prior.cursor.next = bytes.length := by simp [Remote.Cursor.next, facts.length, ← facts.received]
    have stored : (bytes ++ [report])[prior.cursor.next]? = some report := by
      rw [index, List.getElem?_append_right (le_refl _)]; simp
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
  rw [replay, fresh]; simp [intents, firstRow, good, different, error, selected]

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
  refine ⟨result.receipts _ entry, ?_⟩; rw [result.received]
  have member : item ∈ pairs.map Prod.fst := List.mem_map.mpr ⟨_, entry, rfl⟩
  rw [result.order, intents] at member
  obtain ⟨⟨e,i⟩, index, chosen⟩ := List.mem_flatMap.mp member
  have row : events[i]? = some e := List.mem_zipIdx_iff_getElem?.mp index
  have bound : i < events.length := (List.getElem?_eq_some_iff.mp row).choose
  change item ∈ firstRow attempt source rules make (events.take i) e at chosen
  unfold firstRow at chosen; split at chosen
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
      obtain ⟨phase, lookup⟩ := ih before
      unfold rebuild at before
      simp only [before, Option.bind_eq_bind, Option.bind_some, List.zipIdx_singleton,
        List.foldlM_cons, List.foldlM_nil, Nat.zero_add] at classified
      cases priorRow : prev.reports[event.1.name]? with
      | none =>
        simp [Core.selectRow, Ingestion.ReportTable.offer, phase, priorRow,
          Hydra.Evaluation.Phase.offerDisposition, Except.toOption] at classified
        subst table; refine ⟨rfl, ?_⟩
        by_cases same : event.1.name = name
        · subst name
          rw [priorRow] at lookup
          simp [List.find?_append, Option.map_eq_none_iff.mp lookup.symm]
        · simp [Std.HashMap.getElem?_insert, same, lookup, List.find?_append]
      | some old =>
        have eq : table = prev := by
          cases old <;> cases answer : event.1.result <;>
            simp [Core.selectRow, Ingestion.ReportTable.offer, phase, priorRow, answer,
              Hydra.Evaluation.Phase.offerDisposition, Except.toOption] at classified <;>
            split_ifs at classified <;> simp_all
        subst table; refine ⟨phase, ?_⟩
        by_cases same : event.1.name = name
        · subst name
          rw [priorRow] at lookup
          cases found : prior.find? (fun e => e.1.name == event.1.name) <;>
            simp [List.find?_append, found, priorRow] at lookup ⊢
          exact lookup
        · simp [same, lookup, List.find?_append]

open Hydra.Controller.PositiveDiscovery (firstOrdinal check)

private theorem first_at {event : Event} {i : Nat}
    (row : state.cursor.received.toList[i]? = some event) :
    firstOrdinal state event.1.name = some i ↔
      ∀ e ∈ state.cursor.received.toList.take i, e.1.name ≠ event.1.name := by
  obtain ⟨bound, atRow⟩ := List.getElem?_eq_some_iff.mp row
  have asList : firstOrdinal state event.1.name =
      state.cursor.received.toList.findIdx? (fun e => e.1.name == event.1.name) := by
    rw [← List.findIdx?_toArray, Array.toArray_toList]; rfl
  rw [asList, List.findIdx?_eq_some_iff_getElem]
  constructor
  · rintro ⟨_, _, earlier⟩ e mem
    obtain ⟨j, lt, rfl⟩ := List.mem_take_iff_getElem.mp mem
    simpa using earlier j (Nat.lt_of_lt_of_le lt (Nat.min_le_left ..))
  · intro prior
    refine ⟨bound, by simp [atRow], fun j h => ?_⟩
    simpa using prior _ (List.mem_take_iff_getElem.mpr ⟨j, Nat.lt_min.mpr ⟨h, Nat.lt_trans h bound⟩, rfl⟩)

private theorem checked {n : List String} {i : Nat} {job : Iets.Job} {line : String}
    (result : Exact attempt source encode registry rules make note bytes events pairs state)
    (row : state.cursor.received.toList[i]? = some (⟨n, .ok job⟩, line))
    (prior : ∀ e ∈ state.cursor.received.toList.take i, e.1.name ≠ n) :
    ∃ c, check state attempt (encode source) i n = some c ∧ c.job = job := by
  have first : firstOrdinal state n = some i := (first_at row).mpr prior
  have accepted : state.table.reports[n]? = some (.ok job) := by
    rw [(first_answer result.rebuilt n).2, ← result.received]
    obtain ⟨bound, atRow⟩ := List.getElem?_eq_some_iff.mp row
    have found : state.cursor.received.toList.find? (fun e => e.1.name == n) = some (⟨n, .ok job⟩, line) := by
      refine List.find?_eq_some_iff_getElem.mpr ⟨by simp, i, bound, atRow, fun j h => ?_⟩
      simpa using prior _ (List.mem_take_iff_getElem.mpr ⟨j, Nat.lt_min.mpr ⟨h, Nat.lt_trans h bound⟩, rfl⟩)
    rw [found]; rfl
  rw [Array.getElem?_toList] at row; unfold check
  simp only [dite_eq_left result.attemptEq.symm, dite_eq_left result.binding.symm, dite_eq_left first]
  split
  · rename_i actual value text same
    rw [same] at row; cases row; rw [dite_eq_left accepted]; exact ⟨_, rfl, rfl⟩
  · grind

/-- At a completed open checkpoint, receipt membership together with its
returned callback is equivalent to successful positive citation, selection
and the exact evidence. A callback alone may precede a failed page gate.
Neither side requires an output path or end marker. -/
public theorem Run.receipt_iff
    (run : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (i : Nat) (name : List String) (output : String) (evidence : Evidence) :
    let item : Item Evidence := ⟨⟨attempt, name, output⟩, i, evidence⟩
    (∃ key u v w, (item, key) ∈ pairs ∧ registry.ensure item u = .ok (.registered key) v ∧
      note item key v = .ok () w) ↔
    ∃ c, check state attempt (encode source) i name = some c ∧
      state.table.interpret.result.membership name = some (source, c.job) ∧
      output ∈ selectedOutputs rules name c.job ∧ evidence = make c.acceptedReport output := by
  intro item; have result := run.exact
  constructor
  · rintro ⟨key, _, _, _, inPass, _⟩
    obtain ⟨_, ⟨⟨n, ans⟩, line⟩, row, first, job, rule, path, positive, member, same, provides, eq⟩ :=
      result.first_callback inPass
    change ans = .ok job at positive; subst ans
    change (⟨⟨attempt, name, output⟩, i, evidence⟩ : Item Evidence) =
      ⟨⟨attempt, n, rule.output⟩, i, make ⟨attempt,source,i,n,job⟩ rule.output⟩ at eq
    cases eq
    obtain ⟨c, ok, value⟩ := checked result row first
    refine ⟨c, ok, by rw [c.membership, result.input], ?_, by simp [PositiveDiscovery.Citation.acceptedReport, value, result.input]⟩
    rw [value]; exact (mem_selectedOutputs_iff ..).mpr ⟨⟨rule, member, same, rfl⟩, path, provides⟩
  · rintro ⟨c, _, _, chosen, eq⟩
    have row : state.cursor.received.toList[i]? = some (⟨name, .ok c.job⟩, c.line) := by
      rw [Array.getElem?_toList, c.received]
    have fresh : ∀ e ∈ state.cursor.received.toList.take i, e.1.name ≠ name := (first_at row).mp c.first
    have member : item ∈ pairs.map Prod.fst := by
      rw [result.order, ← result.received]; apply List.mem_flatMap.mpr
      refine ⟨(_,i), List.mem_zipIdx_iff_getElem?.mpr row, ?_⟩
      change item ∈ firstRow attempt source rules make (state.cursor.received.toList.take i) (⟨name, .ok c.job⟩, c.line)
      have absent : (state.cursor.received.toList.take i).any (fun e => e.1.name == name) = false := by simpa using fresh
      unfold firstRow; simp only [absent, Bool.false_eq_true, ↓reduceIte]
      apply List.mem_map.mpr; refine ⟨output, Array.mem_toList_iff.mpr chosen, ?_⟩
      have bound := (List.getElem?_eq_some_iff.mp row).choose
      simp [item, List.length_take_of_le bound.le, eq, PositiveDiscovery.Citation.acceptedReport, result.input]
    obtain ⟨⟨intent, key⟩, mem, rfl⟩ := List.mem_map.mp member
    obtain ⟨u, v, w, ensured, returned⟩ := result.receipts _ mem
    exact ⟨key, u, v, w, mem, ensured, returned⟩

/-- The first positive line at an unseen name supplies membership and
every selected receipt while the checkpoint remains open. The materializer reads
the relay at the old checkpoint and keeps its proposed notification. -/
public theorem Run.positive
    (prior : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    {start : Hydra.AuthorityPromotion.State ByteArray} {raw : Raw} {report : ByteArray}
    {name : List String} {job : Iets.Job} {line : String} {s u t : World} {page : Page} {next : Local}
    (covered : encode source :: (bytes ++ [report]) <+: start.protectedLog)
    (parsed : IetsJournal.decodeReport report = .ok (⟨name, .ok job⟩, line))
    (fresh : state.table.reports[name]? = none)
    (relay : ReportRanges.History.OpenRelay start journal authority raw attempt bytes.length s u)
    (done : step (IetsJournal.reader raw) registry state 1
      (fun c => selectedOutputs rules c.name c.job) make note s = .ok (.ok page) t)
    (kept : (Core.notify state page gate t).val = (next, .ok ())) :
    let seen := pairs ++ page.registrations.toList
    Run attempt source encode journal authority registry rules make note gate
      (bytes ++ [report]) (events ++ [(⟨name, .ok job⟩, line)]) seen next ∧
    next.cursor.terminal = none ∧ next.table.phase = .open ∧
    next.table.interpret.result.membership name = some (source, job) ∧
    (∃ c, check next attempt (encode source) bytes.length name = some c ∧
      c.job = job ∧ c.line = line) ∧
    ∀ output ∈ selectedOutputs rules name job,
      let item : Item Evidence := ⟨⟨attempt, name, output⟩, bytes.length,
        make ⟨attempt, source, bytes.length, name, job⟩ output⟩
      ∃ key a b d, (item, key) ∈ page.registrations.toList ∧ registry.ensure item a = .ok (.registered key) b ∧
        note item key b = .ok () d := by
  intro seen; have facts := prior.exact
  have index : state.cursor.next = bytes.length := by simp [Remote.Cursor.next, facts.length, ← facts.received]
  have pull : OpenPull start journal authority raw state.cursor s u := by
    unfold OpenPull; rw [facts.attemptEq, index]; exact relay
  have run := prior.push covered parsed pull done kept
  have row : next.cursor.received.toList[bytes.length]? = some (⟨name, .ok job⟩, line) := by
    rw [run.exact.received, facts.length, List.getElem?_append_right (le_refl _)]; simp
  have unseen : ∀ e ∈ next.cursor.received.toList.take bytes.length, e.1.name ≠ name := by
    rw [run.exact.received, facts.length, List.take_append_of_le_length (le_refl _), List.take_length]
    exact (facts.domain name).mp fresh
  obtain ⟨c, valid, value⟩ := checked run.exact row unseen
  have member := c.membership; rw [run.exact.input] at member; rw [Array.getElem?_toList, c.received] at row
  refine ⟨run, run.exact.opened, run.exact.phase, value ▸ member,
    ⟨c, valid, value, (Prod.mk.inj (Option.some.inj row)).2⟩, ?_⟩
  intro output selected item
  obtain ⟨key, a, b, d, inPass, calls⟩ :=
    (run.receipt_iff bytes.length name output item.evidence).mpr
      ⟨c, valid, member, by rw [value]; exact selected,
        by simp [item, PositiveDiscovery.Citation.acceptedReport, run.exact.input, value]⟩
  refine ⟨key, a, b, d, ?_, calls⟩
  rcases List.mem_append.mp inPass with old | fresh
  · obtain ⟨_, _, earlier, _⟩ := facts.first_callback old
    simp [facts.received, facts.length] at earlier
  · exact fresh

/-- Even a decodable row at the right ordinal is refused before any
registration when the attempt or encoded source is crossed. -/
public theorem crossed {actual : Attempt} {binding report : ByteArray}
    {raw : Raw} {event : Event} {s u : World}
    (opened : state.cursor.terminal = none)
    (read : raw.readPage state.cursor.attempt state.cursor.next 1 s = .ok (.page
      ⟨actual, binding, state.cursor.next, #[⟨state.cursor.next, report⟩], none⟩) u)
    (parsed : IetsJournal.decodeReport report = .ok event)
    (wrong : actual ≠ state.cursor.attempt ∨ binding ≠ state.cursor.source) :
    step (IetsJournal.reader raw) registry state 1
      (fun c => selectedOutputs rules c.name c.job) make note s =
        .ok (.error (.remote (if actual = state.cursor.attempt then .wrongSource else .wrongAttempt))) u := by
  let err : Remote.Error := if actual = state.cursor.attempt then .wrongSource else .wrongAttempt
  have hval : Remote.validatePage state.cursor.attempt state.cursor.source state.cursor.next
      state.cursor.terminal ⟨actual, binding, state.cursor.next, #[⟨state.cursor.next, event⟩], none⟩ 1 =
      .error err := by
    by_cases same : actual = state.cursor.attempt
    · simp [Remote.validatePage, err, same, wrong.resolve_left (not_not.mpr same)]; rfl
    · simp [Remote.validatePage, err, same]; rfl
  have fresh : Remote.pollFresh (IetsJournal.reader raw) state.cursor.attempt state.cursor.source
      state.cursor.next state.cursor.terminal 1 s = .ok (.error err) u := by
    simp only [Remote.pollFresh, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    erw [EIO.bind_of_ok _ (decoded (cursor := state.cursor) read parsed)]
    dsimp only; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hval, bind, Except.bind]
    exact EIO.pure_eq _ u
  have incomplete : state.cursor.outcome = none := by simp [Remote.Cursor.outcome, Remote.Cursor.completedMarker, opened]
  have refused : Remote.poll (IetsJournal.reader raw) state.cursor 1 s = .ok (.error err) u := by
    simp only [Remote.poll, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      incomplete, Option.isSome_none]
    erw [EIO.bind_of_ok _ fresh]; exact EIO.pure_eq _ u
  unfold step Core.step; erw [EIO.bind_of_ok _ refused]; exact EIO.pure_eq _ u

open Hydra.Controller.ReportMaterialization.Runtime (history history_keeps)

/-- If the decoded prefix has no report at a name, even finishing that
table with a producer outcome supplies no evidence of absence. -/
public theorem Run.unseen
    (run : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (name : List String) (missing : ∀ e ∈ events, e.1.name ≠ name)
    (outcome : IetsJournal.TerminalOutcome) :
    state.table.interpret.result.discovery.lookup name = .unknown ∧
      (state.table.finish outcome).interpret.result.discovery.lookup name = .unknown := by
  have noReport := (run.exact.domain name).mpr missing
  simp [Ingestion.ReportTable.interpret, Ingestion.ReportTable.finish, Evaluation.Prefix.result,
    Evaluation.Prefix.discovery, Evaluation.Discovery.lookup, Evaluation.Phase.coverage,
    Evaluation.Phase.finish, run.exact.phase, noReport]

/-! ### Replay across restarted open passes -/

private theorem take_eq {α : Type} {xs ys : List α} {i : Nat}
    (pre : xs <+: ys) (inside : i < xs.length) :
    xs.take (i + 1) = ys.take (i + 1) := by
  obtain ⟨suffix, rfl⟩ := pre
  exact (List.take_append_of_le_length inside).symm

/-- An open replay need only use applied snapshots above a cut protecting
the old source and bytes through the selected ordinal. The name, job and
original line survive exactly when the replay cursor has passed that row.
The two passes can use different routes, registries and callbacks. -/
public theorem Run.replay_citation {retry : Snapshot → Prop} {route : Option String}
    {other : Registry Attempt (List String) String Evidence}
    {callback : Item Evidence → Key → IO Unit}
    {notify : Progress ByteArray Id Input Provenance String Evidence → IO Unit}
    {rows : List ByteArray} {entries : List Event} {again : Pairs} {after : Local}
    (first : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (second : Run attempt source encode retry route other rules make callback notify rows entries again after)
    {i : Nat} {name : List String}
    (c : PositiveDiscovery.Citation state attempt (encode source) i name)
    (lineage : ∀ snap, retry snap → snap.source = encode source → snap.outcome = none →
      i < snap.rows.length → ∃ start, encode source :: bytes.take (i + 1) <+: start.protectedLog ∧
        Applied start snap) :
    i < after.cursor.next ↔ ∃ d, check after attempt (encode source) i name = some d ∧
      d.job = c.job ∧ d.line = c.line := by
  have a := first.exact; have b := second.exact
  have row : state.cursor.received.toList[i]? = some (⟨name, .ok c.job⟩, c.line) := by
    rw [Array.getElem?_toList, c.received]
  constructor
  · intro passed
    have bound : i < bytes.length := by rw [a.length, ← a.received]; exact (List.getElem?_eq_some_iff.mp row).choose
    have later : i < rows.length := by rw [b.length, ← b.received, Array.length_toList]; exact passed
    obtain ⟨_, snap, legal, _, _, src, pre, empty⟩ := second.applied (by intro e; simp [e] at later)
    obtain ⟨_, covered, _, _, steps, serves⟩ := lineage snap legal src empty (lt_of_lt_of_le later pre.length_le)
    obtain ⟨more, eq⟩ := covered.trans (AuthorityPromotion.State.served_prefix_of_steps steps serves)
    rw [List.cons_append] at eq
    have kept : bytes.take (i + 1) <+: snap.rows := ⟨more, (List.cons.inj eq).2⟩
    have same : bytes.take (i + 1) = rows.take (i + 1) := by
      rw [take_eq pre later, ← take_eq kept (by simp [bound] : i < (bytes.take (i + 1)).length)]; simp
    have sameRows : state.cursor.received.toList.take (i + 1) = after.cursor.received.toList.take (i + 1) := by
      rw [a.received, b.received]; apply (List.map_inj_right (fun _ _ => Except.ok.inj (ε := String))).mp
      rw [List.map_take, List.map_take, ← a.decoded, ← b.decoded, ← List.map_take, ← List.map_take, same]
    have found : after.cursor.received.toList[i]? = some (⟨name, .ok c.job⟩, c.line) := by
      simpa [List.getElem?_take, row] using congrArg (·[i]?) sameRows.symm
    have earlier := (first_at row).mp c.first
    have take : state.cursor.received.toList.take i = after.cursor.received.toList.take i := by
      simpa [List.take_take] using congrArg (List.take i) sameRows
    rw [take] at earlier
    obtain ⟨d, ok, job⟩ := checked b found earlier
    rw [Array.getElem?_toList, d.received] at found
    exact ⟨d, ok, job, (Prod.mk.inj (Option.some.inj found)).2⟩
  · rintro ⟨d, _⟩; exact (Array.getElem?_eq_some_iff.mp d.received).choose

/-- Compare two checked inventories containing the respective receipts for
this selection. If the later inventory extends the first, the restarted
pass returns the original item and key precisely when it reaches that row.
This concerns membership. Repeated selections can repeat the callback. -/
public theorem Run.replay_receipt [DecidableEq Evidence]
    {retry : Snapshot → Prop} {route : Option String}
    {other : Registry Attempt (List String) String Evidence}
    {callback : Item Evidence → Key → IO Unit}
    {notify : Progress ByteArray Id Input Provenance String Evidence → IO Unit}
    {rows : List ByteArray} {entries : List Event} {again : Pairs} {after : Local}
    (first : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (second : Run attempt source encode retry route other rules make callback notify rows entries again after)
    {i : Nat} {name : List String} {output : String} {evidence : Evidence} {key : Key}
    {lower upper : UInt64} {before current : Array (Item Evidence × Key)}
    (extendsInventory : Inventory.continues lower upper before current = true)
    (lineage : ∀ snap, retry snap → snap.source = encode source → snap.outcome = none →
      i < snap.rows.length → ∃ start, encode source :: bytes.take (i + 1) <+: start.protectedLog ∧
        Applied start snap) :
    let item : Item Evidence := ⟨⟨attempt, name, output⟩, i, evidence⟩
    (item, key) ∈ pairs → (item, key) ∈ before →
    (∀ k, (item, k) ∈ again → (item, k) ∈ current) →
    ∀ k, (item, k) ∈ again ↔ i < after.cursor.next ∧ k = key := by
  intro item old saved observed
  have same (k : Key) (seen : (item, k) ∈ again) : k = key := by
    obtain ⟨model, _, prior, valid, _, done⟩ :=
      Inventory.explains_receipt extendsInventory item k (observed k seen)
    have bound := (Inventory.check_exact valid item key).mpr saved
    rw [(history model prior).ensure_replay _ item key (history_keeps model prior _ _ bound)] at done
    exact (Hydra.Realization.Registration.Result.registered.inj (Prod.mk.inj done).1).symm
  intro k
  constructor
  · intro seen
    obtain ⟨_, _, row, _⟩ := second.exact.first_callback seen
    have bound := (List.getElem?_eq_some_iff.mp row).choose
    rw [Array.length_toList] at bound
    exact ⟨bound, same k seen⟩
  · rintro ⟨passed, rfl⟩
    obtain ⟨u, v, w, called, returned⟩ := first.exact.receipts _ old
    obtain ⟨c, _, _, selected, eq⟩ :=
      (first.receipt_iff i name output evidence).mp ⟨_, u, v, w, old, called, returned⟩
    obtain ⟨d, ok, job, _⟩ := (first.replay_citation second c lineage).mp passed
    obtain ⟨k', _, _, _, member, _⟩ := (second.receipt_iff i name output evidence).mpr
      ⟨d, ok, by rw [d.membership, second.exact.input], by rw [job]; exact selected,
        by rw [eq]; simp [PositiveDiscovery.Citation.acceptedReport, first.exact.input,
          second.exact.input, job]⟩
    rw [← same k' member]
    exact member

/-- Identical evidence replayed to two independent registries with disjoint
allocation ranges need not recover the same key. -/
public theorem independent_registries [DecidableEq Evidence] (item : Item Evidence) :
    let fresh := @Hydra.Realization.Registration.State.empty Attempt (List String) String Evidence
    ((fresh 1).ensure 2 item).1 = .registered ⟨1, 0⟩ ∧
    ((fresh 2).ensure 3 item).1 = .registered ⟨2, 0⟩ := by
  exact ⟨rfl, rfl⟩

/-- Protection through the cited position suffices to recover the
positive membership from two open passes. Only the common payload cut
and its length are supplied. Equality with the consumed bytes follows
from the last applied page of the original pass. -/
public theorem Run.replay_membership
    {retry : Snapshot → Prop} {route : Option String}
    {other : Registry Attempt (List String) String Evidence}
    {callback : Item Evidence → Key → IO Unit}
    {notify : Progress ByteArray Id Input Provenance String Evidence → IO Unit}
    {rows : List ByteArray} {entries : List Event} {again : Pairs} {after : Local}
    (first : Run attempt source encode journal authority registry rules make note gate bytes events pairs state)
    (second : Run attempt source encode retry route other rules make callback notify rows entries again after)
    {i : Nat} {name : List String}
    (c : PositiveDiscovery.Citation state attempt (encode source) i name)
    {cut : Hydra.AuthorityPromotion.State ByteArray}
    (original : ∀ snap, journal snap → Applied cut snap)
    (replacement : ∀ snap, retry snap → Applied cut snap)
    (protectedRow : i + 1 < cut.protectedLog.length) :
    i < after.cursor.next ↔
      after.table.interpret.result.membership name = some (source, c.job) ∧
      ∃ d, check after attempt (encode source) i name = some d ∧
        d.job = c.job ∧ d.line = c.line ∧ d.acceptedReport = c.acceptedReport := by
  have bound : i < bytes.length := by
    rw [first.exact.length, ← first.exact.received, Array.length_toList]
    exact (Array.getElem?_eq_some_iff.mp c.received).choose
  obtain ⟨_, snap, legal, _, _, src, pre, _⟩ := first.applied (by intro e; simp [e] at bound)
  obtain ⟨_, _, steps, served⟩ := original snap legal
  have placed := AuthorityPromotion.State.served_prefix_of_steps steps served
  have consumed : encode source :: bytes <+: snap.source :: snap.rows :=
    List.cons_prefix_cons.mpr ⟨src.symm, pre⟩
  have through : encode source :: bytes.take (i + 1) <+: cut.protectedLog := by
    have eq := (take_eq consumed (i := i + 1) (by simpa using bound)).trans
      (take_eq placed protectedRow).symm
    change (encode source :: bytes).take (i + 1 + 1) <+: _
    rw [eq]
    exact List.take_prefix ..
  rw [first.replay_citation second c (fun a h _ _ _ => ⟨cut, through, replacement a h⟩)]
  constructor
  · rintro ⟨d, checked, value, line⟩
    refine ⟨by rw [d.membership, value, second.exact.input], d, checked, value, line, ?_⟩
    simp [PositiveDiscovery.Citation.acceptedReport, value, first.exact.input, second.exact.input]
  · rintro ⟨_, d, valid, job, line, _⟩
    exact ⟨d, valid, job, line⟩

end Hydra.Controller.ReportMaterialization.Streaming
