module

public import HydraQueueLaws.NamedEvaluationMaterialization.Interrupted
public import HydraQueueLaws.NamedEvaluationMaterialization.Delivery
import all HydraQueueLaws.NamedEvaluationMaterialization.Interrupted
import all HydraCompletionApi.Completion
import all HydraExecutionLaws.RealizationRegistration
import all HydraRegistryLaws.ReportMaterialization.History
import all HydraQueueLaws.NamedEvaluationMaterialization.Visit
import all HydraRegistryLaws.ReportMaterialization.Interrupted
import all HydraEvaluationLaws.Protocol.ReportMaterialization
import all HydraEvaluationLaws.Protocol.EvaluationPages
import all Init.System.IO
import all Init.System.ST

/-! Finite recovery at the named report consumer. Keep the attempts which
issued registrations separate from the pages which advanced the journal. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Protocol.EvaluationPages (Cursor)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Pending" => Item (Except String ByteArray)
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Row" => Journal.ReportAt (Iets.Report × String)
local notation "Pairs" => List (Item ByteArray × Key)

variable {s t : Token} {registry : Writer} {limits : Array Limit} {rules : Array Rule}
    {work : Descriptor} {grant : RecordedGrant} {prior rows : SQLite.Rows} {n : Nat} {cause : IO.Error}
    {pairs : Pairs} {items : List Pending} {lost : Option (Item ByteArray)}

/-- Translate evidence to the actual parent registry's request type. -/
@[expose] public def submit (grant : RecordedGrant) (item : Pending) : Option (Item ByteArray) :=
  item.evidence.toOption.map (rekey grant item)

/-- Operational projection of a registration loop. The optional last call
has no reply. Local evidence rejection issues no such call. -/
public inductive Pass (registry : Writer) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (prior rows : SQLite.Rows) (s t : Token) :
    Bool → Pairs → Option (Item ByteArray) → Prop where
  /-- Every classified occurrence received a positive parent response. -/
  | returned {items : List Pending} {pairs : Pairs}
      (done : Registered registry limits rules grant work prior rows s t)
      (classified : Classified limits rules grant work prior rows items)
      (calls : Runtime.Rounds registry (fun _ _ => pure ()) s pairs t)
      (count : pairs.length = items.length)
      (requests : pairs.map Prod.fst = items.filterMap (submit grant)) :
      Pass registry limits rules grant work prior rows s t true pairs none
  /-- Classification reached the failing item after a confirmed prefix. -/
  | interrupted {first : List Row} {earlier : List Pending} {pairs : Pairs}
      {item : Pending} {rest : List Pending} {u : Token} {cause : IO.Error}
      (failed : ∃ ordinal, Interrupted registry limits rules grant work prior rows s t ordinal cause)
      (through : first <+: rows.toList)
      (classified : Classified limits rules grant work prior first.toArray (earlier ++ item :: rest))
      (calls : Runtime.Rounds registry (fun _ _ => pure ()) s pairs u)
      (count : pairs.length = earlier.length)
      (requests : pairs.map Prod.fst = earlier.filterMap (submit grant))
      (stop : (∃ reason, item.evidence = .error reason ∧ cause = IO.userError reason ∧ u = t) ∨
        ∃ bytes, item.evidence = .ok bytes ∧ registry.ensure (rekey grant item bytes) u = .error cause t) :
      Pass registry limits rules grant work prior rows s t false pairs (submit grant item)

  /-- Refused calls and classification failures leave no unanswered parent request. -/
  | rejected {first : List Row} {earlier rest : List Pending} {pairs : Pairs} {u : Token} {reason : Error}
      (failed : Rejected registry limits rules grant work prior rows s t reason)
      (through : first <+: rows.toList)
      (classified : Classified limits rules grant work prior first.toArray (earlier ++ rest))
      (calls : Runtime.Rounds registry (fun _ _ => pure ()) s pairs u)
      (count : pairs.length = earlier.length)
      (requests : pairs.map Prod.fst = earlier.filterMap (submit grant))
      (stop : Rejection registry grant rows first rest u t reason) :
      Pass registry limits rules grant work prior rows s t false pairs none

/-- Preserve the exact confirmed prefix, even if a later report fails
classification. Only the separate IO case admits a hidden registration. -/
public theorem Rejected.pass {reason : Error}
    (failed : Rejected registry limits rules grant work prior rows s t reason) :
    ∃ pairs, Pass registry limits rules grant work prior rows s t false pairs none := by
  obtain ⟨first, earlier, rest, u, through, classified, confirmed, stop⟩ := failed.requests
  obtain ⟨ps, rounds, count, same⟩ := confirmed.parentRounds
  exact ⟨ps, .rejected failed through classified rounds count same stop⟩

/-- Every attributed lost call occurs immediately after the confirmed
calls. A local evidence failure leaves no parent operation to attribute. -/
public theorem Pass.calls {complete : Bool}
    (pass : Pass registry limits rules grant work prior rows s t complete pairs lost) :
    ∃ v, Runtime.Rounds registry (fun _ _ => pure ()) s pairs v ∧
      ∀ item, lost = some item → ∃ cause, registry.ensure item v = .error cause t := by
  cases pass with
  | returned _ _ calls _ _ | rejected _ _ _ calls _ _ _ =>
    exact ⟨_, calls, by intros; contradiction⟩
  | interrupted _ _ _ calls _ _ stop =>
    refine ⟨_, calls, ?_⟩
    intro item eq
    rcases stop with ⟨_, rejected, _⟩ | ⟨_, built, failed⟩
    · simp [submit, rejected, Except.toOption] at eq
    · simp [submit, built, Except.toOption] at eq
      subst item
      exact ⟨_, failed⟩

/-- Extract the actual parent calls before the registration error. -/
public theorem Interrupted.pass (failed : Interrupted registry limits rules grant work prior rows s t n cause) :
    ∃ pairs lost, Pass registry limits rules grant work prior rows s t false pairs lost := by
  obtain ⟨first, row, later, earlier, item, rest, u, split, _, _, classified, confirmed, failure⟩ :=
    failed.classified
  obtain ⟨ps, rounds, count, same⟩ := confirmed.parentRounds
  exact ⟨ps, _, .interrupted (first := first ++ [row]) ⟨n, failed⟩
    ⟨later, by simp [split]⟩ classified
    rounds count same failure⟩

/-- Extract the actual parent calls before any checkpoint reply. -/
public theorem Registered.pass (done : Registered registry limits rules grant work prior rows s t) :
    ∃ pairs, Pass registry limits rules grant work prior rows s t true pairs none := by
  obtain ⟨after, pairs, loop⟩ := done
  obtain ⟨fold, rounds⟩ := Runtime.registerRows_returns _ _ _ _ _ _ _ _ _ _ _ loop
  obtain ⟨ps, calls, count, same⟩ := (positive rounds).parentRounds
  exact ⟨ps, .returned ⟨after, pairs, loop⟩ ⟨after, fold⟩ calls count same⟩

/-- Linearization evidence for a list of actual parent calls. Other clients
may act before, between and after these operations. -/
public inductive Linear : Model → Pairs → Model → Prop where
  /-- Remaining reference operations by other clients. -/
  | gap (state : Model) (calls : List (Nat × Item ByteArray)) :
      Linear state [] (Runtime.history state calls)
  /-- One receipt with its actual allocation or replay point. -/
  | call {state next final upper item key rest} (before : List (Nat × Item ByteArray))
      (positive : (Runtime.history state before).ensure upper item = (.registered key, next))
      (later : Linear next rest final) : Linear state ((item, key) :: rest) final

variable {state final : Model}

public theorem Linear.retained (steps : Linear state pairs final) :
    Runtime.Keeps state final ∧ ∀ pair ∈ pairs, recorded final pair.1 pair.2 := by
  induction steps with
  | gap state calls => exact ⟨Runtime.history_keeps state calls, by simp⟩
  | call before positive _ ih =>
    obtain ⟨keep, known⟩ := Runtime.hidden_receipt before positive []
    refine ⟨fun i k h => ih.1 _ _ (keep i k h), ?_⟩
    intro pair mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact ih.1 _ _ known
    · exact ih.2 pair later

/-- An error does not decide whether the request linearized positively.
Only an actual unanswered parent request may supply a hidden receipt. -/
public inductive Hidden : Option (Item ByteArray) → Pairs → Prop where
  /-- No hidden binding is attributed to this attempt. -/
  | unknown (lost : Option (Item ByteArray)) : Hidden lost []
  /-- A positive transition occurred before the error escaped. -/
  | committed (item key) : Hidden (some item) [(item, key)]

variable {hidden : Pairs} {complete commit : Bool} {xs stream : List Row}

public theorem Pass.requests (pass : Pass registry limits rules grant work prior rows s t complete pairs lost)
    (effect : Hidden lost hidden)
    (agree : ∀ r ∈ rows.toList, r.report.1.name ∈ prior.toList.map (·.report.1.name) ↔
      r.report.1.name ∈ xs.map (·.report.1.name)) :
    let items := due limits rules grant work (xs.map (·.report.1.name)) rows.toList
    (pairs ++ hidden).map Prod.fst <+: items.filterMap (submit grant) ∧
      (complete = true → hidden = [] ∧ pairs.length = items.length ∧
        pairs.map Prod.fst = items.filterMap (submit grant)) := by
  dsimp only
  rw [← due_congr (fun r mem _ => agree r mem)]
  cases pass with
  | returned _ classified _ count requests =>
    cases effect
    rw [← classified.exact, List.append_nil, requests]
    exact ⟨List.prefix_rfl, fun _ => ⟨rfl, count, rfl⟩⟩
  | @rejected first earlier rest ps u reason _ through classified _ _ requests _ =>
    cases effect
    obtain ⟨tail, eq⟩ := through
    have order := classified.exact
    rw [List.toList_toArray] at order
    refine ⟨?_, by simp⟩
    rw [← eq, due_append, ← order, List.filterMap_append, List.filterMap_append,
      List.append_nil, requests]
    simp
  | @interrupted first earlier ps item rest u cause _ through classified _ _ requests _ =>
    obtain ⟨tail, eq⟩ := through
    have order := classified.exact
    rw [List.toList_toArray] at order
    refine ⟨?_, by simp⟩
    rw [← eq, due_append, ← order, List.filterMap_append, List.filterMap_append,
      List.map_append, requests, List.filterMap_cons]
    generalize submit grant item = last at *
    cases effect with
    | unknown => simp
    | committed => simp

/-- The checkpoint linearization is separate from its acknowledgement.
An interrupted registration authorizes no append. A crash before submission
can abandon even a completed loop. -/
public inductive CheckpointWrite (journal : SQLite.Journal) (grant : RecordedGrant)
    (pos : SQLite.Position) (page : Batch) (t : Token) : Bool → Bool → Prop where
  /-- No checkpoint transaction was submitted. -/
  | abandoned (finished : Bool) : CheckpointWrite journal grant pos page t finished false
  /-- The transaction returned successfully. -/
  | acknowledged {u}
      (ok : AppendResult journal grant pos page.reports page.terminal t (.ok () u)) :
      CheckpointWrite journal grant pos page t true true
  /-- The storage history supplies the transaction outcome independently of the exception. -/
  | uncertain {u reason} (published : Bool)
      (err : AppendResult journal grant pos page.reports page.terminal t (.error reason u)) :
      CheckpointWrite journal grant pos page t true published

/-- The real poll validates absolute ordinals and retains an early
marker even if a later raw page omits it. -/
public theorem poll_continuity {journal : SQLite.Journal} {ε : Type} {endpoint : Endpoint ε} {pos : SQLite.Position}
    {page : Batch} {limit : Nat}
    (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source
        pos.next pos.terminal limit s = .ok (.ok page) t) :
    page.reports.toList.map (·.ordinal) = List.range' pos.next page.reports.size ∧
    ∀ m, pos.terminal = some m → page.terminal = some m := by
  let cursor : Cursor ByteArray IetsJournal.TerminalOutcome :=
    ⟨work.attempt, work.source, pos.next, pos.terminal⟩
  obtain ⟨_, raw, _, valid, rfl⟩ := Remote.Poll.fresh (before := cursor) polled
  constructor
  · apply List.ext_getElem (by simp)
    intro i bound _
    have lt : i < raw.reports.size := by simpa using bound
    simpa using valid.contiguous ⟨i, lt⟩
  · intro m previous
    simp [Cursor.advance, cursor, previous]

/-- Finite selected visits in checkpoint order. The producer authenticates
each page against the same sequence, even if the consumer never appends it.
Each prior query has the SQLite cell contract at its own frontier. The two
storage authorities supply their individual linearization points. -/
public inductive History (sqlite ledger : System.FilePath) (scope : SQLite.Scope)
    (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (stream : List Row)
    (outcome : IetsJournal.TerminalOutcome) :
    List Row → SQLite.Position → Model → Pairs → Pairs → Prop where
  /-- The checkpoint begins at zero and the registry may contain earlier bindings. -/
  | start (initial : Model) : History sqlite ledger scope limits rules grant work stream outcome [] ⟨0, none⟩ initial [] []
  /-- One ordered poll and registration phase followed by its checkpoint outcome. -/
  | visit {xs : List Row} {pos : SQLite.Position} {state final : Model} {all saved pairs hidden : Pairs}
      {journal : SQLite.Journal} {registry : Writer} {prior : SQLite.Rows} {page : Batch}
      {complete commit : Bool} {lost : Option (Item ByteArray)} {ε : Type} {endpoint : Endpoint ε}
      {a b c s t : Token} {limit : Nat}
      (earlier : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
      (opened : Opened sqlite ledger journal)
      (pinned : journal.scope = scope)
      (position : journal.position grant a = .ok pos b)
      (polled : Remote.pollFresh (admittedReader journal grant work pos endpoint.reader) work.attempt work.source
        pos.next pos.terminal limit b = .ok (.ok page) c)
      (source : xs ++ page.reports.toList <+: stream)
      (active : (page.reports.isEmpty && page.terminal.isNone) = false)
      (authentic : pos.terminal = none → ∀ m, page.terminal = some m → m = ⟨stream.length, outcome⟩)
      (lookup : Lookup sqlite ledger journal.scope grant xs pos.next page.reports c)
      (read : journal.prior grant page.reports c = .ok prior s)
      (bounds : ∀ row ∈ prior, row.ordinal < pos.next)
      (pass : Pass registry limits rules grant work prior page.reports s t complete pairs lost)
      (effect : Hidden lost hidden)
      (linear : Linear state (pairs ++ hidden) final)
      (write : CheckpointWrite journal grant pos page t complete commit) :
      History sqlite ledger scope limits rules grant work stream outcome
        (if commit then xs ++ page.reports.toList else xs)
        (if commit then ⟨pos.next + page.reports.size, page.terminal⟩ else pos)
        final (all ++ (pairs ++ hidden)) (if commit then saved ++ pairs else saved)

variable {scope : SQLite.Scope} {outcome : IetsJournal.TerminalOutcome} {sqlite ledger : System.FilePath}
    {pos : SQLite.Position} {all saved : Pairs}

/-- The ordered requests of an uninterrupted scan, before any key allocation. -/
@[expose] public def requests (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) (xs : List Row) : List (Item ByteArray) :=
  (due limits rules grant work [] xs).filterMap (submit grant)

private theorem requests_append (xs ys : List Row) :
    requests limits rules grant work (xs ++ ys) = requests limits rules grant work xs ++
      (due limits rules grant work (xs.map (·.report.1.name)) ys).filterMap (submit grant) := by
  simp [requests, due_append]

/-- No checkpoint skips a selected occurrence. Even a registration which
outlives a lost reply belongs to the original producer's ordered scan. -/
public structure Recovered (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (stream : List Row) (outcome : IetsJournal.TerminalOutcome) (xs : List Row) (pos : SQLite.Position)
    (state : Model) (all saved : Pairs) : Prop where
  /-- Committed rows are an initial segment of the authenticated stream. -/
  prefixRows : xs <+: stream
  /-- The next ordinal counts the committed rows. -/
  frontier : xs.length = pos.next
  /-- The committed ordinal sequence has neither gaps nor repeats. -/
  ordinals : xs.map (·.ordinal) = List.range pos.next
  /-- Any retained seal describes this producer's count and outcome. -/
  marker : ∀ m, pos.terminal = some m → m = ⟨stream.length, outcome⟩
  /-- Committed pages have exactly the ordered parent requests of one scan. -/
  exactRequests : saved.map Prod.fst = requests limits rules grant work xs
  /-- No occurrence disappeared through failed evidence construction. -/
  count : saved.length = (due limits rules grant work [] xs).length
  /-- Each receipt on a committed page also appears in the list across attempts. -/
  returned : ∀ p ∈ saved, p ∈ all
  /-- Each represented positive call remains bound and cites a producer request. -/
  retained : ∀ p ∈ all, recorded state p.1 p.2 ∧ p.1 ∈ requests limits rules grant work stream

public theorem History.recovered
    (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved) :
    Recovered limits rules grant work stream outcome xs pos state all saved := by
  induction history with
  | start => constructor <;> simp [requests, due]
  | @visit xs pos state final all saved pairs hidden journal registry prior page complete commit
      lost ε endpoint a b c s t limit _ opened _ position polled source active authentic lookup read bounds
      pass effect linear write ih =>
    obtain ⟨included, full⟩ := pass.requests effect (lookup.agrees opened read bounds)
    obtain ⟨kept, new⟩ := linear.retained
    have retained : ∀ p ∈ all ++ (pairs ++ hidden),
        recorded final p.1 p.2 ∧ p.1 ∈ requests limits rules grant work stream := by
      intro p mem
      rcases List.mem_append.mp mem with old | fresh
      · obtain ⟨known, cited⟩ := ih.retained p old
        exact ⟨kept _ _ known, cited⟩
      · obtain ⟨tail, eq⟩ := source
        refine ⟨new p fresh, ?_⟩
        rw [← eq, requests_append, requests_append]
        exact List.mem_append_left _ (List.mem_append_right _
          (included.subset (List.mem_map.mpr ⟨p, fresh, rfl⟩)))
    cases commit with
    | false =>
      exact ⟨ih.prefixRows, ih.frontier, ih.ordinals, ih.marker, ih.exactRequests, ih.count,
        fun p h => List.mem_append_left _ (ih.returned p h), retained⟩
    | true =>
      have done : complete = true := by cases write <;> rfl
      obtain ⟨_, count, exactCalls⟩ := full done
      simp only [↓reduceIte]
      refine ⟨source, by simp [ih.frontier], ?_, ?_, ?_, ?_, ?_, retained⟩
      · rw [List.map_append, ih.ordinals, (poll_continuity polled).1]
        simpa [List.range_eq_range'] using
          (List.range'_append (s := 0) (m := pos.next) (n := page.reports.size) (step := 1))
      · intro m seen
        cases prev : pos.terminal with
        | none => exact authentic prev m seen
        | some old =>
          have same := (poll_continuity polled).2 old prev
          change page.terminal = some m at seen
          cases same.symm.trans seen
          exact ih.marker _ prev
      · rw [List.map_append, ih.exactRequests, exactCalls, requests_append]
      · simp [due_append, ih.count, count]
      · intro p h
        rcases List.mem_append.mp h with old | fresh
        · exact List.mem_append_left _ (ih.returned p old)
        · exact List.mem_append_right _ (List.mem_append_left _ fresh)

/-- No two receipts for the same parent origin in this history can
disagree on the absolute citation ordinal, evidence or key. -/
public theorem Recovered.unique (ok : Recovered limits rules grant work stream outcome xs pos state all saved)
    {i j : Item ByteArray} {k l : Key} (a : (i, k) ∈ all) (b : (j, l) ∈ all)
    (same : i.origin = j.origin) : i = j ∧ k = l := by
  have left := (ok.retained _ a).1
  have right := (ok.retained _ b).1
  cases i
  cases j
  cases same
  unfold recorded at left right
  cases left.symm.trans right
  exact ⟨rfl, rfl⟩

/-- At a drained seal, every receipt, including a hidden one, has a
matching returned registration on the committed pages. The registry
replays each of them even at an exhausted allocation limit. -/
public theorem History.drained (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    {m} (seen : pos.terminal = some m) (done : pos.next = m.reportCount) :
    xs = stream ∧ saved.map Prod.fst = requests limits rules grant work stream ∧
      ∀ p ∈ all, p ∈ saved ∧ ∀ upper, state.ensure upper p.1 = (.registered p.2, state) := by
  have ok := history.recovered
  have marker := ok.marker m seen
  have eq := ok.prefixRows.eq_of_length (ok.frontier.trans (done.trans (congrArg (·.reportCount) marker)))
  refine ⟨eq, eq ▸ ok.exactRequests, ?_⟩
  rintro ⟨item, key⟩ h
  obtain ⟨known, cited⟩ := ok.retained _ h
  rw [← eq, ← ok.exactRequests] at cited
  obtain ⟨⟨i,k⟩, mem, same⟩ := List.mem_map.mp cited
  obtain ⟨rfl, rfl⟩ := ok.unique (ok.returned _ mem) h (congrArg (·.origin) same)
  exact ⟨mem, fun upper => state.ensure_replay upper _ _ known⟩

private theorem supplied (count : (items.filterMap (submit grant)).length = items.length)
    {item : Pending} (mem : item ∈ items) : ∃ bytes, item.evidence = .ok bytes := by
  obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp mem
  cases built : item.evidence with
  | ok bytes => exact ⟨bytes, rfl⟩
  | error reason =>
    have a := List.length_filterMap_le (f := submit grant) (l := left)
    have b := List.length_filterMap_le (f := submit grant) (l := right)
    rw [List.filterMap_append, List.filterMap_cons, show submit grant item = none by
      simp [submit, built, Except.toOption]] at count
    simp only [List.length_append, List.length_cons] at count
    omega

/-- A first positive answer supplying a selected output already has
its exact parent binding at any committed frontier covering the answer.
Earlier diagnostics also occupy names. A seal is unnecessary. -/
public theorem History.first (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    {job : Iets.Job} {rule : Rule} {path : Option String} {line earlier rest ordinal}
    (found : xs = earlier ++ ⟨ordinal, ⟨rule.name, .ok job⟩, line⟩ :: rest)
    (fresh : rule.name ∉ earlier.map (·.report.1.name))
    (chosen : rule ∈ rules) (output : (rule.output, path) ∈ job.outputs) :
    ∃ bytes key, build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
        ordinal, rule.name, job⟩ rule.output = .ok bytes ∧
      (⟨⟨parent grant, rule.name, rule.output⟩, ordinal, bytes⟩, key) ∈ saved ∧
      recorded state ⟨⟨parent grant, rule.name, rule.output⟩, ordinal, bytes⟩ key := by
  have ok := history.recovered
  have selected := (mem_selectedOutputs_iff rules rule.name job rule.output).mpr
    ⟨⟨rule, chosen, rfl, rfl⟩, path, output⟩
  let item : Pending := ⟨⟨work.attempt, rule.name, rule.output⟩, ordinal, build limits rules grant
      ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩, ordinal, rule.name, job⟩ rule.output⟩
  have dueNow : item ∈ due limits rules grant work [] xs := by
    rw [found, due_append, due, List.nil_append]
    apply List.mem_append_right
    apply List.mem_append_left
    simp only [demand, fresh, ↓reduceIte]
    exact List.mem_map.mpr ⟨rule.output, Array.mem_toList_iff.mpr selected, rfl⟩
  have count : (requests limits rules grant work xs).length = (due limits rules grant work [] xs).length := by
    rw [← ok.exactRequests, List.length_map, ok.count]
  obtain ⟨bytes, built⟩ := supplied count dueNow
  have present : rekey grant item bytes ∈ requests limits rules grant work xs :=
    List.mem_filterMap.mpr ⟨item, dueNow, by simp [submit, built, Except.toOption]⟩
  rw [← ok.exactRequests] at present
  obtain ⟨⟨i,k⟩, mem, same⟩ := List.mem_map.mp present
  change i = rekey grant item bytes at same
  subst i
  exact ⟨bytes, k, built, mem, (ok.retained _ (ok.returned _ mem)).1⟩

private theorem returned_call
    (calls : Runtime.Rounds registry (fun _ _ => pure ()) s pairs t)
    {i : Item ByteArray} {k : Key} (mem : (i, k) ∈ pairs) :
    ∃ a b, registry.ensure i a = .ok (.registered k) b := by
  induction calls with
  | nil => simp at mem
  | push _ receipt _ ih =>
    rcases List.mem_append.mp mem with earlier | last
    · exact ih earlier
    · cases List.mem_singleton.mp last
      exact ⟨_, _, receipt⟩

/-- Every receipt on a committed page came from a positive IO return
before the append, even if the checkpoint acknowledgement was lost. -/
public theorem History.receipt
    (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    {i : Item ByteArray} {k : Key} (mem : (i, k) ∈ saved) :
    ∃ journal registry prior before page s t u v calls,
      Opened sqlite ledger journal ∧ journal.scope = scope ∧
      Registered registry limits rules grant work prior page.reports s t ∧
      Runtime.Rounds registry (fun _ _ => pure ()) s calls t ∧ (i, k) ∈ calls ∧
      registry.ensure i u = .ok (.registered k) v ∧
      CheckpointWrite journal grant before page t true true := by
  induction history with
  | start => simp at mem
  | @visit xs pos state final all saved pairs hidden journal registry prior page complete commit
      lost ε endpoint a b c s t limit _ opened pinned _ _ _ _ _ _ _ _ pass _ _ write ih =>
    cases commit with
    | false => exact ih mem
    | true =>
      rcases List.mem_append.mp mem with old | new
      · exact ih old
      have done : complete = true := by cases write <;> rfl
      subst complete
      cases pass with
      | returned registered _ calls _ _ =>
        obtain ⟨u,v,reply⟩ := returned_call calls new
        exact ⟨journal, registry, prior, pos, page, s, t, u, v, pairs, opened, pinned, registered, calls, new, reply, write⟩

/-- Recover the caller's observation even when a competing writer may
have supplied the checkpoint. Two contributing histories for one producer
at the same ordinal and marker presence have the same rows and marker.
If the registries have a common continuation, the ordered receipts agree
as well. No writer identity, page split or callback delivery is inferred. -/
public theorem History.same_checkpoint
    {ys : List Row} {other : SQLite.Position} {more receipts : Pairs}
    {left right : List (Nat × Item ByteArray)}
    (first : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    (second : History sqlite ledger scope limits rules grant work stream outcome ys other final more receipts)
    (ordinal : pos.next = other.next) (marked : pos.terminal.isSome = other.terminal.isSome)
    (common : Runtime.history state left = Runtime.history final right) :
    xs = ys ∧ pos.terminal = other.terminal ∧ saved = receipts := by
  have a := first.recovered
  have b := second.recovered
  have rows : xs = ys := by
    have size := a.frontier.trans (ordinal.trans b.frontier.symm)
    exact (List.prefix_iff_eq_take.mp a.prefixRows).trans
      ((congrArg (fun n => stream.take n) size).trans (List.prefix_iff_eq_take.mp b.prefixRows).symm)
  refine ⟨rows, ?_, ?_⟩
  · cases p : pos.terminal <;> cases q : other.terminal <;> simp_all only [Option.isSome_some,
      Option.isSome_none, Bool.false_eq_true, Bool.true_eq_false, Option.some.injEq]
    exact (a.marker _ p).trans (b.marker _ q).symm
  · apply Runtime.same_pairs (Runtime.history final right) saved receipts
    · rw [a.exactRequests, b.exactRequests, rows]
    · intro pair mem
      rw [← common]
      exact Runtime.history_keeps state left _ _ (a.retained _ (a.returned _ mem)).1
    · intro pair mem
      exact Runtime.history_keeps final right _ _ (b.retained _ (b.returned _ mem)).1

/-- Fork after registering A. In one branch B committed without a reply.
In another, C took its key. The same allocator cursor and confirmed A
cannot establish B's hidden key. Renumbering B also defeats exact replay. -/
public theorem fork_after_confirmation :
    let intent := fun name ordinal => (⟨⟨⟨1, 0⟩, [name], "out"⟩, ordinal, ByteArray.empty⟩ : Item ByteArray)
    let a := intent "a" 0
    let b := intent "b" 1
    let c := intent "c" 1
    let common := ((Hydra.Realization.Registration.State.empty 8 : Model).ensure 20 a).2
    let left := (common.ensure 20 b).2
    let right := (common.ensure 20 c).2
    left.next = right.next ∧
      (left.ensure 0 a).1 = .registered ⟨8, 0⟩ ∧ (right.ensure 0 a).1 = .registered ⟨8, 0⟩ ∧
      (left.ensure 0 b).1 = .registered ⟨9, 0⟩ ∧ (right.ensure 20 b).1 = .registered ⟨10, 0⟩ ∧
      (left.ensure 20 (intent "b" 0)).1 = .conflict := by
  decide +kernel

end Hydra.Controller.NamedEvaluationMaterialization.Visit
