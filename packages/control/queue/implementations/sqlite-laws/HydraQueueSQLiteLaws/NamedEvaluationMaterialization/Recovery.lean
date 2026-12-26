module

public import HydraFoundationProof.WP
public import HydraQueueLaws.NamedEvaluationMaterialization.Port
public import HydraQueueSQLiteLaws.ReportMaterialization.Streaming
public import HydraQueueSQLiteLaws.NamedEvaluationMaterialization.History
import all HydraEvaluationApi.Remote
import all HydraIngestion.Remote
import all HydraQueueLaws.Registry.ReportMaterialization.Runtime
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.History

/-! Failed-visit prefix recovery, protected open-report handoff, and
consecutive open-page replay through a durable named scheduler cursor. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit Store)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator
open Hydra.Evaluator.Remote.PageHistory (Applied)
open Hydra.Protocol.EvaluationPages (Accepts)
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.WP Std.WP

local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Row" => Journal.ReportAt (Iets.Report × String)
local notation "Pairs" => List (Item ByteArray × Key)
local notation "Event" => Iets.Report × String
local notation "Attempts" => List (Bool × Pairs)

section Recovery

variable {scope : SQLite.Scope} {sqlite ledger : System.FilePath} {journal : SQLite.Journal}
    {registry : Writer}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant} {work : Descriptor}
    {stream xs ys : List Row} {outcome : IetsJournal.TerminalOutcome} {before after : SQLite.Position}
    {state final current : Model} {all saved more receipts pairs hidden : Pairs}
    {page : Batch} {prior : SQLite.Rows} {s t u : World} {complete : Bool}
    {lost : Option (Item ByteArray)} {left right : List (Nat × Item ByteArray)}

private theorem Linear.prepend {ps : Pairs} {gap : List (Nat × Item ByteArray)}
    (steps : Linear (Runtime.history state gap) ps final) : Linear state ps final := by
  generalize eq : Runtime.history state gap = start at steps; cases steps with
  | gap _ calls => subst start; simpa only [Runtime.history, List.foldl_append] using Linear.gap state (gap ++ calls)
  | call before positive later =>
    subst start; exact .call (gap ++ before) (by simpa only [Runtime.history, List.foldl_append] using positive) later

private theorem Linear.append {ps qs : Pairs} (first : Linear state ps final)
    (second : Linear final qs current) : Linear state (ps ++ qs) current := by
  induction first with | gap => exact second.prepend | call before positive _ ih => exact .call before positive (ih second)

/-- The deployed named consumer uses the pure callback. For each actual
positive parent reply the registry supplies its own transition, possibly
with intervening client operations. The callback adds no state change. -/
private theorem linear_rounds {rep : World → Model → Prop} (rounds : Runtime.Rounds registry (fun _ _ => pure ()) s pairs t)
    (initial : rep s state)
    (positive : ∀ a b start item key, rep a start → registry.ensure item a = .ok (.registered key) b →
      ∃ finish, Linear start [(item, key)] finish ∧ rep b finish) :
    ∃ finish, Linear state pairs finish ∧ rep t finish := by
  induction rounds with
  | nil => exact ⟨state, .gap state [], initial⟩
  | push _ registered callback ih =>
    obtain rfl := (EIO.pure_ok callback).2; obtain ⟨_, earlier, represented⟩ := ih
    obtain ⟨_, step, later⟩ := positive _ _ _ _ _ represented registered; exact ⟨_, earlier.append step, later⟩

private theorem receipt_prefix {ps qs : Pairs} (order : ps.map Prod.fst <+: qs.map Prod.fst)
    (first : ∀ p ∈ ps, recorded current p.1 p.2) (second : ∀ p ∈ qs, recorded current p.1 p.2) : ps <+: qs := by
  obtain ⟨head, tail, eq, same, _⟩ := List.map_eq_append_iff.mp order.choose_spec.symm
  exact ⟨tail, eq ▸ congrArg (· ++ tail) (Runtime.same_pairs current head ps same
    (fun p h => second p (eq ▸ List.mem_append_left tail h)) first).symm⟩

private theorem shorter {α : Type} {a b c : List α} (x : a <+: c) (y : b <+: c) (le : a.length ≤ b.length) : a <+: b :=
  List.prefix_iff_eq_take.mpr ((List.prefix_iff_eq_take.mp x).trans (by
    conv => rhs; rw [List.prefix_iff_eq_take.mp y, List.take_take, Nat.min_eq_left le]))

private theorem selected_prefix {a b : List Row} (part : a <+: b) :
    requests limits rules grant work a <+: requests limits rules grant work b := by
  obtain ⟨_, rfl⟩ := part; rw [requests_append]; exact List.prefix_append _ _

/-- What another consumer can recover from a partial page, even when a
later conflicting row makes that whole page impossible to commit. The
count is of returned registrations on committed pages, not SQL rows. -/
public structure Recovery (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant)
    (work : Descriptor) (rows ys : List Row) (attempt receipts : Pairs) : Prop where
  /-- Exact order, keys and multiplicity as soon as this many selections are covered. -/
  exactPrefix : attempt <+: receipts ↔ attempt.length ≤ receipts.length
  /-- The selected portion cannot extend beyond the whole polled range. -/
  within : attempt.map Prod.fst <+: requests limits rules grant work rows
  /-- Covering all polled rows is sufficient, even with different page boundaries. -/
  covered : rows.length ≤ ys.length → rows <+: ys ∧ attempt <+: receipts

/-- Compare any observed prefix of parent calls with a contributing
history for the same grant and producer in a common registry. -/
private theorem History.compare
    (earlier : History sqlite ledger scope limits rules grant work stream outcome xs before state all saved)
    (order : (pairs ++ hidden).map Prod.fst <+:
      (due limits rules grant work (xs.map (·.report.1.name)) page.reports.toList).filterMap (submit grant))
    (source : xs ++ page.reports.toList <+: stream)
    (linear : Linear state (pairs ++ hidden) final)
    (later : History sqlite ledger scope limits rules grant work stream outcome ys after current more receipts)
    (common : Runtime.history final left = Runtime.history current right) :
    Recovery limits rules grant work (xs ++ page.reports.toList) ys
      (saved ++ (pairs ++ hidden)) receipts := by
  have old := earlier.recovered; have new := later.recovered
  have within : (saved ++ (pairs ++ hidden)).map Prod.fst <+: Visit.requests limits rules grant work (xs ++ page.reports.toList) := by
    obtain ⟨suffix, eq⟩ := order; rw [List.map_append, old.exactRequests, requests_append]
    exact ⟨suffix, by rw [← eq, List.append_assoc]⟩
  have keys (ord : (saved ++ (pairs ++ hidden)).map Prod.fst <+: receipts.map Prod.fst) : saved ++ (pairs ++ hidden) <+: receipts :=
    receipt_prefix (current := Runtime.history current right) ord (fun pair mem => by
      rw [← common]; apply Runtime.history_keeps final left
      exact (List.mem_append.mp mem).elim (fun p => linear.retained.1 _ _ (old.retained _ (old.returned _ p)).1) (linear.retained.2 _))
      (fun p mem => Runtime.history_keeps current right _ _ (new.retained _ (new.returned _ mem)).1)
  refine ⟨⟨List.IsPrefix.length_le, fun enough => keys (shorter (within.trans (selected_prefix source))
    (new.exactRequests ▸ selected_prefix new.prefixRows) (by simpa using enough))⟩, within, fun enough =>
    let rows := shorter source new.prefixRows enough
    ⟨rows, keys (new.exactRequests ▸ within.trans (selected_prefix rows))⟩⟩

/-- The contributing writer can differ from the client which failed. For
any authenticated read frontier, having enough receipts suffices if the
authority histories have a common continuation. -/
private theorem Pass.recovery
    (pass : Pass registry limits rules grant work prior page.reports s t complete pairs lost)
    (effect : Hidden lost hidden)
    (earlier : History sqlite ledger scope limits rules grant work stream outcome xs before state all saved)
    (opened : Opened sqlite ledger journal)
    (pinned : journal.scope = scope)
    (lookup : Lookup sqlite ledger scope grant xs before.next page.reports u)
    (read : journal.prior grant page.reports u = .ok prior s)
    (bounds : ∀ row ∈ prior, row.ordinal < before.next)
    (source : xs ++ page.reports.toList <+: stream)
    (linear : Linear state (pairs ++ hidden) final)
    (later : History sqlite ledger scope limits rules grant work stream outcome ys after current more receipts)
    (common : Runtime.history final left = Runtime.history current right) :
    Recovery limits rules grant work (xs ++ page.reports.toList) ys
      (saved ++ (pairs ++ hidden)) receipts := by
  rw [← pinned] at lookup
  exact earlier.compare (pass.requests effect (lookup.agrees opened read bounds)).1
    source linear later common

/-- Apply the authority law one call at a time. A hidden receipt is
allowed only for the parent invocation which actually raised an error.
For a refusal the represented state stops at the last positive reply. -/
public theorem Pass.linear {rep : World → Model → Prop}
    (pass : Pass registry limits rules grant work prior page.reports s t complete pairs lost)
    (initial : rep s state)
    (positive : ∀ a b start item key, rep a start →
      registry.ensure item a = .ok (.registered key) b →
      ∃ finish, Linear start [(item, key)] finish ∧ rep b finish)
    (error : ∀ a b start item cause, rep a start →
      registry.ensure item a = .error cause b →
      ∃ extra finish, Hidden (some item) extra ∧ Linear start extra finish ∧ rep b finish) :
    ∃ v extra finish, Runtime.Rounds registry (fun _ _ => pure ()) s pairs v ∧
      Hidden lost extra ∧ Linear state (pairs ++ extra) finish ∧ rep (if lost.isSome then t else v) finish := by
  obtain ⟨v, rounds, failed⟩ := pass.calls
  obtain ⟨middle, prefixCalls, represented⟩ := linear_rounds rounds initial positive
  cases lost with
  | none => exact ⟨v, [], middle, rounds, .unknown _, by simpa using prefixCalls, represented⟩
  | some item =>
    obtain ⟨cause, raised⟩ := failed item rfl
    obtain ⟨extra, finish, effect, suffixCalls, last⟩ := error _ _ _ _ _ represented raised
    exact ⟨v, extra, finish, rounds, effect, prefixCalls.append suffixCalls, last⟩

/-- Reading a matching range through the SQLite handle supplies the row
bound and retained seal. The explanation of that observed checkpoint
can use a different writer, later suffix or page partition. -/
public theorem Pass.readback {r z : World} {reopened : SQLite.Journal}
    (pass : Pass registry limits rules grant work prior page.reports s t complete pairs lost)
    (effect : Hidden lost hidden) (earlier : History sqlite ledger scope limits rules grant work stream outcome xs before state all saved)
    (opened : Opened sqlite ledger journal) (pinned : journal.scope = scope)
    (lookup : Lookup sqlite ledger scope grant xs before.next page.reports u)
    (read : journal.prior grant page.reports u = .ok prior s) (bounds : ∀ row ∈ prior, row.ordinal < before.next)
    (source : xs ++ page.reports.toList <+: stream) (linear : Linear state (pairs ++ hidden) final)
    (later : History sqlite ledger scope limits rules grant work stream outcome ys after current more receipts)
    (common : Runtime.history final left = Runtime.history current right)
    (handle : Opened sqlite ledger reopened) (same : reopened.scope = scope)
    (matched : reopened.readback grant before page.reports page.terminal r = .ok (some after) z) :
    Recorded sqlite ledger scope grant before page.reports page.terminal r z after ∧
      xs ++ page.reports.toList <+: ys ∧ saved ++ (pairs ++ hidden) <+: receipts ∧
      (∀ m, page.terminal = some m → after.terminal = some m) ∧ ∀ p ∈ saved ++ (pairs ++ hidden), recorded current p.1 p.2 := by
  have recovery := pass.recovery effect earlier opened pinned lookup read bounds source linear later common
  have observed := handle.recorded matched
  obtain ⟨rows, order⟩ := recovery.covered (by simpa [earlier.recovered.frontier, later.recovered.frontier] using observed.covers)
  exact ⟨same ▸ observed, rows, order, observed.retains, fun p mem =>
    (later.recovered.retained p (later.recovered.returned _ (order.subset mem))).1⟩

end Recovery

section RangeRecovery

variable {ε : Type} {endpoint : Endpoint ε} {sqlite ledger : System.FilePath} {journal : SQLite.Journal}
    {registry : Writer} {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant}
    {work : Descriptor} {before : SQLite.Position} {s t u v : World} {event : Event}
    {start : Hydra.AuthorityPromotion.State ByteArray} {source : Remote.PageHistory.Snapshot → Prop}
    {raw : List ByteArray} {report : ByteArray} {authority : Option String}

/-- One decoded open report at the exact grant frontier. -/
@[expose] public def openPage (work : Descriptor) (n : Nat) (event : Event) : Batch :=
  ⟨work.attempt, work.source, n, #[⟨n, event⟩], none⟩

variable {xs : List Row}

/-- OpenRelay gives the exact fresh poll used by the named scheduler.
The prior history supplies the length of the already consumed prefix. -/
private theorem relay_fresh
    (frontier : xs.length = before.next) (unsealed : before.terminal = none)
    (pull : ReportRanges.History.OpenRelay start source authority endpoint.reader work.attempt before.next s t)
    (covered : work.source :: raw <+: start.protectedLog)
    (stored : raw[before.next]? = some report)
    (parsed : IetsJournal.decodeReport report = .ok event) :
    (∃ snap, source snap ∧ Applied start snap ∧ snap.source = work.source ∧
      raw <+: snap.rows ∧ snap.outcome = none) ∧
    Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      before.next before.terminal 1 s = .ok (.ok (openPage work before.next event)) t := by
  let cursor : Remote.Cursor ByteArray Event IetsJournal.TerminalOutcome :=
    ⟨work.attempt, work.source, (xs.map (·.report)).toArray, before.terminal⟩
  have next : cursor.next = before.next := by simp [cursor, Remote.Cursor.next, frontier]
  obtain ⟨witness, result, poll, rows, _, _, terminal⟩ :=
    (show Streaming.OpenPull start source authority endpoint.reader cursor s t by unfold Streaming.OpenPull; rw [next]; exact pull).poll
      covered (by rw [next]; exact stored) parsed unsealed
  have incomplete : cursor.outcome = none := by simp [Remote.Cursor.outcome, Remote.Cursor.completedMarker, cursor, unsealed]
  simp only [Remote.poll, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, incomplete, Option.isSome_none] at poll
  refine ⟨witness, ?_⟩; apply Triple.of_ok poll; set_option experimental.vcgen true in vcgen
  · simp_all
  · rename_i _ _ hpoll_eq _ hpage hEq hu; rw [hpage, hu] at hpoll_eq; cases hEq
    obtain ⟨_, _, _, valid, rfl⟩ := poll_fresh_raw (pos := ⟨cursor.next, cursor.terminal⟩) (by simpa [cursor] using hpoll_eq)
    rw [← next]; convert hpoll_eq using 1; simp only at rows terminal
    simp [openPage, rows, terminal, valid.sameAttempt, valid.sameSource, valid.sameStart]

/-- The consumer checked prior answers and classified the complete page. -/
private def CheckedPage (journal : SQLite.Journal) (grant : RecordedGrant) (work : Descriptor)
    (before : SQLite.Position) (rows : SQLite.Rows) (s t : World) : Prop :=
  checkRows journal grant work before rows s = .ok () t

/-- The actual admission reader can return a valid active page only by
recovering an accepted prefix or by successfully admitting the same live
reply. The storage meaning of those callbacks is an adapter obligation. -/
private theorem required_admission {page : Batch} {limit : Nat} {terminal : SQLite.Seal}
    (read : (admittedReader journal grant work before endpoint.reader).readPage work.attempt before.next limit s = .ok (.page page) t)
    (exactStart : page.start = before.next)
    (valid : Remote.validatePage work.attempt work.source before.next before.terminal page limit = .ok terminal)
    (active : (page.reports.isEmpty && terminal.isNone) = false) :
    (∃ rows, journal.pending grant before s = .ok (some (rows, page.terminal)) t ∧ page.reports = rows.take limit) ∨
    (∃ x y z, journal.pending grant before s = .ok none x ∧
      (IetsJournal.reader endpoint.reader).readPage work.attempt before.next limit x = .ok (.page page) y ∧
      CheckedPage journal grant work before page.reports y z ∧ journal.accept grant before page.reports terminal z = .ok () t) := by
  dsimp only [CheckedPage]; apply Triple.of_ok read; unfold admittedReader
  set_option experimental.vcgen true in vcgen
  · simp_all; grind
  all_goals (revert active; simp_all)
  all_goals first | grind | cases ‹Option (Array Row × SQLite.Seal)› with
    | none => simp | some p => exact absurd rfl (‹∀ rows terminal, _ ≠ some (rows, terminal)› p.1 p.2)

/-- The raw reader reply and its normalized marker, with the actual
admission calls. A pending answer may be wider than this visit. Its
provenance across transactions requires protected storage history. -/
public def PollAdmission {ε : Type} (endpoint : Endpoint ε) (journal : SQLite.Journal)
    (grant : RecordedGrant) (work : Descriptor) (before : SQLite.Position)
    (limit : Nat) (s t : World) (raw page : Batch) : Prop :=
  Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
    before.next before.terminal limit s = .ok (.ok page) t ∧
  (admittedReader journal grant work before endpoint.reader).readPage work.attempt before.next limit s =
    .ok (.page raw) t ∧
  raw.start = before.next ∧ page = {raw with terminal := page.terminal} ∧
  Remote.validatePage work.attempt work.source before.next before.terminal raw limit =
    .ok page.terminal ∧
  ((∃ rows, journal.pending grant before s = .ok (some (rows, raw.terminal)) t ∧
      page.reports = rows.take limit ∧
      rows = page.reports ++ rows.extract page.reports.size) ∨
    (∃ x y z, journal.pending grant before s = .ok none x ∧
      (IetsJournal.reader endpoint.reader).readPage work.attempt before.next limit x = .ok (.page raw) y ∧
      CheckedPage journal grant work before page.reports y z ∧
      journal.accept grant before page.reports page.terminal z = .ok () t))

/-- Unpack the successful poll without confusing a retained marker with
a marker supplied by the producer on this read. -/
public theorem poll_admission {page input : Batch} {limit : Nat}
    (polled : Remote.pollFresh (admittedReader journal grant work before endpoint.reader)
      work.attempt work.source before.next before.terminal limit s = .ok (.ok page) t)
    (read : (admittedReader journal grant work before endpoint.reader).readPage work.attempt before.next limit s = .ok (.page input) t)
    (active : (page.reports.isEmpty && page.terminal.isNone) = false) :
    PollAdmission endpoint journal grant work before limit s t input page := by
  obtain ⟨exactStart, marker, valid, rfl⟩ : input.start = before.next ∧
      ∃ marker, Remote.validatePage work.attempt work.source before.next before.terminal input limit = .ok marker ∧
        page = {input with terminal := marker} := by
    apply Triple.of_ok polled; unfold Remote.pollFresh; set_option experimental.vcgen true in vcgen <;> simp_all [bind, Except.bind]
    cases valid : Remote.validatePage work.attempt work.source before.next before.terminal input limit with
    | error => simp_all
    | ok marker =>
      simp_all [pure, Except.pure]; cases marker <;> simp_all
      have h := ‹(if _ then _ else _) = Except.ok page›; split at h <;> cases h; rfl
  refine ⟨polled, read, exactStart, rfl, valid, ?_⟩
  rcases required_admission (endpoint := endpoint) read exactStart valid active with ⟨rows, pending, prefixRows⟩ | live
  · refine .inl ⟨rows, pending, prefixRows, ?_⟩
    dsimp only; rw [prefixRows]; simp; by_cases h : limit ≤ rows.size
    · rw [Nat.min_eq_left h, Array.extract_append_extract]; simp [Nat.max_eq_right h]
    · simp [Nat.min_eq_right (Nat.le_of_not_le h)]
      exact Array.toList_inj.mp (by simp [List.take_of_length_le (show rows.toList.length ≤ limit by simp; omega)])
  · exact .inr live

/-- Even a key learned through a hidden effect has a specific admission
path at its first answer. The same poll ends where the registration pass
begins. This does not authenticate a pending answer independently. -/
public theorem History.admitted_origin {scope : SQLite.Scope} {stream : List Row}
    {outcome : IetsJournal.TerminalOutcome} {pos : SQLite.Position} {state : Model}
    {all saved : Pairs} {intent : RealizationHandoff.SelectedIntent} {key : Key}
    (history : History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved)
    (positive : (intent, key) ∈ all) :
    ∃ (ε : Type) (endpoint : Endpoint ε) (journal : SQLite.Journal) (before : SQLite.Position)
      (limit : Nat) (s t : World) (page input : Batch) (row : Row) (index : Nat),
      Opened sqlite ledger journal ∧ journal.scope = scope ∧
      PollAdmission endpoint journal grant work before limit s t input page ∧
      CitedPass journal limits rules grant work page.reports t intent key ∧
      input.reports.toList[index]? = some row ∧ stream[intent.ordinal]? = some row ∧ intent.ordinal = before.next + index ∧
      (∃ earlier later, stream = earlier ++ row :: later ∧ earlier.length = intent.ordinal ∧
        intent.origin.name ∉ earlier.map (·.report.1.name)) ∧
      SuppliesIntent limits rules grant work row intent := by
  obtain ⟨ε, endpoint, journal, before, limit, s, t, page, input, row, index, poll, read,
    atInput, atStream, ordinal, _, first, opened, pinned, calls, supplied⟩ := history.polled_origin positive
  obtain ⟨_, _, observed, _, same⟩ := poll_fresh_raw poll
  have active : (page.reports.isEmpty && page.terminal.isNone) = false := by
    rw [read] at observed; cases observed; have bound := (List.getElem?_eq_some_iff.mp atInput).choose
    simp [same, Array.isEmpty, show input.reports.size ≠ 0 by simp at bound; omega]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, opened, pinned,
    poll_admission (endpoint := endpoint) poll read active, calls, atInput, atStream, ordinal, first, supplied⟩

/-- The relay can occur during this visit or before an interruption. The
second case uses the exact saved report without another producer read. -/
public def Admission (journal : SQLite.Journal) (grant : RecordedGrant) (work : Descriptor)
    (before : SQLite.Position) (event : Event) (s x y t : World) : Prop :=
  let rows : SQLite.Rows := #[⟨before.next, event⟩]
  (journal.pending grant before s = .ok none x ∧ ∃ z,
    CheckedPage journal grant work before rows y z ∧
    journal.accept grant before rows none z = .ok () t) ∨
  journal.pending grant before s = .ok (some (rows, none)) t

/-- A live or retained open report reaches the actual consumer poll. -/
private theorem Admission.poll {x y : World}
    (admitted : Admission journal grant work before event s x y t)
    (unsealed : before.terminal = none)
    (rawPoll : Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      before.next before.terminal 1 x = .ok (.ok (openPage work before.next event)) y) :
    Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal 1 s = .ok (.ok (openPage work before.next event)) t := by
  obtain ⟨n, marker⟩ := before; change marker = none at unsealed; subst marker
  have rawRead : (IetsJournal.reader endpoint.reader).readPage work.attempt n 1 x = .ok (.page (openPage work n event)) y := by
    obtain ⟨_, page, read, _, same⟩ := poll_fresh_raw (pos := ⟨n, none⟩) rawPoll; exact same ▸ read
  have valid : Remote.validatePage work.attempt work.source n none (openPage work n event) 1 = .ok none := by
    simp [Remote.validatePage, openPage, bind, Except.bind]; rfl
  have read : (admittedReader journal grant work ⟨n, none⟩ endpoint.reader).readPage work.attempt n 1 s =
      .ok (.page (openPage work n event)) t := by
    apply Triple.ok_of; unfold admittedReader
    rcases admitted with ⟨unread, z, checked, saved⟩ | replay <;>
      (set_option experimental.vcgen true in vcgen <;> simp_all [CheckedPage, openPage] <;> grind)
  apply Triple.ok_of; unfold Remote.pollFresh
  set_option experimental.vcgen true in vcgen <;> simp_all [openPage, bind, Except.bind, pure, Except.pure]

variable {registrations : RegistrationSource} {store : Store} {resolve : String → Option (Endpoint ε)}
    {config : Config} {a b c : World}

variable {job : Iets.Job} {rule : Rule} {path : Option String} {line : String}

variable {base : Model} {calls : List (Nat × Item ByteArray)}

/-- Authenticate every protected byte row at its absolute ordinal in the
same producer history used by both checkpoint explanations. -/
public def Aligned (raw : List ByteArray) (stream : List Row) : Prop :=
  ∀ n bytes, raw[n]? = some bytes → ∃ event, IetsJournal.decodeReport bytes = .ok event ∧
    stream[n]? = some (⟨n, event⟩ : Row)

variable {stream ys : List Row} {after : SQLite.Position} {outcome : IetsJournal.TerminalOutcome}
    {state current : Model} {all saved more receipts : Pairs}
    {handle : SQLite.Journal} {r z : World}

private theorem extended
    (old : xs <+: stream) (frontier : xs.length = before.next)
    (later : ys <+: stream) (covers : before.next + 1 ≤ ys.length)
    (aligned : Aligned raw stream) (stored : raw[before.next]? = some report)
    (parsed : IetsJournal.decodeReport report = .ok event) :
    xs ++ [⟨before.next, event⟩] <+: ys := by
  obtain ⟨e, decoded, entry⟩ := aligned _ _ stored
  obtain rfl := Except.ok.inj (decoded.symm.trans parsed)
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp entry
  refine shorter (List.prefix_iff_eq_take.mpr ?_) later (by simpa [frontier] using covers)
  rw [List.length_append, List.length_singleton, frontier, List.take_succ_eq_append_getElem bound,
    atIndex, ← frontier, ← List.prefix_iff_eq_take.mp old]

end RangeRecovery

section OpenRange

variable {sqlite ledger : System.FilePath} {scope : SQLite.Scope}
    {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant}
    {work : Descriptor} {raw : List ByteArray} {stream xs : List Row}
    {source : Remote.PageHistory.Snapshot → Prop} {state final : Model}
    {pairs all saved : Pairs} {attempts : Attempts} {commit : Bool}
    {event : Event} {outcome : IetsJournal.TerminalOutcome}

/-- The actual selected route up to the cursor read. The configured
policy is checked against the grant at each visit, including retries. -/
public def Ready {ε : Type} (sqlite : System.FilePath) (registrations : RegistrationSource)
    (store : Store) (resolve : String → Option (Endpoint ε)) (endpoint : Endpoint ε)
    (config : Config) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor)
    (entry position : World) : Prop :=
  NamedCapacity.interpret grant.call.request.descriptor = .ok work ∧
  rules = config.selections.filter (fun rule =>
    rule.authority == work.authority && rule.profile == work.profile) ∧
  rules.isEmpty = false ∧ config.reportPage.getD 32 = 1 ∧
  resolve work.authority = some endpoint ∧
  IetsInventoryProfile.ofBinding work.profileBinding = .ok none ∧
  ∃ checked, Checked sqlite registrations grant rules entry checked ∧
    NamedCapacity.confirm store endpoint grant.call checked = .ok (.ok (work, grant.assignment)) position

/-- A selected visit with a completed registration loop. The byte at
the current offset must already be protected for this relay. Later
bytes in the common stream need not exist yet. Checkpoint publication
is an observation of storage, independent of the reply. -/
public inductive OpenVisit (sqlite ledger : System.FilePath) (scope : SQLite.Scope)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor)
    (source : Remote.PageHistory.Snapshot → Prop) (raw : List ByteArray) (xs : List Row)
    (state final : Model) (event : Event) (pairs : Pairs) (commit : Bool) : Prop where
  /-- Any visit can use a newly opened reader and registry. The registry
  comparison is ordered after all effects of the previous visit. -/
  | issued {ε : Type} {endpoint : Endpoint ε} {journal : SQLite.Journal} {registry : Writer}
      {start : Hydra.AuthorityPromotion.State ByteArray} {report : ByteArray}
      {prior : SQLite.Rows} {a b c s t x y : World}
      (opened : Opened sqlite ledger journal) (pinned : journal.scope = scope)
      (ready : ∃ registrations store resolve config entry,
        Ready sqlite registrations store resolve endpoint config rules grant work entry a)
      (position : journal.position grant a = .ok ⟨xs.length, none⟩ b)
      (pull : ReportRanges.History.OpenRelay start source (some work.authority) endpoint.reader
        work.attempt xs.length x y)
      (admitted : Admission journal grant work ⟨xs.length, none⟩ event b x y c)
      (covered : work.source :: raw.take (xs.length + 1) <+: start.protectedLog)
      (stored : raw[xs.length]? = some report)
      (parsed : IetsJournal.decodeReport report = .ok event)
      (lookup : Lookup sqlite ledger journal.scope grant xs xs.length #[⟨xs.length, event⟩] c)
      (read : journal.prior grant #[⟨xs.length, event⟩] c = .ok prior s)
      (bounds : ∀ row ∈ prior, row.ordinal < xs.length)
      (passed : Pass registry limits rules grant work prior #[⟨xs.length, event⟩] s t true pairs none)
      (linear : Linear state pairs final)
      (write : CheckpointWrite journal grant ⟨xs.length, none⟩
        (openPage work xs.length event) t true commit) :
      OpenVisit sqlite ledger scope limits rules grant work source raw xs state final event pairs commit

/-- Every visit uses the original byte at this position, with a positive
registry response for exactly the ordered requests of this page. -/
public theorem OpenVisit.calls
    (visit : OpenVisit sqlite ledger scope limits rules grant work source raw xs state final event pairs commit) :
    (∃ report, raw[xs.length]? = some report ∧ IetsJournal.decodeReport report = .ok event) ∧
    pairs.map Prod.fst = (due limits rules grant work (xs.map (·.report.1.name))
      [⟨xs.length, event⟩]).filterMap (submit grant) ∧
    Runtime.Keeps state final ∧ ∀ p ∈ pairs, recorded final p.1 p.2 := by
  cases visit with
  | issued opened _ _ _ _ _ _ stored parsed lookup read bounds passed linear _ =>
    have exactPage := (passed.requests (.unknown none) (xs := xs) (lookup.agrees opened read bounds)).2 rfl
    exact ⟨⟨_, stored, parsed⟩, exactPage.2.2, linear.retained⟩

/-- One assigned producer and policy across restarts. Record every
completed pass, counting only published checkpoints toward the cursor.
Supply the source qualification and indexed producer bytes across
all visits. Each consumer checks the assignment and rule set. -/
public inductive OpenRun (sqlite ledger : System.FilePath) (scope : SQLite.Scope)
    (limits : Array Limit) (rules : Array Rule) (grant : RecordedGrant) (work : Descriptor)
    (source : Remote.PageHistory.Snapshot → Prop) (raw : List ByteArray) :
    List Row → Model → Attempts → Prop where
  /-- A fresh cursor can begin on a registry with earlier bindings. -/
  | start (initial : Model) :
      OpenRun sqlite ledger scope limits rules grant work source raw [] initial []
  /-- A published page advances one ordinal. Losing its reply does not
  decide whether publication took place. -/
  | step {xs state final event pairs commit attempts : _}
      (earlier : OpenRun sqlite ledger scope limits rules grant work source raw xs state attempts)
      (visit : OpenVisit sqlite ledger scope limits rules grant work source raw xs state final event pairs commit) :
      OpenRun sqlite ledger scope limits rules grant work source raw
        (if commit then xs ++ [⟨xs.length, event⟩] else xs) final
        (attempts ++ [(commit, pairs)])

/-- The successful, checkpointed calls in attempt order. -/
public def savedCalls (attempts : Attempts) : Pairs :=
  attempts.flatMap fun attempt => if attempt.1 then attempt.2 else []

/-- Each contributing visit really polled the checked byte and original
producer. The resulting history has one ordered list of receipts, including
retries, and a second list containing precisely the published passes. -/
public theorem OpenRun.history
    (run : OpenRun sqlite ledger scope limits rules grant work source raw xs state attempts)
    (aligned : Aligned raw stream) :
    History sqlite ledger scope limits rules grant work stream outcome xs ⟨xs.length, none⟩ state
      (attempts.flatMap Prod.snd) (savedCalls attempts) := by
  induction run with
  | start initial => exact .start initial
  | @step xs _ _ _ _ commit _ _ visit ih =>
    cases visit with
    | @issued ε endpoint _ _ _ report _ _ _ _ _ _ _ _ opened pinned _ pos pull admitted
        covered stored parsed lookup read bounds passed linear write =>
      have localRow : (raw.take (xs.length + 1))[xs.length]? = some report := by
        rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), stored]
      obtain ⟨_, rawPoll⟩ := relay_fresh (before := ⟨xs.length, none⟩) ih.recovered.frontier rfl pull covered localRow parsed
      have more := extended (before := ⟨xs.length, none⟩) ih.recovered.prefixRows rfl (List.prefix_refl stream)
        (by obtain ⟨_, _, entry⟩ := aligned _ _ stored; exact (List.getElem?_eq_some_iff.mp entry).choose) aligned stored parsed
      have result := History.visit (endpoint := endpoint) ih opened pinned pos (admitted.poll rfl rawPoll) more rfl
        (by intro _ _ h; cases h) lookup read bounds passed (.unknown none) (by simpa using linear) write
      cases commit <;> simpa [savedCalls, openPage] using result

/-- The observed cursors of the contributing visits explain the exact
committed prefix. The next ordinal counts durable effects, including
those that returned an exception. -/
public theorem OpenRun.frontier
    (run : OpenRun sqlite ledger scope limits rules grant work source raw xs state attempts)
    (aligned : Aligned raw stream) :
    xs = stream.take (attempts.filter Prod.fst).length ∧
      (savedCalls attempts).map Prod.fst = requests limits rules grant work xs ∧
      ∀ p ∈ attempts.flatMap Prod.snd, recorded state p.1 p.2 := by
  have ok := (run.history (outcome := .completed) aligned).recovered
  have count : xs.length = (attempts.filter Prod.fst).length := by
    clear ok; induction run with | start => rfl | @step _ _ _ _ _ commit _ _ _ ih => cases commit <;> simp [ih]
  exact ⟨count ▸ List.prefix_iff_eq_take.mp ok.prefixRows, ok.exactRequests, fun p h => (ok.retained p h).1⟩

/-- Recover both the evidence used for the first selected answer and
the actual sequence of registry calls containing it. These are the
occurrences that can be followed into submission and checked Start.
No worker availability or Start is inferred here. -/
public theorem OpenRun.selected (run : OpenRun sqlite ledger scope limits rules grant work source raw xs state attempts)
    (aligned : Aligned raw stream) {rule : Rule} {job : Iets.Job} {path : Option String} {line earlier rest ordinal}
    (found : xs = earlier ++ ⟨ordinal, ⟨rule.name, .ok job⟩, line⟩ :: rest)
    (fresh : rule.name ∉ earlier.map (·.report.1.name)) (chosen : rule ∈ rules) (output : (rule.output, path) ∈ job.outputs) :
    ordinal = earlier.length ∧ ∃ bytes key,
      let item : Item ByteArray := ⟨⟨parent grant, rule.name, rule.output⟩, ordinal, bytes⟩
      build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
        ordinal, rule.name, job⟩ rule.output = .ok bytes ∧
      (item, key) ∈ savedCalls attempts ∧ recorded state item key ∧
      (∀ bound, state.ensure bound item = (.registered key, state)) ∧
      ∃ journal registry prior before page s t u v calls,
        Opened sqlite ledger journal ∧ journal.scope = scope ∧
        Registered registry limits rules grant work prior page.reports s t ∧
        Runtime.Rounds registry (fun _ _ => pure ()) s calls t ∧ (item, key) ∈ calls ∧
        registry.ensure item u = .ok (.registered key) v ∧ CheckpointWrite journal grant before page t true true := by
  have history := run.history (outcome := .completed) aligned
  obtain ⟨bytes, key, built, member, binding⟩ := history.first found fresh chosen output
  have atRow := congrArg (·[earlier.length]?) history.recovered.ordinals; simp [found] at atRow
  exact ⟨by omega, bytes, key, built, member, binding, fun bound => state.ensure_replay bound _ _ binding, history.receipt member⟩

variable {ε : Type} {registrations : RegistrationSource} {store : Store} {resolve : String → Option (Endpoint ε)}
    {endpoint : Endpoint ε} {config : Config} {journal : SQLite.Journal} {registry : Writer}
    {entry a b c : World} {before : SQLite.Position} {page : Batch}

/-- A successful append on this path also witnesses the actual
scheduler return. For a lost acknowledgment use Registered.aborts.
An abandoned write does not imply either return. -/
public theorem Ready.acknowledged {s t u : World} {prior : SQLite.Rows}
    (ready : Ready sqlite registrations store resolve endpoint config rules grant work entry a)
    (position : journal.position grant a = .ok before b)
    (polled : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal 1 b = .ok (.ok page) c)
    (proceed : (page.reports.isEmpty && page.terminal.isNone) = false)
    (read : journal.prior grant page.reports c = .ok prior s) (bounds : ∀ row ∈ prior, row.ordinal < before.next)
    (done : Submitted sqlite registrations journal registry limits rules grant work prior before page s t (.ok () u)) :
    Returned sqlite registrations store resolve journal registry limits config grant entry u := by
  obtain ⟨parsed, matched, active, width, route, mode, check, checked, confirmed⟩ := ready
  obtain ⟨_, table, items, registered, rfl, wrote⟩ := done
  refine ⟨!page.reports.isEmpty && page.terminal.all (before.next + page.reports.size < ·.reportCount), ?_⟩
  unfold Checked at checked; unfold advance advanceUsing; apply Triple.ok_of
  set_option experimental.vcgen true in vcgen
  · exact fun pref _ b st => b = pref.foldl restore (initial grant work) ∧ st = s
  all_goals revert bounds
  all_goals simp_all +zetaDelta [rulesFor, List.foldl_append, Array.foldl_toList, restore, initial, build, parent]
  all_goals first | grind | (refine ⟨_, Array.mem_toList_iff.mp ?_, ‹_›⟩; simp_all)

end OpenRange

/-- Concrete SQLite checkpoint-journal descriptor inhabiting `CheckpointJournal`. -/
@[expose] public def sqliteCheckpointJournal (sqlite ledger : System.FilePath) : CheckpointJournal where
  Position := SQLite.Position
  next := SQLite.Position.next
  terminal := SQLite.Position.terminal
  Scope := SQLite.Scope
  Handle := SQLite.Journal
  Grant := RecordedGrant
  grantCall := RecordedGrant.call
  Opened := Opened sqlite ledger
  scopeOf := SQLite.Journal.scope

/-- Concrete SQLite adapter conformance instance for the backend-neutral
checkpoint-journal `Port`, mechanically verified against `History.saved_iff`,
`History.admitted_origin`, `History.drained`, and `OpenRun.selected`. -/
public def sqlitePort (sqlite ledger : System.FilePath) :
    Port (sqliteCheckpointJournal sqlite ledger) where
  requests := fun limits rules grant work xs =>
    Visit.requests limits rules grant work xs
  buildEvidence := build
  parentAttempt := parent
  History := fun scope limits rules grant work stream outcome xs pos state all saved =>
    Visit.History sqlite ledger scope limits rules grant work stream outcome xs pos state all saved
  AdmittedOrigin := fun scope limits rules grant work stream intent key =>
    ∃ (ε : Type) (endpoint : Endpoint ε) (journal : SQLite.Journal) (before : SQLite.Position)
      (limit : Nat) (s t : World) (page input : Batch) (row : Row) (index : Nat),
      Opened sqlite ledger journal ∧ journal.scope = scope ∧
      PollAdmission endpoint journal grant work before limit s t input page ∧
      CitedPass journal limits rules grant work page.reports t intent key ∧
      input.reports.toList[index]? = some row ∧ stream[intent.ordinal]? = some row ∧
      intent.ordinal = before.next + index ∧
      (∃ earlier later, stream = earlier ++ row :: later ∧ earlier.length = intent.ordinal ∧
        intent.origin.name ∉ earlier.map (·.report.1.name)) ∧
      SuppliesIntent limits rules grant work row intent
  saved_iff := fun h p => h.saved_iff p
  admitted_origin := fun h p => h.admitted_origin p
  drained := fun h hm hn => h.drained hm hn
  OpenRun := fun scope limits rules grant work source raw xs state attempts =>
    Visit.OpenRun sqlite ledger scope limits rules grant work source raw xs state attempts
  Aligned := Aligned
  savedCalls := Visit.savedCalls
  DispatchedWrite := fun scope grant item key =>
    ∃ (limits : Array Limit) (rules : Array Rule) (work : Descriptor)
      (journal : SQLite.Journal) (registry : Writer) (prior : SQLite.Rows)
      (before : SQLite.Position) (page : Batch) (s t u v : World) (calls : Pairs),
      Opened sqlite ledger journal ∧ journal.scope = scope ∧
      Registered registry limits rules grant work prior page.reports s t ∧
      Runtime.Rounds registry (fun _ _ => pure ()) s calls t ∧ (item, key) ∈ calls ∧
      registry.ensure item u = .ok (.registered key) v ∧
      CheckpointWrite journal grant before page t true true
  open_selected := fun run aligned found fresh chosen output => by
    obtain ⟨hord, bytes, key, hbuild, hsaved, hrec, hrep,
      journal, registry, prior, before, page, s, t, u, v, calls,
      hopen, hscope, hreg, hrounds, hmem, hensure, hwrite⟩ :=
      run.selected aligned found fresh chosen output
    exact ⟨hord, bytes, key, hbuild, hsaved, hrec, hrep,
      _, _, _, journal, registry, prior, before, page, s, t, u, v, calls,
      hopen, hscope, hreg, hrounds, hmem, hensure, hwrite⟩

end Hydra.Controller.NamedEvaluationMaterialization.Visit
