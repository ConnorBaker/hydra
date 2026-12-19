module

public import HydraSystemLaws.Queue.NamedEvaluationMaterialization.Recovery
public import HydraSystemLaws.Queue.NamedEvaluationMaterialization.ReceiptOrigin
public import HydraQueueSQLiteLaws.ReportMaterialization.Streaming
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Visit
import all HydraSystemLaws.Queue.NamedEvaluationMaterialization.History
import all HydraSystemLaws.Queue.NamedEvaluationMaterialization.Readback
import all HydraSystemLaws.Queue.NamedEvaluationMaterialization.Recovery
import all HydraRegistryLaws.Execution.RealizationRegistration
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Prior
import all HydraQueueSQLite.NamedEvaluationMaterialization
import all HydraQueueLaws.Registry.ReportMaterialization.History
import all HydraRegistryLaws.Protocol.ReportMaterialization
import all HydraEvaluationApi.Remote
import all HydraIngestion.Remote
import HydraFoundationProof.WP

/-! A protected open report through the named consumer. The handler,
the range pull and the scheduler reader must be paired by the deployment.
Registry retention is separate from checkpoint durability. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion (Key)
open Hydra.Completion.ResourceReservation (Limit Store)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Controller.ReportMaterialization
open Hydra.Evaluator
open Hydra.Protocol.ReportMaterialization (recorded)
open Hydra.Evaluator.Remote.PageHistory (Applied)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld

private theorem eio_bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β}
    {b : β} {s t : Token} (h : (x >>= f) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
  subst_vars
  apply Exists.intro; apply Exists.intro; constructor <;> assumption

private theorem eio_pure_ok {ε α : Type} {a b : α} {s t : Token}
    (h : (pure a : EIO ε α) s = .ok b t) : a = b ∧ s = t := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> assumption

private theorem eio_pure_eq {ε α : Type} (a : α) (s : Token) :
    (pure a : EIO ε α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen

private theorem eio_throw_ok {ε α : Type} {e : ε} {b : α} {s t : Token}
    (h : (throw e : EIO ε α) s = .ok b t) : False := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen
local notation "Writer" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome
local notation "Model" => Hydra.Realization.Registration.State Journal.Attempt (List String) String ByteArray
local notation "Row" => Journal.ReportAt (Iets.Report × String)
local notation "Pairs" => List (Item ByteArray × Key)
local notation "Event" => Iets.Report × String

variable {ε : Type} {endpoint : Endpoint ε} {sqlite ledger : System.FilePath} {journal : SQLite.Journal}
    {registry : Writer} {limits : Array Limit} {rules : Array Rule} {grant : RecordedGrant}
    {work : Descriptor} {before : SQLite.Position} {s t u v : Token} {event : Event}
    {start : Hydra.AuthorityPromotion.State ByteArray} {source : Remote.PageHistory.Snapshot → Prop}
    {raw : List ByteArray} {report : ByteArray} {authority : Option String}

/-- One decoded open report at the exact grant frontier. -/
@[expose] public def openPage (work : Descriptor) (n : Nat) (event : Event) : Batch :=
  ⟨work.attempt, work.source, n, #[⟨n, event⟩], none⟩

variable {xs : List Row}

/-- OpenRelay gives the exact fresh poll used by the named scheduler.
The prior history supplies the length of the already consumed prefix. -/
public theorem relay_fresh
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
  have relay : Streaming.OpenPull start source authority endpoint.reader cursor s t := by
    unfold Streaming.OpenPull
    rw [next]
    exact pull
  obtain ⟨witness, result, poll, rows, _, _, terminal⟩ :=
    relay.poll covered (by rw [next]; exact stored) parsed unsealed
  refine ⟨witness, ?_⟩
  have incomplete : cursor.outcome = none := by
    simp [Remote.Cursor.outcome, Remote.Cursor.completedMarker, cursor, unsealed]
  simp only [Remote.poll, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    incomplete, Option.isSome_none] at poll
  obtain ⟨answer, _, fresh, ret⟩ := eio_bind_ok poll
  cases answer with
  | error => cases (eio_pure_ok ret).1
  | ok page =>
    obtain ⟨hEq, rfl⟩ := eio_pure_ok ret
    cases hEq
    let checkpoint : Hydra.Protocol.EvaluationPages.Cursor ByteArray IetsJournal.TerminalOutcome :=
      ⟨cursor.attempt, cursor.source, cursor.next, cursor.terminal⟩
    obtain ⟨_, input, _, valid, rfl⟩ := Remote.Poll.fresh (before := checkpoint) fresh
    rw [← next]
    convert fresh using 1
    simp only at rows terminal
    simp [openPage, rows, terminal, valid.sameAttempt, valid.sameSource, valid.sameStart]
    exact ⟨rfl, rfl, rfl⟩

/-- The consumer checked prior answers and classified the complete page. -/
public def CheckedPage (journal : SQLite.Journal) (grant : RecordedGrant) (work : Descriptor)
    (before : SQLite.Position) (rows : SQLite.Rows) (s t : Token) : Prop :=
  checkRows journal grant work before rows s = .ok () t

/-- The actual admission reader can return a valid active page only by
recovering an accepted prefix or by successfully admitting the same live
reply. The storage meaning of those callbacks is an adapter obligation. -/
public theorem required_admission {page : Batch} {limit : Nat} {terminal : SQLite.Seal}
    (read : (admittedReader journal grant work before endpoint.reader).readPage
      work.attempt before.next limit s = .ok (.page page) t)
    (exactStart : page.start = before.next)
    (valid : Remote.validatePage work.attempt work.source before.next before.terminal page limit =
      .ok terminal)
    (active : (page.reports.isEmpty && terminal.isNone) = false) :
    (∃ rows, journal.pending grant before s = .ok (some (rows, page.terminal)) t ∧
      page.reports = rows.take limit) ∨
    (∃ x y z, journal.pending grant before s = .ok none x ∧
      (IetsJournal.reader endpoint.reader).readPage work.attempt before.next limit x = .ok (.page page) y ∧
      CheckedPage journal grant work before page.reports y z ∧
      journal.accept grant before page.reports terminal z = .ok () t) := by
  unfold admittedReader at read
  obtain ⟨saved, x, pending, read⟩ := eio_bind_ok read
  cases saved with
  | some pair =>
    obtain ⟨rows, marker⟩ := pair
    obtain ⟨hEq, rfl⟩ := eio_pure_ok read
    cases hEq
    exact .inl ⟨rows, pending, rfl⟩
  | none =>
    obtain ⟨result, y, live, read⟩ := eio_bind_ok read
    cases result with
    | page raw =>
      dsimp only at read
      split at read
      · cases (eio_pure_ok read).1
        simp [exactStart] at *
      generalize observed : Remote.validatePage work.attempt work.source before.next
        before.terminal raw limit = answer at read
      cases answer with
      | error =>
        cases (eio_pure_ok read).1
        cases observed.symm.trans valid
      | ok marker =>
        dsimp only at read
        split at read
        · cases (eio_pure_ok read).1
          cases Except.ok.inj (observed.symm.trans valid)
          simp [active] at *
        obtain ⟨⟨⟩, z, checked, read⟩ := eio_bind_ok read
        obtain ⟨⟨⟩, _, accepted, read⟩ := eio_bind_ok read
        obtain ⟨hEq, rfl⟩ := eio_pure_ok read
        cases hEq
        cases Except.ok.inj (observed.symm.trans valid)
        exact .inr ⟨x, y, z, pending, live, checked, accepted⟩
    | _ => cases (eio_pure_ok read).1

/-- The raw reader reply and its normalized marker, with the actual
admission calls. A pending answer may be wider than this visit. Its
provenance across transactions requires protected storage history. -/
public def PollAdmission {ε : Type} (endpoint : Endpoint ε) (journal : SQLite.Journal)
    (grant : RecordedGrant) (work : Descriptor) (before : SQLite.Position)
    (limit : Nat) (s t : Token) (raw page : Batch) : Prop :=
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
    (read : (admittedReader journal grant work before endpoint.reader).readPage
      work.attempt before.next limit s = .ok (.page input) t)
    (active : (page.reports.isEmpty && page.terminal.isNone) = false) :
    PollAdmission endpoint journal grant work before limit s t input page := by
  refine ⟨polled, read, ?_⟩
  unfold Remote.pollFresh at polled
  split at polled
  · cases (eio_pure_ok polled).1
  erw [EIO.bind_of_ok _ read] at polled
  dsimp only at polled
  split at polled
  · cases (eio_pure_ok polled).1
  rename_i start
  have exactStart : input.start = before.next := by simpa using start
  generalize valid : Remote.validatePage work.attempt work.source before.next before.terminal
    input limit = answer at polled
  have polled' := (eio_pure_ok polled).1
  cases answer with
  | error => cases polled'
  | ok marker =>
    have normalized : page = {input with terminal := marker} := by
      cases marker with
      | none => cases polled'; rfl
      | some m =>
        simp only [bind, Except.bind] at polled'
        split at polled' <;> cases polled'
        rfl
    subst page
    refine ⟨exactStart, rfl, rfl, ?_⟩
    rcases required_admission (endpoint := endpoint) read exactStart valid active with
      ⟨rows, pending, prefixRows⟩ | live
    · refine .inl ⟨rows, pending, prefixRows, ?_⟩
      dsimp only
      rw [prefixRows]
      simp
      by_cases h : limit ≤ rows.size
      · rw [Nat.min_eq_left h, Array.extract_append_extract]
        simp [Nat.max_eq_right h]
      · have le : rows.size ≤ limit := by omega
        simp [Nat.min_eq_right le]
        apply Array.toList_inj.mp
        simp [List.take_of_length_le (show rows.toList.length ≤ limit by simpa)]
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
      (limit : Nat) (s t : Token) (page input : Batch) (row : Row) (index : Nat),
      Opened sqlite ledger journal ∧ journal.scope = scope ∧
      PollAdmission endpoint journal grant work before limit s t input page ∧
      CitedPass journal limits rules grant work page.reports t intent key ∧
      input.reports.toList[index]? = some row ∧
      stream[intent.ordinal]? = some row ∧ intent.ordinal = before.next + index ∧
      (∃ earlier later, stream = earlier ++ row :: later ∧ earlier.length = intent.ordinal ∧
        intent.origin.name ∉ earlier.map (·.report.1.name)) ∧
      SuppliesIntent limits rules grant work row intent := by
  obtain ⟨ε, endpoint, journal, before, limit, s, t, page, input, row, index, poll, read,
    atInput, atStream, ordinal, _, first, opened, pinned, calls, supplied⟩ := history.polled_origin positive
  have active : (page.reports.isEmpty && page.terminal.isNone) = false := by
    obtain ⟨_, other, observed, _, same⟩ := Remote.Poll.fresh
      (before := ⟨work.attempt, work.source, before.next, before.terminal⟩) poll
    rw [read] at observed
    cases observed
    have bound := (List.getElem?_eq_some_iff.mp atInput).choose
    simp [same, Array.isEmpty, show input.reports.size ≠ 0 by simp at bound; omega]
  exact ⟨ε, endpoint, journal, before, limit, s, t, page, input, row, index, opened, pinned,
    poll_admission (endpoint := endpoint) poll read active, calls, atInput, atStream, ordinal, first, supplied⟩

/-- The relay can occur during this visit or before an interruption. The
second case uses the exact saved report without another producer read. -/
public def Admission (journal : SQLite.Journal) (grant : RecordedGrant) (work : Descriptor)
    (before : SQLite.Position) (event : Event) (s x y t : Token) : Prop :=
  let rows : SQLite.Rows := #[⟨before.next, event⟩]
  (journal.pending grant before s = .ok none x ∧ ∃ z,
    CheckedPage journal grant work before rows y z ∧
    journal.accept grant before rows none z = .ok () t) ∨
  journal.pending grant before s = .ok (some (rows, none)) t

/-- A live or retained open report reaches the actual consumer poll. -/
public theorem Admission.poll {x y : Token}
    (admitted : Admission journal grant work before event s x y t)
    (unsealed : before.terminal = none)
    (rawPoll : Remote.pollFresh (IetsJournal.reader endpoint.reader) work.attempt work.source
      before.next before.terminal 1 x = .ok (.ok (openPage work before.next event)) y) :
    Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal 1 s = .ok (.ok (openPage work before.next event)) t := by
  obtain ⟨n, marker⟩ := before
  change marker = none at unsealed
  subst marker
  let pos : SQLite.Position := ⟨n, none⟩
  have rawRead : (IetsJournal.reader endpoint.reader).readPage work.attempt n 1 x =
      .ok (.page (openPage work n event)) y := by
    obtain ⟨_, page, read, _, same⟩ := Remote.Poll.fresh
      (before := ⟨work.attempt, work.source, n, none⟩) rawPoll
    change openPage work n event = page at same
    exact same ▸ read
  have valid : Remote.validatePage work.attempt work.source n none (openPage work n event) 1 =
      .ok none := by
    simp [Remote.validatePage, openPage, bind, Except.bind]
    rfl
  have read : (admittedReader journal grant work pos endpoint.reader).readPage work.attempt n 1 s =
      .ok (.page (openPage work n event)) t := by
    unfold admittedReader
    dsimp only
    rcases admitted with ⟨unread, z, checked, saved⟩ | replay
    · erw [EIO.bind_of_ok _ unread]
      dsimp only [pos]
      erw [EIO.bind_of_ok _ rawRead]
      simp only [show (openPage work n event).start = n from rfl, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, valid]
      simp only [show (openPage work n event).reports.isEmpty = false from rfl, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte]
      unfold CheckedPage at checked
      erw [EIO.bind_of_ok _ checked, EIO.bind_of_ok _ saved]
      exact eio_pure_eq _ t
    · erw [EIO.bind_of_ok _ replay]
      exact eio_pure_eq _ t
  unfold Remote.pollFresh
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  erw [EIO.bind_of_ok _ read]
  simp only [show (openPage work n event).start = n from rfl, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, valid]
  exact eio_pure_eq _ t

variable {registrations : RegistrationSource} {store : Store} {resolve : String → Option (Endpoint ε)}
    {config : Config} {a b c : Token}

/-- On the selected route, a returned scheduler action with this
one-report poll had to run the registration loop and append that report.
Neither a quiet poll nor the unselected branch could give this result. -/
public theorem appended_open
    (done : Returned sqlite registrations store resolve journal registry limits config grant a t)
    (decoded : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule =>
        rule.authority == work.authority && rule.profile == work.profile))
    (active : rules.isEmpty = false)
    (checked : Checked sqlite registrations grant rules a b)
    (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (position : journal.position grant c = .ok before s)
    (width : config.reportPage.getD 32 = 1)
    (poll : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal 1 s = .ok (.ok (openPage work before.next event)) u) :
    Appended journal registry limits rules grant work before (openPage work before.next event) u t := by
  obtain ⟨w, rs, p, parsed, policy, sel, branch⟩ := returned done
  have eq := Except.ok.inj (parsed.symm.trans decoded)
  subst w
  rw [← matched] at policy
  subst rs
  unfold Checked at sel checked
  obtain rfl := (EST.Out.ok.inj (sel.symm.trans checked)).2
  rcases branch with ⟨empty, _⟩ | ⟨_, reader, q, routed, confirmation, _, observed⟩
  · simp [active] at empty
  obtain rfl := Option.some.inj (routed.symm.trans route)
  obtain rfl := (EST.Out.ok.inj (confirmation.symm.trans confirmed)).2
  obtain ⟨pos, x, result, y, atPos, got, alternatives⟩ := observed
  obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj (atPos.symm.trans position)
  rw [width] at got
  obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj (got.symm.trans poll)
  rcases alternatives with ⟨bad, _⟩ | ⟨page, same, idle | ⟨_, advanced⟩⟩
  · contradiction
  · cases same
    cases idle.1
  · cases same
    exact advanced

variable {job : Iets.Job} {rule : Rule} {path : Option String} {line : String}

private theorem at_output {items : List (Item (Except String ByteArray))}
    {item : Item (Except String ByteArray)}
    (calls : Confirmed registry grant work.attempt s items t) (present : item ∈ items) :
    ∃ earlier rest bytes key i j, items = earlier ++ item :: rest ∧
      Confirmed registry grant work.attempt s earlier i ∧ item.evidence = .ok bytes ∧
      registry.ensure (rekey grant item bytes) i = .ok (.registered key) j := by
  induction calls with
  | nil => contradiction
  | @push earlier u v last bytes key prior _ built got ih =>
    rcases List.mem_append.mp present with old | final
    · obtain ⟨first, rest, b, k, i, j, eq, h⟩ := ih old
      exact ⟨first, rest ++ [last], b, k, i, j, by rw [eq]; simp, h⟩
    · cases List.mem_singleton.mp final
      exact ⟨earlier, [], _, _, _, _, rfl, prior, built, got⟩

/-- Only calls actually reached from this prior read, in the ordered
registration loop for this page, need a matching reference transition. -/
public def Compared (registry : Writer) (base : Model) (calls : List (Nat × Item ByteArray))
    (journal : SQLite.Journal) (grant : RecordedGrant) (work : Descriptor)
    (rows : SQLite.Rows) (s : Token) (items : List (Item (Except String ByteArray))) : Prop :=
  ∀ prior x earlier item rest bytes key i j,
    journal.prior grant rows s = .ok prior x →
    items = earlier ++ item :: rest →
    Confirmed registry grant work.attempt x earlier i →
    item.evidence = .ok bytes →
    registry.ensure (rekey grant item bytes) i = .ok (.registered key) j →
    ∃ front tail upper next, calls = front ++ (upper, rekey grant item bytes) :: tail ∧
      (Runtime.history base front).ensure upper (rekey grant item bytes) = (.registered key, next)

variable {base : Model} {calls : List (Nat × Item ByteArray)}

/-- The first answer for this selected name produces a positive parent
registration between the prior query and the checkpoint write. -/
public theorem selected_open
    (done : Appended journal registry limits rules grant work before
      (openPage work before.next (⟨rule.name, .ok job⟩, line)) u t)
    (opened : Opened sqlite ledger journal)
    (lookup : Lookup sqlite ledger journal.scope grant xs before.next
      #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩] u)
    (fresh : rule.name ∉ xs.map (·.report.1.name))
    (chosen : rule ∈ rules) (output : (rule.output, path) ∈ job.outputs)
    (compared : Compared registry base calls journal grant work
      #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩] u
      (due limits rules grant work (xs.map (·.report.1.name))
        [⟨before.next, ⟨rule.name, .ok job⟩, line⟩])) :
    ∃ prior x y bytes key i j,
      let rows : SQLite.Rows := #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩]
      journal.prior grant rows u = .ok prior x ∧
      Confirmed registry grant work.attempt x
        (due limits rules grant work (xs.map (·.report.1.name)) rows.toList) y ∧
      build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
        before.next, rule.name, job⟩ rule.output = .ok bytes ∧
      registry.ensure ⟨⟨parent grant, rule.name, rule.output⟩, before.next, bytes⟩ i =
        .ok (.registered key) j ∧
      AppendResult journal grant before rows none y (.ok () t) ∧
      recorded (Runtime.history base calls) ⟨⟨parent grant, rule.name, rule.output⟩, before.next, bytes⟩ key := by
  obtain ⟨prior, x, y, read, calls, append⟩ := done.replayed opened lookup
  have selected := (mem_selectedOutputs_iff rules rule.name job rule.output).mpr
    ⟨⟨rule, chosen, rfl, rfl⟩, path, output⟩
  let item : Item (Except String ByteArray) :=
    ⟨⟨work.attempt, rule.name, rule.output⟩, before.next, build limits rules grant
      ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩, before.next, rule.name, job⟩ rule.output⟩
  have present : item ∈ due limits rules grant work (xs.map (·.report.1.name))
      [⟨before.next, ⟨rule.name, .ok job⟩, line⟩] := by
    simp only [due, demand, fresh, ↓reduceIte, List.append_nil]
    exact List.mem_map.mpr ⟨rule.output, Array.mem_toList_iff.mpr selected, rfl⟩
  obtain ⟨front, rest, bytes, key, i, j, eq, earlier, built, receipt⟩ := at_output calls present
  obtain ⟨history, tail, upper, next, atCall, transition⟩ :=
    compared prior x front item rest bytes key i j read eq earlier built receipt
  refine ⟨prior, x, y, bytes, key, i, j, read, calls, built, receipt, append, ?_⟩
  rw [atCall]
  have retained := (Runtime.hidden_receipt history transition tail).2
  unfold Runtime.history at transition retained ⊢
  simp only [List.foldl_append, List.foldl_cons, transition]
  exact retained

/-- Authenticate every protected byte row at its absolute ordinal in the
same producer history used by both checkpoint explanations. -/
public def Aligned (raw : List ByteArray) (stream : List Row) : Prop :=
  ∀ n bytes, raw[n]? = some bytes → ∃ event, IetsJournal.decodeReport bytes = .ok event ∧
    stream[n]? = some (⟨n, event⟩ : Row)

variable {stream ys : List Row} {after : SQLite.Position} {outcome : IetsJournal.TerminalOutcome}
    {state current : Model} {all saved more receipts : Pairs}
    {handle : SQLite.Journal} {r z : Token}

private theorem extended
    (old : xs <+: stream) (frontier : xs.length = before.next)
    (later : ys <+: stream) (covers : before.next + 1 ≤ ys.length)
    (aligned : Aligned raw stream) (stored : raw[before.next]? = some report)
    (parsed : IetsJournal.decodeReport report = .ok event) :
    xs ++ [⟨before.next, event⟩] <+: ys := by
  obtain ⟨e, decoded, entry⟩ := aligned _ _ stored
  obtain rfl := Except.ok.inj (decoded.symm.trans parsed)
  obtain ⟨bound, atIndex⟩ := List.getElem?_eq_some_iff.mp entry
  apply shorter _ later (by simpa [frontier] using covers)
  apply List.prefix_iff_eq_take.mpr
  rw [List.length_append, List.length_singleton, frontier, List.take_succ_eq_append_getElem bound,
    atIndex, ← frontier, ← List.prefix_iff_eq_take.mp old]

/-- A selected answer in a protected open range passed the real scheduler's
grant and route checks, registered its parent intent, and reached append.
A later successful readback on the same ledger may include a competing
suffix. Its contributing history retains the same request and key. -/
public theorem History.open_receipt {x y : Token}
    (old : History sqlite ledger journal.scope limits rules grant work stream outcome xs before state all saved)
    (done : Returned sqlite registrations store resolve journal registry limits config grant a t)
    (decoded : NamedCapacity.interpret grant.call.request.descriptor = .ok work)
    (matched : rules = config.selections.filter (fun rule =>
        rule.authority == work.authority && rule.profile == work.profile))
    (checked : Checked sqlite registrations grant rules a b)
    (route : resolve work.authority = some endpoint)
    (confirmed : NamedCapacity.confirm store endpoint grant.call b = .ok (.ok (work, grant.assignment)) c)
    (position : journal.position grant c = .ok before s)
    (width : config.reportPage.getD 32 = 1)
    (unsealed : before.terminal = none)
    (pull : ReportRanges.History.OpenRelay start source (some work.authority) endpoint.reader
      work.attempt before.next x y)
    (admitted : Admission journal grant work before (⟨rule.name, .ok job⟩, line) s x y u)
    (covered : work.source :: raw <+: start.protectedLog)
    (aligned : Aligned raw stream) (stored : raw[before.next]? = some report)
    (parsed : IetsJournal.decodeReport report = .ok (⟨rule.name, .ok job⟩, line))
    (opened : Opened sqlite ledger journal)
    (lookup : Lookup sqlite ledger journal.scope grant xs before.next
      #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩] u)
    (fresh : rule.name ∉ xs.map (·.report.1.name))
    (chosen : rule ∈ rules) (output : (rule.output, path) ∈ job.outputs)
    (reopened : Opened sqlite ledger handle) (same : handle.scope = journal.scope)
    (readback : handle.readback grant before #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩] none r =
        .ok (some after) z)
    (later : History sqlite ledger journal.scope limits rules grant work stream outcome ys after current more receipts)
    (compared : Compared registry base calls journal grant work
      #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩] u
      (due limits rules grant work (xs.map (·.report.1.name))
        [⟨before.next, ⟨rule.name, .ok job⟩, line⟩])) (observed : AtCut base calls current) :
    let rows : SQLite.Rows := #[⟨before.next, ⟨rule.name, .ok job⟩, line⟩]
    (∃ snap, source snap ∧ Applied start snap ∧ snap.source = work.source ∧
      raw <+: snap.rows ∧ snap.outcome = none) ∧
    Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal 1 s =
        .ok (.ok (openPage work before.next (⟨rule.name, .ok job⟩, line))) u ∧
    Recorded sqlite ledger journal.scope grant before rows none r z after ∧
    xs ++ rows.toList <+: ys ∧
    ∃ prior x y bytes key i j,
      let request : Item ByteArray := ⟨⟨parent grant, rule.name, rule.output⟩, before.next, bytes⟩
      journal.prior grant rows u = .ok prior x ∧
      Confirmed registry grant work.attempt x
        (due limits rules grant work (xs.map (·.report.1.name)) rows.toList) y ∧
      build limits rules grant ⟨work.attempt, ⟨grant.call, work.source, work.authority⟩,
        before.next, rule.name, job⟩ rule.output = .ok bytes ∧
      registry.ensure request i = .ok (.registered key) j ∧
      AppendResult journal grant before rows none y (.ok () t) ∧
      (request, key) ∈ receipts ∧ recorded current request key ∧
      recorded (Runtime.history base calls) request key := by
  obtain ⟨snap, rawPoll⟩ := relay_fresh old.recovered.frontier unsealed pull covered stored parsed
  have poll := admitted.poll unsealed rawPoll
  have active : rules.isEmpty = false := Array.isEmpty_eq_false_iff.mpr
    (fun empty => by simp [empty] at chosen)
  have doneAt := appended_open done decoded matched active checked route confirmed position width poll
  obtain ⟨prior, x, y, bytes, key, i, j, read, rounds, built, got, appended, here⟩ :=
    selected_open doneAt opened lookup fresh chosen output compared
  have retained := reopened.recorded readback
  have covers : before.next + 1 ≤ ys.length := by
    rw [later.recovered.frontier]
    exact retained.covers
  have rows := extended old.recovered.prefixRows old.recovered.frontier later.recovered.prefixRows
    covers aligned stored parsed
  refine ⟨snap, poll, same ▸ retained, rows, prior, x, y, bytes, key, i, j,
    read, rounds, built, got, appended, ?_⟩
  obtain ⟨suffix, split⟩ := rows
  obtain ⟨other, k, built', member, binding⟩ := later.first
    (by rw [← split, List.append_assoc]; rfl) fresh chosen output
  obtain rfl := Except.ok.inj (built'.symm.trans built)
  have there := observed.keeps _ _ binding
  unfold recorded at here there
  cases here.symm.trans there
  exact ⟨member, binding, here⟩

/-- A positive binding at any protected cut fixes every definitive retry
answer at a later serving position, even after a change of writer.
The IO adapter must implement ensure at that position. An IO error
supplies no answer. -/
public theorem protected_retry
    {initial final : Hydra.AuthorityPromotion.State (Nat × Item ByteArray)}
    {epoch : Nat} {view : List (Nat × Item ByteArray)}
    {request : Item ByteArray} {key : Key} {answer}
    (binding : recorded (Runtime.history base calls) request key)
    (covered : calls <+: initial.protectedLog)
    (steps : Relation.ReflTransGen Hydra.AuthorityPromotion.State.Step initial final)
    (served : final.CanServe epoch view)
    (retry : registry.ensure request s = .ok answer t)
    (adapter : ∀ result, registry.ensure request s = .ok result t →
      ∃ upper, ((Runtime.history base view).ensure upper request).1 = result) :
    answer = .registered key ∧
      ∀ limit, (Runtime.history base view).ensure limit request =
        (.registered key, Runtime.history base view) := by
  have keep := covered.trans (Hydra.AuthorityPromotion.State.served_prefix_of_steps steps served)
  have retained := AtCut.keeps (base := base) (calls := view) ⟨calls, keep, rfl⟩ request key binding
  have replay := fun n => (Runtime.history base view).ensure_replay n request key retained
  obtain ⟨upper, same⟩ := adapter answer retry
  rw [replay] at same
  exact ⟨same.symm, replay⟩

end Hydra.Controller.NamedEvaluationMaterialization.Visit
