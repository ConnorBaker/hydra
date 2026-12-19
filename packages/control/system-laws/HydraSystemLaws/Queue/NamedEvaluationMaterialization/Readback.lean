module

public import HydraSystemLaws.Queue.NamedEvaluationMaterialization.History
import HydraFoundationProof.WP
import all HydraQueueSQLiteLaws.NamedEvaluationMaterialization.Prior
import all HydraQueueSQLite.NamedEvaluationMaterialization.Journal
import all HydraEvaluationSession.Protocol.EvaluationPages

/-! A cursor distinguishes append outcomes under exclusive succession.
The production error handler instead checks the attempted range under the
original grant and accepts compatible later advances without naming a writer. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Visit

open Hydra.Completion.ResourceReservation (Limit)
open Hydra.Completion.ResourceReservedSQLite (RecordedGrant)
open Hydra.Controller.RemoteEvaluationWork
open Hydra.Evaluator
open Hydra.Protocol.EvaluationPages (Cursor)
open Hydra.WP Std.WP

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "Batch" => Journal.Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome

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

private theorem io_ofExcept_ok {ε α : Type} [ToString ε] {x : Except ε α} {y : α}
    {a b : Token} (h : IO.ofExcept x a = .ok y b) : x = .ok y ∧ a = b := by
  apply Triple.of_ok h
  set_option experimental.vcgen true in vcgen <;> simp_all

private theorem io_ofExcept_eq {ε α : Type} [ToString ε] (a : α) (s : Token) :
    (IO.ofExcept (.ok a : Except ε α) : IO α) s = .ok a s := by
  apply Triple.ok_of
  set_option experimental.vcgen true in vcgen
  · rename_i _ heq; cases heq; rfl
  · rename_i _ heq; cases heq

variable {sqlite ledger : System.FilePath} {journal : SQLite.Journal} {grant : RecordedGrant}
    {s t : Token} {before after : SQLite.Position} {page : Batch} {work : Descriptor}

/-- The SQLite query of the checkpoint for this request, generation and operation. -/
public def positionQuery (grant : RecordedGrant) : String :=
  s!"
    SELECT next_ordinal || ':' || coalesce(report_count, '') || ':' || lower(hex(outcome))
    FROM hydra_queue_report_cursor WHERE {SQLite.key grant};"

/-- The SQL and codec boundary. A missing cursor means the initial position.
A seal includes both its exclusive count and the retained terminal outcome. -/
public inductive PositionCell (row : String) : SQLite.Position → Prop where
  /-- No row has been committed for the grant. -/
  | missing (empty : row.isEmpty = true) : PositionCell row ⟨0, none⟩
  /-- Both terminal fields are empty. -/
  | unmarked {ordinal : String} {next : Nat}
      (present : row.isEmpty = false)
      (split : row.splitOn ":" = [ordinal, "", ""]) (number : ordinal.toNat? = some next) :
      PositionCell row ⟨next, none⟩
  /-- The seal decodes with a valid count covering the observed frontier. -/
  | marked {ordinal count blob : String} {next bound : Nat} {bytes : ByteArray}
      {outcome : IetsJournal.TerminalOutcome}
      (present : row.isEmpty = false)
      (split : row.splitOn ":" = [ordinal, count, blob])
      (number : ordinal.toNat? = some next)
      (nonempty : count.isEmpty = false)
      (total : count.toNat? = some bound)
      (decoded : Hydra.Sql.decodeBlob blob = some bytes)
      (terminal : IetsJournal.decodeTerminal bytes = .ok outcome)
      (inRange : next ≤ bound)
      (valid : outcome.validReportCount bound = true) :
      PositionCell row ⟨next, some ⟨bound, outcome⟩⟩

/-- The handle returned by the real opener evaluates the frontier decoder
on the response of exactly this query. -/
public theorem Opened.position {row : String}
    (opened : Opened sqlite ledger journal)
    (read : GrantRead sqlite ledger journal.scope grant (positionQuery grant) s row t)
    (cell : PositionCell row after) :
    journal.position grant s = .ok after t := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  change SQLite.position sqlite ledger scope grant s = .ok after t
  unfold SQLite.position
  unfold GrantRead at read
  erw [EIO.bind_of_ok _ read]
  cases cell with
  | missing empty => simp only [empty, ↓reduceIte]; exact eio_pure_eq _ t
  | unmarked present split number =>
    simp only [present, Bool.false_eq_true, ↓reduceIte, split, number]
    exact eio_pure_eq _ t
  | marked present split number nonempty total decoded terminal inRange valid =>
    simp only [present, Bool.false_eq_true, ↓reduceIte, split, number, nonempty, Bool.false_and,
      total, decoded, terminal]
    erw [EIO.bind_of_ok _ (io_ofExcept_eq _ t)]
    simp [inRange, valid]
    exact eio_pure_eq _ t

/-- Candidate durable frontier after one atomic append, before any
competing successor. The Bool describes the physical transaction. -/
@[expose] public def frontier (before : SQLite.Position) (page : Batch) (published : Bool) :
    SQLite.Position :=
  if published then ⟨before.next + page.reports.size, page.terminal⟩ else before

/-- A terminal-only append changes marker presence even at a fixed ordinal. -/
@[expose] public def advanced (before after : SQLite.Position) : Bool :=
  before.next != after.next || before.terminal.isSome != after.terminal.isSome

/-- From an unfinished frontier an active real poll cannot produce an
indistinguishable successor. With an early marker and unread positions,
the reader must supply at least one report. -/
public theorem advanced_frontier {ε : Type} {endpoint : Endpoint ε} {limit : Nat}
    (polled : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal limit s = .ok (.ok page) t)
    (unfinished : ∀ m, before.terminal = some m → before.next < m.reportCount)
    (active : (page.reports.isEmpty && page.terminal.isNone) = false)
    (published : Bool) :
    advanced before (frontier before page published) = published := by
  cases published with
  | false => simp [advanced, frontier]
  | true =>
    by_cases empty : page.reports.size = 0
    · have marked := (show page.terminal.isNone = false by simpa [Array.isEmpty, empty] using active)
      cases prev : before.terminal with
      | none => simp [advanced, frontier, prev, ← Option.not_isNone, marked]
      | some m =>
        let cursor : Cursor ByteArray IetsJournal.TerminalOutcome :=
          ⟨work.attempt, work.source, before.next, before.terminal⟩
        obtain ⟨_, raw, _, valid, rfl⟩ := Remote.Poll.fresh (before := cursor) polled
        have positive := valid.includesUnread m (by simp [Cursor.advance, cursor, prev]) (unfinished m prev)
        exact absurd empty (Nat.ne_of_gt positive)
    · simp [advanced, frontier, empty]

/-- The append error flows into a read on the same SQLite journal and
grant. Under atomicity, exclusive succession and faithful cells, the new
observation identifies which checkpoint branch to use. This evidence
does not attribute any registration or callback to a particular client. -/
public theorem Opened.readback {ε : Type} {endpoint : Endpoint ε} {limit : Nat}
    {limits : Array Limit} {rules : Array Rule} {prior : SQLite.Rows}
    {registry : RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray}
    {v x y z : Token} {cause : IO.Error} {row : String} {published : Bool}
    (opened : Opened sqlite ledger journal)
    (polled : Remote.pollFresh (admittedReader journal grant work before endpoint.reader) work.attempt work.source
      before.next before.terminal limit s = .ok (.ok page) t)
    (unfinished : ∀ m, before.terminal = some m → before.next < m.reportCount)
    (active : (page.reports.isEmpty && page.terminal.isNone) = false)
    (restored : journal.prior grant page.reports t = .ok prior v)
    (bounds : ∀ r ∈ prior, r.ordinal < before.next)
    (registered : Registered registry limits rules grant work prior page.reports v x)
    (lost : AppendResult journal grant before page.reports page.terminal x (.error cause y))
    (read : GrantRead sqlite ledger journal.scope grant (positionQuery grant) y row z)
    (atomic : PositionCell row (frontier before page published)) :
    ∃ observed, journal.position grant y = .ok observed z ∧
      advanced before observed = published ∧
      CheckpointWrite journal grant before page x true (advanced before observed) ∧
      ∃ pairs, Pass registry limits rules grant work prior page.reports v x true pairs none ∧
        journal.prior grant page.reports t = .ok prior v ∧ (∀ r ∈ prior, r.ordinal < before.next) := by
  refine ⟨_, opened.position read atomic, advanced_frontier polled unfinished active published, ?_⟩
  obtain ⟨pairs, pass⟩ := registered.pass
  exact ⟨.uncertain _ lost, pairs, pass, restored, bounds⟩

/-- A competing writer can install the very same checkpoint. Reading it
cannot distinguish which attempt performed the transition. -/
public theorem competing_writer (before : SQLite.Position) (page : Batch) :
    ¬ ∃ identify : SQLite.Position → Bool, ∀ first second,
      identify (frontier (frontier before page first) page second) = first := by
  rintro ⟨identify, correct⟩
  have first : identify (frontier before page true) = true := correct true false
  have second : identify (frontier before page true) = false := correct false true
  cases first.symm.trans second

local notation "Seal" => Option (Journal.Terminal IetsJournal.TerminalOutcome)

variable {rows : SQLite.Rows} {terminal : Seal}

/-- The physical boundary for positive evidence. The statement checks the
original grant, policy, completion state, and each (ordinal, name, report)
triple in a single read-only snapshot. Faithful execution of the statement
and append-only storage outside this call remain provider obligations. -/
public def Snapshot (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant) (rows : SQLite.Rows)
    (s t : Token) (after : SQLite.Position) : Prop :=
  ∃ condition u line,
    SQLite.exact grant s = .ok condition u ∧
    Hydra.Completion.SQLiteHistory.queryPinned scope.lineage sqlite ledger
      (SQLite.readbackQuery scope condition grant rows) u = .ok line t ∧
    SQLite.decodeFrontier line = some after

/-- The range is present at this frontier, possibly after another writer
advanced it. No callback, client, or winning append is identified. -/
public structure Recorded (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (before : SQLite.Position) (rows : SQLite.Rows) (terminal : Seal)
    (s t : Token) (after : SQLite.Position) : Prop where
  /-- The one guarded read which returned this frontier. -/
  snapshot : Snapshot sqlite ledger scope grant rows s t after
  /-- At most one configured maximum page of ordinal probes. -/
  bounded : rows.size ≤ 256
  /-- The supplied events agree with the original report text. -/
  decoded : ∀ row ∈ rows,
    (IetsJournal.decodeReport (IetsJournal.encodeReport row.report)).toOption = some row.report
  /-- Every requested position appears exactly once and in order. -/
  ordinals : rows.toList.map (·.ordinal) = List.range' before.next rows.size
  /-- The entire requested range lies below the observed frontier. -/
  covers : before.next + rows.size ≤ after.next
  /-- The attempted page preserves a previously observed marker. -/
  previous : ∀ m, before.terminal = some m → terminal = some m
  /-- A marker on the page must still agree in count and outcome. -/
  retains : ∀ m, terminal = some m → after.terminal = some m
  /-- An empty range can witness only a first marker. -/
  active : rows.size > 0 ∨ (before.terminal = none ∧ terminal ≠ none)

/-- Extract the statement and the checked range from the actual SQLite
handle. The read can cross any number of intervening appends. -/
public theorem Opened.recorded (opened : Opened sqlite ledger journal)
    (read : journal.readback grant before rows terminal s = .ok (some after) t) :
    Recorded sqlite ledger journal.scope grant before rows terminal s t after := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  change SQLite.readback sqlite ledger scope grant before rows terminal s =
    .ok (some after) t at read
  unfold SQLite.readback at read
  split at read
  · cases (eio_pure_ok read).1
  rename_i size
  obtain ⟨condition, u, exactGrant, rest⟩ := eio_bind_ok read
  obtain ⟨line, w, query, checked⟩ := eio_bind_ok rest
  obtain ⟨matchRange, rfl⟩ := eio_pure_ok checked
  simp [SQLite.checkRange, Option.bind_eq_some_iff, guard, Array.all_eq_true] at matchRange
  obtain ⟨parsed, decoded, ordinals, covers, previous, retains, active⟩ := matchRange
  refine ⟨⟨condition, u, line, exactGrant, query, parsed⟩, by omega, ?_, ordinals,
    covers, ?_, ?_, ?_⟩
  · intro row mem
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp mem
    exact decoded i hi
  · intro m h
    exact (previous (by simp [h])).symm.trans h
  · intro m h
    exact (retains (by simp [h])).trans h
  · by_cases h : rows.size > 0
    · exact Or.inl h
    · exact Or.inr (active (by simpa using h))

/-- The exact receipt frontier returned by the queue reader. This does not
authenticate the SQL history or identify commitments on a copied ledger. -/
public def Saved (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (before : SQLite.Position) (items : Array SQLite.Receipt) (s t : Token) : Prop :=
  SQLite.saved sqlite ledger scope grant before s = .ok items t

private theorem contains_receipts {required observed : Array SQLite.Receipt} {u : Unit}
    (ok : SQLite.checked (SQLite.covered required observed) s = .ok u t) :
    ∀ receipt ∈ required, receipt ∈ observed := by
  cases h : SQLite.covered required observed with
  | error reason =>
    rw [h] at ok
    unfold SQLite.checked at ok
    exact (eio_throw_ok ok).elim
  | ok result =>
    unfold SQLite.covered at h
    split at h
    · rename_i all
      intro receipt member
      obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp member
      exact of_decide_eq_true (Array.all_eq_true.mp all i hi)
    · cases h

/-- Before a guarded allocation can proceed, the journal must read the
position and the corresponding receipt frontier. A nonempty frontier
requires one observation containing every retained key and citation. -/
public theorem Opened.verified {observe : IO (Array SQLite.Receipt)}
    (opened : Opened sqlite ledger journal)
    (done : journal.verify grant observe s = .ok () t) :
    ∃ pos retained u v,
      journal.position grant s = .ok pos u ∧
      Saved sqlite ledger journal.scope grant pos retained u v ∧
      (retained = #[] ∨ ∃ observed w,
        observe v = .ok observed w ∧ ∀ receipt ∈ retained, receipt ∈ observed) := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  change (SQLite.verify grant observe).run ⟨sqlite, ledger, scope⟩ s = .ok () t at done
  unfold SQLite.verify ReaderT.run at done
  dsimp only [bind, Monad.toBind, ReaderT.instMonad, ReaderT.bind, pure, Applicative.toPure,
    ReaderT.pure, read, MonadReader.read, MonadReaderOf.read, ReaderT.read, readThe, MonadReaderOf.read,
    monadLift, MonadLift.monadLift, MonadLiftT.monadLift] at done
  obtain ⟨ctx, s', hctx, done⟩ := eio_bind_ok done
  obtain ⟨rfl, rfl⟩ := eio_pure_ok hctx
  obtain ⟨pos, u, position, done⟩ := eio_bind_ok done
  obtain ⟨retained, v, saved, done⟩ := eio_bind_ok done
  refine ⟨_, _, _, _, position, saved, ?_⟩
  split at done
  · obtain ⟨observed, w, read, checked⟩ := eio_bind_ok done
    exact .inr ⟨_, _, read, contains_receipts checked⟩
  · rename_i empty
    exact .inl (by simpa using empty)

/-- A successful concrete append requires one snapshot covering all saved
and newly submitted receipts, unless both arrays are empty. Durability
through commit requires continuation of that registry snapshot. -/
public theorem Opened.coverage {evidence : SQLite.Coverage}
    (opened : Opened sqlite ledger journal)
    (done : journal.append grant before page.reports page.terminal evidence s = .ok () t) :
    ∃ retained fresh v,
      Saved sqlite ledger journal.scope grant before retained s v ∧
      evidence.fresh = .ok fresh ∧
      (retained ++ fresh = #[] ∨ ∃ observed w,
        evidence.observe v = .ok observed w ∧
        ∀ receipt ∈ retained ++ fresh, receipt ∈ observed) := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  change SQLite.append sqlite ledger scope grant before page.reports page.terminal evidence s =
    .ok () t at done
  unfold SQLite.append at done
  cases action : SQLite.writePage sqlite ledger scope grant before page.reports page.terminal evidence s with
  | error cause u =>
    erw [toBase_error _ action] at done
    exact absurd done interruption
  | ok val w =>
    cases val
    unfold SQLite.writePage at action
    obtain ⟨last, u, indices, action⟩ := eio_bind_ok action
    change forIn page.reports [:page.reports.size] (index before.next) s = .ok last u at indices
    rw [← Array.forIn_toList] at indices
    cases (ordinals (by simp) indices).2
    obtain ⟨_, x, marker, action⟩ := eio_bind_ok action
    have same : s = x := by
      clear * - marker
      apply Triple.of_ok marker
      unfold SQLite.validateMarker
      set_option experimental.vcgen true in vcgen <;> simp_all
    subst x
    obtain ⟨retained, v, saved, action⟩ := eio_bind_ok action
    obtain ⟨fresh, _, built, action⟩ := eio_bind_ok action
    cases eq : evidence.fresh with
    | error => rw [eq] at built; cases (io_ofExcept_ok built).1
    | ok found =>
      rw [eq] at built
      obtain ⟨hEq, rfl⟩ := io_ofExcept_ok built
      cases hEq
      refine ⟨_, _, _, saved, rfl, ?_⟩
      by_cases empty : (retained ++ fresh).isEmpty
      · exact .inl (by simpa using empty)
      · refine .inr ?_
        apply Triple.of_ok action
        set_option experimental.vcgen true in vcgen
        all_goals
          first
          | exact absurd (by simpa using empty) (by assumption : ¬(!(retained ++ fresh).isEmpty) = true)
          | exact ⟨_, _, by assumption, contains_receipts (by assumption)⟩

local notation "ParentPairs" => List (Item ByteArray × Hydra.Completion.Key)
local notation "Registry" => RealizationHandoff.Registry Journal.Attempt (List String) String ByteArray
local notation "Rows" => List (Journal.ReportAt (Iets.Report × String))

variable {registry : Registry} {limits : Array Limit} {rules : Array Rule}
    {registrations : RegistrationSource} {prior : SQLite.Rows} {u : Token}

/-- A submitted page which returns successfully carries exactly the
parent replies for its new demands. All saved and fresh receipts are
covered by one parent inventory, unless both lists are empty. -/
public theorem SubmittedAs.snapshot {evidence : SQLite.Coverage}
    (submitted : SubmittedAs sqlite registrations journal registry limits rules grant work prior before page
      s t (.ok () u) evidence)
    (opened : Opened sqlite ledger journal) :
    ∃ parents retained v,
      ReportMaterialization.Runtime.Rounds registry (fun _ _ => pure ()) s parents t ∧
      (∀ p ∈ parents, p.1.origin.attempt = parent grant) ∧
      (parents.map (producerPair work.attempt)).map Prod.fst =
        due limits rules grant work (prior.toList.map (·.report.1.name)) page.reports.toList ∧
      evidence.fresh = .ok (parents.map encodeReceipt).toArray ∧
      Saved sqlite ledger journal.scope grant before retained t v ∧
      (retained ++ (parents.map encodeReceipt).toArray = #[] ∨ ∃ observed w,
        Inventory sqlite registrations grant observed v w ∧
        ∀ r ∈ retained ++ (parents.map encodeReceipt).toArray, r ∈ observed) := by
  obtain ⟨parents, calls, source, selected, wrote, encoded, inventory⟩ := submitted.encoded
  obtain ⟨retained, fresh, v, saved, built, seen⟩ := opened.coverage (page := page) wrote
  cases (Except.ok.inj (built.symm.trans encoded))
  exact ⟨_, _, _, calls, source, selected, encoded, saved, seen.imp_right (by
    rintro ⟨observed, w, read, covered⟩
    exact ⟨observed, w, inventory _ _ _ read, covered⟩)⟩

/-- A sequence of acknowledged submissions at one pinned scope. Each
saved array must read back the preceding accumulated payload at the
actual append state. No hypothesis specifies which rows were selected. -/
public inductive ReceiptReplay (sqlite ledger : System.FilePath) (scope : SQLite.Scope)
    (registrations : RegistrationSource) (registry : Registry) (limits : Array Limit) (rules : Array Rule)
    (grant : RecordedGrant) (work : Descriptor) : Rows → SQLite.Position → Array SQLite.Receipt → Prop where
  /-- No demands or receipts precede the initial frontier. -/
  | empty : ReceiptReplay sqlite ledger scope registrations registry limits rules grant work [] ⟨0, none⟩ #[]
  /-- Read first answers, register the page, append its actual payload and
  continue the previous receipt array through this write. -/
  | append {xs : Rows} {before : SQLite.Position} {retained fresh : Array SQLite.Receipt}
      {journal : SQLite.Journal} {prior : SQLite.Rows}
      {page : Batch} {a s t u v : Token} {evidence : SQLite.Coverage}
      (history : ReceiptReplay sqlite ledger scope registrations registry limits rules grant work xs before retained)
      (opened : Opened sqlite ledger journal) (pinned : journal.scope = scope)
      (lookup : Lookup sqlite ledger journal.scope grant xs before.next page.reports a)
      (read : journal.prior grant page.reports a = .ok prior s)
      (bounds : ∀ row ∈ prior, row.ordinal < before.next)
      (submitted : SubmittedAs sqlite registrations journal registry limits rules grant work prior before page
        s t (.ok () u) evidence)
      (saved : Saved sqlite ledger scope grant before retained t v)
      (built : evidence.fresh = .ok fresh) :
      ReceiptReplay sqlite ledger scope registrations registry limits rules grant work
        (xs ++ page.reports.toList) ⟨before.next + page.reports.size, page.terminal⟩ (retained ++ fresh)

/-- Extend the replay at a returned active visit. The continuity premise
only concerns the read reached by this submission. The new payload is
derived from the loop, including when the page selects nothing. -/
public theorem ReceiptReplay.extend {xs : Rows} {items : Array SQLite.Receipt}
    (history : ReceiptReplay sqlite ledger journal.scope registrations registry limits rules grant work xs before items)
    (opened : Opened sqlite ledger journal)
    (lookup : Lookup sqlite ledger journal.scope grant xs before.next page.reports s)
    (done : Accepted sqlite registrations journal registry limits rules grant work before page s t)
    (continuous : ∀ prior a b payload saved v,
      journal.prior grant page.reports s = .ok prior a →
      SubmittedAs sqlite registrations journal registry limits rules grant work prior before page a b (.ok () t) payload →
      Saved sqlite ledger journal.scope grant before saved b v → saved = items) :
    ∃ fresh, ReceiptReplay sqlite ledger journal.scope registrations registry limits rules grant work
      (xs ++ page.reports.toList) ⟨before.next + page.reports.size, page.terminal⟩ (items ++ fresh) := by
  obtain ⟨prior, a, b, read, bounds, payload, submitted⟩ := done
  obtain ⟨parents, previous, v, _, _, _, built, saved, _⟩ := submitted.snapshot opened
  rw [continuous _ _ _ _ _ _ read submitted saved] at saved
  exact ⟨_, .append history opened rfl lookup read bounds submitted saved built⟩

private theorem issued {parents : ParentPairs}
    (calls : ReportMaterialization.Runtime.Rounds registry (fun _ _ => pure ()) s parents t)
    (p) (mem : p ∈ parents) : ∃ a b, registry.ensure p.1 a = .ok (.registered p.2) b := by
  induction calls with
  | nil => cases mem
  | push _ reply _ ih =>
    rcases List.mem_append.mp mem with earlier | last
    · exact ih earlier
    · obtain rfl := List.mem_singleton.mp last
      exact ⟨_, _, reply⟩

/-- Forget the checkpoint receipts to recover the ordinary page replay. -/
public theorem ReceiptReplay.replay {scope : SQLite.Scope} {xs : Rows} {items : Array SQLite.Receipt}
    (history : ReceiptReplay sqlite ledger scope registrations registry limits rules grant work xs before items) :
    Replay sqlite ledger registry limits rules grant work xs before := by
  induction history with
  | empty => exact .empty
  | append _ opened _ lookup read bounds submitted _ _ ih =>
    exact .append ih opened lookup (Accepted.appended ⟨_, _, _, read, bounds, _, submitted⟩)

/-- The ordered receipt frontier agrees with an uninterrupted classification.
Each contributing pair came from an actual registration, and one snapshot
covers the entire nonempty frontier, including on a marker-only visit. -/
public theorem ReceiptReplay.covered {scope : SQLite.Scope} {xs : Rows} {items : Array SQLite.Receipt}
    (history : ReceiptReplay sqlite ledger scope registrations registry limits rules grant work xs before items) :
    ∃ parents : ParentPairs,
      (∀ p ∈ parents, p.1.origin.attempt = parent grant ∧
        ∃ a b, registry.ensure p.1 a = .ok (.registered p.2) b) ∧
      (parents.map (producerPair work.attempt)).map Prod.fst = due limits rules grant work [] xs ∧
      items = (parents.map encodeReceipt).toArray ∧
      (items = #[] ∨ ∃ observed v w, Inventory sqlite registrations grant observed v w ∧
        ∀ r ∈ items, r ∈ observed) := by
  induction history with
  | empty => exact ⟨[], by simp, rfl, rfl, .inl rfl⟩
  | @append xs before retained fresh journal prior page a s t u v evidence
      _ opened pinned lookup read bounds submitted saved built ih =>
    obtain ⟨old, attributed, earlier, oldBytes, _⟩ := ih
    obtain ⟨parents, previous, x, calls, source, selected, encoded, observed, seen⟩ := submitted.snapshot opened
    rw [pinned] at observed
    unfold Saved at observed saved
    rw [saved] at observed
    cases observed
    cases (Except.ok.inj (built.symm.trans encoded))
    refine ⟨old ++ parents, ?_, ?_, ?_, ?_⟩
    · exact List.forall_mem_append.mpr ⟨attributed, fun p mem => ⟨source p mem, issued calls p mem⟩⟩
    · rw [List.map_append, List.map_append, earlier, selected, due_append, List.nil_append]
      rw [due_congr (fun row asked _ => lookup.agrees opened read bounds row asked)]
    · simp [oldBytes]
    · exact seen.imp_right (by
        rintro ⟨observed, w, read, covered⟩
        exact ⟨_, _, _, read, covered⟩)

/-- An error from the guarded write or its validation is ambiguous about
the durable page. It may occur before SQLite executes any statement. -/
public def WriteError (sqlite ledger : System.FilePath) (scope : SQLite.Scope) (grant : RecordedGrant)
    (before : SQLite.Position) (rows : SQLite.Rows) (terminal : Seal)
    (s t : Token) (cause : IO.Error) : Prop :=
  ∃ evidence, SQLite.writePage sqlite ledger scope grant before rows terminal evidence s =
    .error cause t

/-- Recover the actual check made by the append error path, including an
unavailable snapshot. The positive case is justified by the observed
range. Error text alone cannot establish it. -/
public theorem Opened.append_error {error : IO.Error} (opened : Opened sqlite ledger journal)
    (failed : AppendResult journal grant before rows terminal s (.error error t)) :
    ∃ cause u, WriteError sqlite ledger journal.scope grant before rows terminal s u cause ∧
      ((journal.readback grant before rows terminal u = .ok none t ∧ error = cause) ∨
        (∃ e, journal.readback grant before rows terminal u = .error e t ∧ error = cause) ∨
        ∃ pos, journal.readback grant before rows terminal u = .ok (some pos) t ∧
          Recorded sqlite ledger journal.scope grant before rows terminal u t pos) := by
  obtain ⟨maximum, scope, rfl⟩ := opened.handle
  let p := scope
  obtain ⟨evidence, failed⟩ := failed
  change SQLite.append sqlite ledger p grant before rows terminal evidence s = _ at failed
  unfold SQLite.append at failed
  cases write : SQLite.writePage sqlite ledger p grant before rows terminal evidence s with
  | ok value w =>
    erw [toBase_ok _ write] at failed
    cases value
    dsimp only at failed
    rw [pure_apply] at failed
    cases failed
  | error cause u =>
    refine ⟨cause, u, ⟨_, write⟩, ?_⟩
    erw [toBase_error _ write] at failed
    change SQLite.interrupted (SQLite.readback sqlite ledger p grant before rows terminal) cause u =
      .error error t at failed
    unfold SQLite.interrupted at failed
    cases read : SQLite.readback sqlite ledger p grant before rows terminal u with
    | error e v =>
      erw [toBase_error _ read] at failed
      dsimp only at failed
      rw [throw_apply] at failed
      cases failed
      exact Or.inr (Or.inl ⟨e, read, rfl⟩)
    | ok pos v =>
      erw [toBase_ok _ read] at failed
      cases pos with
      | none =>
        dsimp only at failed
        rw [throw_apply] at failed
        cases failed
        exact Or.inl ⟨read, rfl⟩
      | some pos =>
        dsimp only at failed
        rw [throw_apply] at failed
        cases failed
        exact Or.inr (Or.inr ⟨pos, read, opened.recorded read⟩)

end Hydra.Controller.NamedEvaluationMaterialization.Visit
