module

public import HydraAuthorityLaws.Execution.ConcurrentGrants
public import HydraEvaluation.IetsJournal.Reader
public import HydraEvaluationLaws.Remote.Poll
public import HydraEvaluationRpc.Grpc.Client
public import HydraEvaluationSession.Protocol.EvaluationSweeps
public import HydraQueue.NamedEvaluationMaterialization.Checkpoint
public import Mathlib.Order.Filter.AtTopBot.Basic
import all HydraEvaluationSession.Protocol.EvaluationPages
import all HydraQueue.NamedEvaluationMaterialization.Checkpoint
import all HydraEvaluationApi.Remote
import all HydraEvaluation.IetsJournal.Reader

/-! A grouped read at the unselected frontier. The decoded journal reply and
its checkpoint candidate can differ: only the latter inherits a prior seal.
A selection may truncate the candidate before any durable append. -/

namespace Hydra.Controller.NamedEvaluationMaterialization.Checkpoint

open Hydra.Evaluator RemoteEvaluationWork Hydra.WP Std.WP
open Hydra.Protocol.EvaluationPages
open Hydra.Protocol.EvaluationSweeps (Pull)

local notation "Row" => Iets.Report × String
local notation "Outcome" => IetsJournal.TerminalOutcome

/-- Interpret a saved position relative to the producer, not the parent. -/
@[expose] public def Position.cursor (p : Position) (w : Descriptor) : Cursor ByteArray Outcome :=
  ⟨w.attempt, w.source, p.next, p.terminal⟩

variable {w : Descriptor} {p : Position} {page : Page} {limit : Nat}
    {reader : Journal.Reader ByteArray ByteArray ByteArray} {s t : World}

/-- Exhaustion tests session drain, not whether this visit stops. -/
public theorem Position.drained_iff (p : Position) (w : Descriptor) :
    (p.cursor w).Drained ↔ p.exhausted := by
  cases h : p.terminal <;> simp [Cursor.Drained, cursor, exhausted, h]

/-- Both roles project from the same choreography. They exchange the actual
reply, not the normalized page. Only exhaustion of the candidate permits
`finish`. A sealed proper prefix permits another pull (`ready`), even
when a short page ends this visit of `nextPageBatched`. -/
public theorem grouped_page
    (ok : Remote.pollFresh (IetsJournal.reader reader) w.attempt w.source
      p.next p.terminal limit s = .ok (.ok page) t) :
    let c := p.cursor w
    let next := (Range.mk p page).after
    ∃ raw, (IetsJournal.reader reader).readPage w.attempt p.next limit s = .ok (.page raw) t ∧
      page = {raw with terminal := p.terminal.or raw.terminal} ∧
      Pull c limit (some (.page raw))
        (if next.exhausted then .ended (next.cursor w) else .ready (next.cursor w)) ∧
      (∀ role, project role (exchange c limit (.page raw)) = some (endpoints c limit (.page raw) role)) ∧
      let q : Payload ByteArray Row Outcome := .pull w.attempt p.next limit
      ∃ final, (endpointLts ByteArray Row Outcome).MTr
        ⟨endpoints c limit (.page raw), fun _ _ => q⟩
        [.com .consumer .journal q, .com .journal .consumer (.reply (.page raw) : Payload ByteArray Row Outcome)] final ∧
        final.store .consumer () = .reply (.page raw) ∧ ∀ role, final.net role = .nil := by
  obtain ⟨pos, raw, read, good, rfl⟩ := Remote.Poll.fresh (before := p.cursor w) ok
  intro c next
  refine ⟨raw, read, rfl, ⟨⟨.pull _ _ pos⟩, ?_⟩,
    (spec ByteArray Row Outcome).endpoint_projection [.pull w.attempt p.next limit, .reply (.page raw)],
    exchange_trace c limit (.page raw)⟩
  by_cases done : next.exhausted
  · rw [ite_eq_left done]; exact ⟨.finish _ _ _ good ((next.drained_iff w).mpr done), rfl⟩
  · rw [ite_eq_right done]; exact ⟨.more _ _ _ good (mt (next.drained_iff w).mp done), rfl⟩

/-- Only a changed position is a valid checkpoint candidate: a nonempty
batch or a newly learned seal. Idle reads and replaying a drained marker
are not appends. The protocol rules out an empty batch below a known seal. -/
public theorem grouped_progress
    (ok : Remote.pollFresh (IetsJournal.reader reader) w.attempt w.source
      p.next p.terminal limit s = .ok (.ok page) t) :
    let r := Range.mk p page
    (r.valid w ↔ r.after ≠ p) ∧
    ∀ m, page.terminal = some m → r.after.next ≤ m.reportCount ∧
      (p.next < m.reportCount → p.next < r.after.next) := by
  obtain ⟨_, raw, _, good, rfl⟩ := Remote.Poll.fresh (before := p.cursor w) ok
  intro r
  have rows : raw.reports.toList.map Journal.ReportAt.ordinal = List.range' p.next raw.reports.size :=
    List.ext_getElem (by simp) fun i hi _ => by simpa [Position.cursor] using good.contiguous ⟨i, by simpa using hi⟩
  have bound := good.withinTerminal; have gap := good.includesUnread
  simp only [Cursor.advance, Position.cursor] at bound gap
  refine ⟨?_, fun m h => ⟨bound m h, fun lt => Nat.lt_add_of_pos_right (gap m h lt)⟩⟩
  have att : raw.attempt = w.attempt := good.sameAttempt
  have src : raw.source = w.source := good.sameSource
  have start : raw.start = p.next := good.sameStart
  cases p with | mk n marker =>
    cases marker <;> cases h : raw.terminal <;>
      simp [h, r, Range.valid, Range.after, Position.valid, Cursor.advance, Position.cursor,
        att, src, start, rows, -Array.size_eq_zero_iff] at * <;> omega

set_option experimental.vcgen true in
/-- An IO error, including local decoding failure, gives exactly the retry
index. It does not say that the remote did not act. -/
public theorem grouped_cut {cause : IO.Error}
    (cut : Remote.pollFresh (IetsJournal.reader reader) w.attempt w.source
      p.next p.terminal limit s = .error cause t) :
    (IetsJournal.reader reader).readPage w.attempt p.next limit s = .error cause t ∧
    ∀ after, Pull (Report := Row) (p.cursor w) limit none after ↔ after = .retry (p.cursor w) := by
  obtain ⟨pos, read⟩ : 0 < limit ∧ (IetsJournal.reader reader).readPage w.attempt p.next limit s = .error cause t := by
    apply Triple.of_error cut; unfold Remote.pollFresh; vcgen <;> grind
  refine ⟨read, fun after => ⟨?_, ?_⟩⟩
  · rintro ⟨_, msg, h⟩; cases msg <;> simp [Message.response] at *
  · rintro rfl; exact ⟨⟨.pull _ _ pos⟩, .transportFailure _ _, rfl⟩

/-- Checkpoint evidence is the byte sequence in the selected reader's
actual reply, before decoding and independently of any prior seal. -/
public theorem grouped_rows
    (ok : Remote.pollFresh (IetsJournal.reader reader) w.attempt w.source
      p.next p.terminal limit s = .ok (.ok page) t) :
    ∃ raw u, reader.readPage w.attempt p.next limit s = .ok (.page raw) u ∧
      page.reports.size = raw.reports.size ∧
      (Range.mk p page).rows = raw.reports.toList.map (fun row => (row.ordinal, row.report)) := by
  obtain ⟨_, decoded, got, _, rfl⟩ := Remote.Poll.fresh (before := p.cursor w) ok
  dsimp only [IetsJournal.reader, IetsJournal.readWith, IetsJournal.payloadDecoder,
    Remote.PayloadDecoder.reader] at got
  obtain ⟨reply, u, first, rest⟩ := EIO.bind_ok got
  cases reply <;> try cases (EIO.pure_ok rest).1
  rename_i raw
  obtain ⟨reports, v, rows, more⟩ := EIO.bind_ok rest
  obtain ⟨_, _, _, last⟩ := EIO.bind_ok more
  cases (EIO.pure_ok last).1
  have trace := (Array.mapM_ok_iff (fun _ _ _ _ => Iff.rfl)).mp rows
  refine ⟨raw, u, first, by simpa using trace.length_eq.symm, ?_⟩
  dsimp only [Range.rows]
  refine List.ext_getElem (by simpa using trace.length_eq.symm) fun i hi _ => ?_
  have h : i < reports.toList.length := by simpa using hi
  obtain ⟨entry, _, _, found, ran⟩ := trace.getElem? (List.getElem?_eq_getElem h)
  obtain ⟨event, _, parsed, result⟩ := EIO.bind_ok ran
  have row := (IO.ofExcept_ok parsed).1
  cases decoded : IetsJournal.decodeReport entry.report <;> rw [decoded] at row <;> cases row
  unfold IetsJournal.decodeReport String.fromUTF8? at decoded
  split at decoded <;> try contradiction
  rename_i line utf
  split at utf <;> cases utf
  cases parsedLine : Iets.parseLine _ <;> rw [parsedLine] at decoded <;> cases decoded
  obtain ⟨_, atRow⟩ := List.getElem?_eq_some_iff.mp found
  rw [List.getElem_map, List.getElem_map, atRow, ← (EIO.pure_ok result).1]; rfl

open Remote.PageHistory Filter

/-- OPEN adapter obligation for one protected authority, including retries
and range reconstruction. The byte reader must expose one serving snapshot,
not merely echo the identity. No response is promised here. -/
public def QualifiedPages (cut : Hydra.AuthorityPromotion.State Entry) (endpoint : Grpc.Endpoint)
    (id : JournalAuthority.Id) (budget : Nat) (w : Descriptor) (s : World) : Prop :=
  id.val = w.authority ∧ ∀ start limit t raw,
    (Grpc.readerAtAuthority endpoint id budget).reader.readPage w.attempt start limit s = .ok (.page raw) t →
    ∃ snap, Served cut w.attempt snap ∧ Accepts ⟨w.attempt, snap.source, start, none⟩ limit raw ∧
      raw.terminal = snap.terminal ∧ raw.reports.toList.map (·.report) <+: snap.rows.drop start ∧
      0 < limit ∧ start ≤ snap.rows.length ∧ (start < snap.rows.length → 0 < raw.reports.size)

/-- Even after rerouting, a different byte at any returned ordinal rules
out matching a protected prefix. A seal also fixes the unread suffix. -/
public theorem protected_readback {cut endpoint id budget snap found pos}
    (served : QualifiedPages cut endpoint id budget w s)
    (saved : Covered cut w.attempt snap)
    (covered : snap.outcome.isSome ∨ p.next + page.reports.size ≤ snap.rows.length)
    (ok : Remote.pollFresh (IetsJournal.reader (Grpc.readerAtAuthority endpoint id budget).reader)
      w.attempt w.source p.next p.terminal limit s = .ok (.ok page) t)
    (retained : (Range.mk p page).matchesAt pos found) :
    found.map Prod.snd = (snap.rows.drop p.next).take page.reports.size := by
  obtain ⟨raw, _, read, size, rows⟩ := grouped_rows ok
  obtain ⟨current, later, _, _, pre, _⟩ := served.2 _ _ _ _ read
  have ext := monotone saved later
  have eq : found = (Range.mk p page).rows := (of_decide_eq_true (Bool.and_eq_true_iff.mp retained).2).1
  rw [eq, rows, List.map_map]
  trans (current.rows.drop p.next).take page.reports.size
  · simpa [size, Function.comp_def] using List.prefix_iff_eq_take.mp pre
  rcases covered with sealed | within
  · rw [ext.sealed sealed]
  rw [List.prefix_iff_eq_take.mp (ext.rows.drop p.next), List.take_take, Nat.min_eq_left (by rw [List.length_drop]; omega)]

/-- Infinitely many successful evaluations at the indexed inputs. Repeating
one route and world suffices after one success: this is not service. -/
public def RecurrentPulls (w : Descriptor) (id : JournalAuthority.Id) (budget : Nat)
    (route : Nat → Grpc.Endpoint) (starts : Nat → World) (p : Position) : Prop :=
  ∃ᶠ i in atTop, ∃ page t, Remote.pollFresh (IetsJournal.reader
    (Grpc.readerAtAuthority (route i) id budget).reader) w.attempt w.source p.next p.terminal 128
      (starts i) = .ok (.ok page) t

/-- Candidate progress at the same indexed inputs. Nonempty delivery
below a served frontier is a separate premise of `QualifiedPages`. -/
public theorem recurrent_progress {cut route id budget snap} {starts : Nat → World}
    (saved : Covered cut w.attempt snap) (unread : p.next < snap.rows.length)
    (served : ∀ i, QualifiedPages cut (route i) id budget w (starts i))
    (often : RecurrentPulls w id budget route starts p) :
    ∃ᶠ i in atTop, ∃ page t, Remote.pollFresh (IetsJournal.reader
      (Grpc.readerAtAuthority (route i) id budget).reader) w.attempt w.source p.next p.terminal 128
        (starts i) = .ok (.ok page) t ∧ (Range.mk p page).valid w ∧ p.next < (Range.mk p page).after.next := by
  apply Frequently.mono often
  rintro i ⟨page, t, ok⟩
  obtain ⟨_, _, read, size, _⟩ := grouped_rows ok
  obtain ⟨_, current, _, _, _, _, _, gap⟩ := (served i).2 _ _ _ _ read
  have lt : p.next < (Range.mk p page).after.next :=
    Nat.lt_add_of_pos_right (size.symm ▸ gap (unread.trans_le (monotone saved current).rows.length_le))
  exact ⟨page, t, ok, (grouped_progress ok).1.mpr fun eq => lt.ne (congrArg Position.next eq.symm), lt⟩

local notation "Calls" => Nat → Option (Hydra.ConcurrentGrants.Invocation
  (Grpc.Endpoint × JournalAuthority.Id × Nat × Descriptor × Position × Nat × World)
  (EST.Out IO.Error IO.RealWorld (Except Remote.Error Page)))

/-- OPEN correspondence to an independently supplied invocation history,
keyed by start position. Retries may overlap, not reuse one occurrence.
Every sampled call records its exact inputs, result and output world. -/
public def OrderedPulls (history : Calls) (w : Descriptor) (id : JournalAuthority.Id) (budget : Nat)
    (route : Nat → Grpc.Endpoint) (starts : Nat → World) (p : Position) : Prop :=
  ∃ slot : Nat → Nat, StrictMono slot ∧ ∀ i, ∃ finish ≥ slot i,
    history (slot i) = some ⟨slot i, (route i, id, budget, w, p, 128, starts i), some (finish,
      Remote.pollFresh (IetsJournal.reader (Grpc.readerAtAuthority (route i) id budget).reader)
        w.attempt w.source p.next p.terminal 128 (starts i))⟩

/-- With occurrence correspondence, arbitrarily late distinct calls in the
history return advancing candidates. No fairness or append follows. -/
public theorem recorded_progress {history : Calls} {cut route id budget snap} {starts : Nat → World}
    (saved : Covered cut w.attempt snap) (unread : p.next < snap.rows.length)
    (served : ∀ i, QualifiedPages cut (route i) id budget w (starts i))
    (often : RecurrentPulls w id budget route starts p)
    (linked : OrderedPulls history w id budget route starts p) :
    ∃ᶠ n in atTop, ∃ i finish page t, n ≤ finish ∧
      history n = some ⟨n, (route i, id, budget, w, p, 128, starts i), some (finish, .ok (.ok page) t)⟩ ∧
      (Range.mk p page).valid w ∧ p.next < (Range.mk p page).after.next := by
  obtain ⟨slot, ordered, called⟩ := linked
  apply frequently_atTop.mpr; intro lower
  obtain ⟨i, later, page, t, ok, progress⟩ := frequently_atTop.mp (recurrent_progress saved unread served often) lower
  obtain ⟨finish, bound, observed⟩ := called i
  exact ⟨slot i, later.trans (ordered.id_le i), i, finish, page, t, bound, ok ▸ observed, progress⟩

end Hydra.Controller.NamedEvaluationMaterialization.Checkpoint
