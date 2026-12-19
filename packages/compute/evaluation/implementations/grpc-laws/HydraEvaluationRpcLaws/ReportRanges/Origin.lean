module

public import HydraEvaluationLaws.ReportRanges.Origin
public import HydraEvaluationRpcLaws.ReportRanges.Serving
import all HydraEvaluationLaws.ReportRanges.Origin
import all HydraEvaluationRpcLaws.ReportRanges.Serving
import all HydraEvaluationRpc.Grpc.Client
import all HydraIngestion.Remote
import HydraFoundationProof.WP

/-! A common source and report, and independently a common outcome,
from truthful observations of a native record pull on either route. -/

namespace Hydra.Evaluator.Grpc.RecordRange

open PageWire ReportRanges
open Journal (RecordField RecordChunk)

variable {r : Route} {kind : RecordField} {h k : RecordHeader} {a b : World}
    {cs : List RecordChunk} {bytes snapshot value : ByteArray}
    {prior next : Session r.position} {size : Nat} {c : RecordChunk}

/-- The selected component supplies the advertised total and the
requested slice of its own origin. Other components impose no condition. -/
public def FromValue (c : RecordChunk) (kind : RecordField) (value : ByteArray) : Prop :=
  c.field = kind → c.size? = some value.size ∧ c.bytes = value.extract c.offset (c.offset + maxChunkBytes)

private theorem Step.supplies (step : Step r kind prior next h k a b c size)
    (same : c.snapshot = snapshot) (taken : FromValue c kind value) :
    size = value.size ∧ ∃ f, prior.accept f = some next ∧ Supplies r.position snapshot value f := by
  obtain ⟨_, _, _, decoded, _, length, accepted⟩ := step
  obtain ⟨field, offset, _⟩ := checked (decode_checked decoded).1
  obtain ⟨total, contents⟩ := taken field
  have width := Option.some.inj (length.symm.trans total)
  rw [offset] at contents
  exact ⟨width, _, accepted, fun _ _ _ => ⟨same, width, contents⟩⟩

private theorem Component.rebuild {fs : List Fragment}
    (run : Component r kind prior h a cs k bytes b)
    (trace : Trace r.position fs prior)
    (previous : ∀ f ∈ fs, Supplies r.position snapshot value f)
    (origin : ∀ c ∈ cs, c.snapshot = snapshot ∧ FromValue c kind value) :
    bytes = value := by
  induction run generalizing fs with
  | done step full =>
    obtain ⟨same, taken⟩ := origin _ (List.mem_cons_self ..)
    obtain ⟨width, f, accepted, valid⟩ := step.supplies same taken
    have partialBytes := (Trace.step trace accepted).prefix (source := snapshot) (report := value)
      (by simpa using And.intro valid previous)
    exact Journal.retained_report_of_complete_prefix _ _ partialBytes (full.trans width)
  | more step _ _ ih =>
    obtain ⟨same, taken⟩ := origin _ (List.mem_cons_self ..)
    obtain ⟨_, f, accepted, valid⟩ := step.supplies same taken
    exact ih (.step trace accepted) (by simpa using And.intro valid previous)
      (fun c member => origin c (List.mem_cons_of_mem _ member))

private theorem Component.initial
    (run : Component r kind prior h a cs k bytes b) :
    ∃ head rest, cs = head :: rest ∧
      k.initial = if h.identity.isNone then head.terminal else h.initial := by
  induction run with
  | done step =>
    obtain ⟨_, _, _, _, advance, _⟩ := step
    dsimp only [RecordHeader.advance] at advance
    split at advance
    · contradiction
    split at advance
    · contradiction
    cases advance
    exact ⟨_, _, rfl, rfl⟩
  | more step _ _ ih =>
    obtain ⟨_, _, _, _, advance, _⟩ := step
    obtain ⟨_, _, _, kept⟩ := ih
    dsimp only [RecordHeader.advance] at advance
    split at advance
    · contradiction
    split at advance
    · contradiction
    cases advance
    exact ⟨_, _, rfl, kept⟩

/-- Source and report share an identity. The terminal has its own.
The supplied identities distinguish just the possible origins of this
read. Each piece can initially have a different witness. -/
public theorem Calls.retained {result : BytesResult}
    (run : Calls r a cs result b)
    (records : Set (ByteArray × ByteArray)) (outcomes : Set (Nat × ByteArray))
    (recordId : ByteArray × ByteArray → ByteArray) (outcomeId : ByteArray → ByteArray)
    (pairs : Set.InjOn recordId records)
    (seals : Set.InjOn (fun x : Nat × ByteArray => (x.1, outcomeId x.2)) outcomes)
    (data : Origin.Faithful cs (fun c => some c.snapshot) records recordId
      (fun c pair => FromValue c .source pair.1 ∧ FromValue c .report pair.2))
    (terminal : Origin.Faithful cs (fun c => c.terminal.map (fun t => (t.reportCount, t.snapshot)))
      outcomes (fun x => (x.1, outcomeId x.2))
      (fun c value => FromValue c .outcome value.2)) :
    ∃ head rest pair outcome, cs = head :: rest ∧ pair ∈ records ∧ recordId pair = head.snapshot ∧
      (∀ marker, head.terminal = some marker → (marker.reportCount, outcome) ∈ outcomes ∧
        outcomeId outcome = marker.snapshot) ∧
      result = recordPage r.attempt r.ordinal head.terminal pair.1 pair.2 outcome := by
  have agree := run.agree
  obtain ⟨xs, ys, first, second, source, report, u, v, readSource, readReport,
    zs, outcome, path, rfl, rfl⟩ := run
  obtain ⟨head, rest, rfl, initial⟩ := readSource.initial
  change first.initial = head.terminal at initial
  have later := (List.pairwise_cons.mp agree).1
  have same : ∀ piece ∈ head :: rest ++ ys ++ zs, piece.snapshot = head.snapshot := by
    intro piece mem
    rcases List.mem_cons.mp mem with rfl | mem
    · rfl
    exact (congrArg (fun x => x.2.2) (later piece mem).1).symm
  obtain ⟨pair, member, label, supplied⟩ :=
    Origin.together data pairs (tag := head.snapshot) rfl
      (fun p hp => congrArg some (same p (List.mem_cons_of_mem _ hp)))
  have left := readSource.rebuild (snapshot := head.snapshot) (value := pair.1) .start
    (by simp) (fun c mem =>
      let listed := List.mem_append_left zs (List.mem_append_left ys mem)
      ⟨same c listed, (supplied c listed).1⟩)
  have right := readReport.rebuild (snapshot := head.snapshot) (value := pair.2) .start
    (by simp) (fun c mem =>
      ⟨same c (by simp [mem]), (supplied c (by simp [mem])).2⟩)
  refine ⟨head, _, pair, outcome, rfl, member, label, ?_, by rw [left, right, initial]⟩
  intro marker present
  rcases path with ⟨absent, _⟩ | ⟨_, last, readOutcome⟩
  · rw [initial, present] at absent
    contradiction
  obtain ⟨value, possible, identified, given⟩ :=
    Origin.together terminal seals (tag := (marker.reportCount, marker.snapshot)) (by simp [present])
      (fun p hp => by simp [(later p hp).2 marker present])
  have exactOutcome := readOutcome.rebuild (snapshot := head.snapshot) (value := value.2) .start
    (by simp) (fun c mem => ⟨same c (by simp [mem]), given c (by simp [mem])⟩)
  obtain ⟨count, digest⟩ := Prod.mk.inj identified
  rw [exactOutcome, ← count]
  exact ⟨possible, digest⟩


variable {p : Pull}

/-- The matching callback returned this chunk for this request with
the same server identity. The two allowances need not be equal. -/
public def Pull.Callback (p : Pull) (c : RecordChunk) : Prop :=
  p.server = p.id ∧ Fits p.clientBudget c ∧ Fits p.serverBudget c ∧
  ∃ u v, Returns (p.reader p.attempt p.ordinal c.field c.offset maxChunkBytes p.serverBudget)
    u (.chunk c) v

private theorem Step.callback {prior next : Session p.route.position}
    (step : Step p.route kind prior next h k a b c size) (matched : p.matched) :
    p.Callback c := by
  obtain ⟨payload, echo, call, decoded, _⟩ := step
  obtain ⟨server, field, offset, client, provider, invoked⟩ :=
    associated matched (field := kind) (offset := prior.bytes.size) (s := a) (t := b)
      (echo := echo) (c := c) ⟨payload, call, decoded⟩
  refine ⟨server, client, provider, ?_⟩
  rw [field, offset]
  exact invoked

private theorem Component.callbacks {prior : Session p.route.position}
    (run : Component p.route kind prior h a cs k bytes b) (matched : p.matched) :
    ∀ c ∈ cs, p.Callback c := by
  induction run with
  | done step _ => simpa only [List.forall_mem_singleton] using step.callback matched
  | more step _ _ ih => exact List.forall_mem_cons.mpr ⟨step.callback matched, ih⟩

/-- Each accepted range in the native qualified fallback can be
attributed to the configured callback under unary pairing. -/
public theorem Calls.callbacks {result : BytesResult} (run : Calls p.route a cs result b)
    (matched : p.matched) : ∀ c ∈ cs, p.Callback c := by
  obtain ⟨xs, ys, _, _, _, _, _, _, x, y, zs, _, path, rfl, _⟩ := run
  intro c member
  rcases List.mem_append.mp member with earlier | later
  · rcases List.mem_append.mp earlier with first | second
    · exact x.callbacks matched c first
    · exact y.callbacks matched c second
  rcases path with ⟨_, rfl, _⟩ | ⟨_, _, z⟩
  · contradiction
  exact z.callbacks matched c later

local notation "Pair" => ByteArray × ByteArray
local notation "Seal" => Nat × ByteArray

/-- One callback observes one applied source, report and optional
terminal. The marker count participates in the observation. The eligible
applied observations can differ between callbacks. -/
public def Captured (applied : Pair → Option Seal → Prop)
    (recordId : Pair → ByteArray) (outcomeId : ByteArray → ByteArray) (c : RecordChunk) : Prop :=
  ∃ pair outcome, applied pair (c.terminal.map (fun m => (m.reportCount, outcome))) ∧
    recordId pair = c.snapshot ∧ FromValue c .source pair.1 ∧ FromValue c .report pair.2 ∧
    ∀ marker, c.terminal = some marker →
      outcomeId outcome = marker.snapshot ∧ FromValue c .outcome outcome

/-- A successful protected fallback returns an applied observation at
the first source callback, including precisely its terminal status.
Different callbacks can use different applied snapshots. -/
public theorem Pull.applied_page {refused : _root_.Grpc.Status} {tag : Option String} {result : BytesResult}
    (ok : Returns (readRecord p.endpoint p.deadline p.attempt p.ordinal (some p.id) p.clientBudget refused)
      a (.ok (tag, result)) b)
    (matched : p.matched)
    (applied : Pair → Option Seal → Prop)
    (recordId : Pair → ByteArray) (outcomeId : ByteArray → ByteArray)
    (pairs : Set.InjOn recordId {pair | ∃ t, applied pair t})
    (seals : Set.InjOn (fun x : Seal => (x.1, outcomeId x.2)) {t | ∃ pair, applied pair (some t)})
    (capture : ∀ c, p.Callback c → Captured applied recordId outcomeId c) :
    tag = some p.id.val ∧
    ∃ first pair outcome, p.Callback first ∧ (first.field = .source ∧ first.offset = 0) ∧
      recordId pair = first.snapshot ∧
      (∀ marker, first.terminal = some marker → outcomeId outcome = marker.snapshot) ∧
      applied pair (first.terminal.map (fun m => (m.reportCount, outcome))) ∧
      result = recordPage p.attempt p.ordinal first.terminal pair.1 pair.2 outcome := by
  obtain ⟨same, cs, run, _⟩ := calls (r := p.route) ok
  have callbacks := run.callbacks matched
  have data := fun c mem => capture c (callbacks c mem)
  obtain ⟨head, rest, pair, outcome, trace, member, label, bound, page⟩ :=
    run.retained _ _ _ _ pairs seals (by
      intro c mem id eq
      obtain ⟨x, y, seen, stamp, left, right, _⟩ := data c mem
      exact ⟨x, ⟨_, seen⟩, stamp.trans (Option.some.inj eq), left, right⟩) (by
      intro c mem id eq
      obtain ⟨x, y, seen, _, _, _, sealed⟩ := data c mem
      obtain ⟨m, mark, rfl⟩ := Option.map_eq_some_iff.mp eq
      rw [mark] at seen
      obtain ⟨stamp, taken⟩ := sealed m mark
      exact ⟨(m.reportCount, y), ⟨x, seen⟩, Prod.ext rfl stamp, taken⟩)
  have first := callbacks head (trace ▸ List.mem_cons_self ..)
  refine ⟨same, head, pair, outcome, first, ?_, label, fun m seen => (bound m seen).2, ?_, page⟩
  · obtain ⟨xs, ys, _, _, _, _, _, _, source, _, zs, _, _, splits, _⟩ := run
    cases source with
    | done step _ | more step _ _ =>
      obtain ⟨_, _, _, decoded, _⟩ := step
      simp only [List.cons_append] at splits
      rw [trace] at splits
      obtain ⟨rfl, _⟩ := List.cons.inj splits
      exact ⟨(checked (decode_checked decoded).1).1, (checked (decode_checked decoded).1).2.1⟩
  · obtain ⟨x, y, seen, stamp, _, _, sealed⟩ := capture head first
    have eq := pairs (x₁ := x) (x₂ := pair) ⟨_, seen⟩ member (stamp.trans label.symm)
    subst x
    cases mark : head.terminal with
    | none => rw [mark] at seen; exact seen
    | some marker =>
      rw [mark] at seen
      obtain ⟨admitted, digest⟩ := bound marker mark
      have sameOutcome : (marker.reportCount, y) = (marker.reportCount, outcome) :=
        seals ⟨pair, seen⟩ admitted (Prod.ext rfl ((sealed marker mark).1.trans digest.symm))
      rw [← (Prod.mk.inj sameOutcome).2]
      exact seen

open Remote.PageHistory

/-- At one protection cut the selected ordinal and any visible seal
belong to the same snapshot of the requested attempt. -/
public def Pull.Protected (p : Pull) (state : Hydra.AuthorityPromotion.State Entry)
    (pair : Pair) (visible : Option Seal) : Prop :=
  ∃ snap, Covered state p.attempt snap ∧ snap.source = pair.1 ∧
    snap.rows[p.ordinal]? = some pair.2 ∧
    snap.terminal = visible.map (fun m => ⟨m.1, m.2⟩)

variable {state : Hydra.AuthorityPromotion.State Entry}

private theorem at_cut {snap : Snapshot} {n : Nat} {entry : Entry}
    (covered : Covered state p.attempt snap) (atSnap : (log p.attempt snap)[n]? = some entry) :
    state.protectedLog[n]? = some entry := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp atSnap
  exact List.prefix_iff_getElem?.mp covered n inside

private theorem Pull.Protected.record {pair : Pair} {visible : Option Seal}
    (seen : p.Protected state pair visible) :
    state.protectedLog[0]? = some (.bind p.attempt pair.1) ∧
    state.protectedLog[p.ordinal + 1]? = some (.report pair.2) := by
  obtain ⟨snap, covered, binding, row, _⟩ := seen
  refine ⟨at_cut covered (by simp [log, binding]), at_cut covered ?_⟩
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp row
  simp only [log, List.getElem?_cons_succ,
    List.getElem?_append_left (show p.ordinal < (snap.rows.map Entry.report).length by simpa using inside),
    List.getElem?_map, row, Option.map_some]

private theorem Pull.Protected.marker {pair : Pair} {m : Seal}
    (seen : p.Protected state pair (some m)) :
    state.protectedLog[m.1 + 1]? = some (.seal ⟨m.1, m.2⟩) := by
  obtain ⟨snap, covered, _, _, terminal⟩ := seen
  obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp terminal
  have count := (Journal.Terminal.mk.inj same).1
  refine at_cut covered ?_
  simp [log, terminal, count]

/-- A successful component fallback supplies the storage premise of
`Reads.step` for the installed qualified reader. All callbacks must be
explained at the same cut as the resumed observations. The first
source callback determines whether this page exposes a seal. -/
public theorem Pull.covered_page
    {s t u : World} {limit : Nat} {status : _root_.Grpc.Status}
    {tag : Option String} {result : BytesResult}
    (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (budget : Returns (liftM p.endpoint.deadline : IO Nat) s p.deadline t)
    (trace : Fallback.Exhausted p.endpoint p.deadline (some p.id) p.attempt p.ordinal limit t u)
    (refused : Returns (readRanges p.endpoint p.deadline p.attempt p.ordinal (some p.id) p.clientBudget)
      u (.error (0, .status status)) a)
    (code : status.code == .resourceExhausted)
    (ok : Returns (readRecord p.endpoint p.deadline p.attempt p.ordinal (some p.id) p.clientBudget status)
      a (.ok (tag, result)) b)
    (matched : p.matched)
    (recordId : Pair → ByteArray) (outcomeId : ByteArray → ByteArray)
    (capture : ∀ c, p.Callback c → Captured (p.Protected state) recordId outcomeId c) :
    (readerAtAuthority p.endpoint p.id p.clientBudget).reader.readPage p.attempt p.ordinal limit s =
      .ok result b ∧ ∃ page, result = .page page ∧ CoveredPage state page := by
  have pairs : Set.InjOn recordId {pair | ∃ t, p.Protected state pair t} := by
    rintro x ⟨_, hx⟩ y ⟨_, hy⟩ _
    exact Prod.ext (Entry.bind.inj (Option.some.inj (hx.record.1.symm.trans hy.record.1))).2
      (Entry.report.inj (Option.some.inj (hx.record.2.symm.trans hy.record.2)))
  have seals : Set.InjOn (fun x : Seal => (x.1, outcomeId x.2))
      {t | ∃ pair, p.Protected state pair (some t)} := by
    rintro ⟨n, x⟩ ⟨_, hx⟩ ⟨m, y⟩ ⟨_, hy⟩ same
    obtain ⟨rfl, _⟩ := Prod.mk.inj same
    exact Prod.ext rfl (Journal.Terminal.mk.inj (Entry.seal.inj
      (Option.some.inj (hx.marker.symm.trans hy.marker)))).2
  obtain ⟨rfl, first, pair, outcome, _, _, _, _, ⟨snap, covered, binding, row, terminal⟩, page⟩ :=
    p.applied_page ok matched _ _ _ pairs seals capture
  refine ⟨Fallback.record_linked valid budget trace refused code ok, ?_⟩
  rw [page]
  refine ⟨_, rfl, snap, covered, binding, ?_, fun _ => ?_⟩
  · obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp row
    rw [List.drop_eq_getElem_cons inside, same]
    exact List.prefix_append _ _
  · cases h : first.terminal <;> simp [h] at terminal ⊢ <;> exact terminal

/-- An interrupted qualified read and the next successful component poll
share the active cursor across an intervening IO action. Once that poll
completes, its entire prefix and outcome agree with a later served snapshot. -/
public theorem Pull.retry_complete
    {cursor : Remote.Cursor ByteArray ByteArray ByteArray}
    {progress : Remote.Progress ByteArray ByteArray ByteArray}
    {initial afterError s t u : World} {cause : IO.Error} {between : IO Unit}
    {limit : Nat} {status : _root_.Grpc.Status}
    {tag : Option String} {result : BytesResult} {later : Snapshot} {outcome : ByteArray}
    (active : cursor.outcome = none) (attempt : cursor.attempt = p.attempt)
    (ordinal : cursor.next = p.ordinal)
    (valid : 0 < limit ∧ limit ≤ maxPageReports)
    (cut : (readerAtAuthority p.endpoint p.id p.clientBudget).reader.readPage
      p.attempt p.ordinal limit initial = .error cause afterError)
    (waited : between afterError = .ok () s)
    (budget : Returns (liftM p.endpoint.deadline : IO Nat) s p.deadline t)
    (trace : Fallback.Exhausted p.endpoint p.deadline (some p.id) p.attempt p.ordinal limit t u)
    (refused : Returns (readRanges p.endpoint p.deadline p.attempt p.ordinal (some p.id) p.clientBudget)
      u (.error (0, .status status)) a)
    (code : status.code == .resourceExhausted)
    (ok : Returns (readRecord p.endpoint p.deadline p.attempt p.ordinal (some p.id) p.clientBudget status)
      a (.ok (tag, result)) b)
    (matched : p.matched)
    (recordId : Pair → ByteArray) (outcomeId : ByteArray → ByteArray)
    (capture : ∀ c, p.Callback c → Captured (p.Protected state) recordId outcomeId c)
    (accepted : Remote.poll (readerAtAuthority p.endpoint p.id p.clientBudget).reader cursor limit s =
      .ok (.ok progress) b)
    (resumed : ProtectedReplay state cursor [])
    (known : CoveredMarker state cursor.attempt cursor)
    (done : progress.cursor.outcome = some outcome)
    (served : Served state p.attempt later) :
    Remote.poll (readerAtAuthority p.endpoint p.id p.clientBudget).reader cursor limit initial =
      .error cause afterError ∧ progress.cursor.received.toList = later.rows ∧ later.outcome = some outcome := by
  have interrupted : Remote.poll (readerAtAuthority p.endpoint p.id p.clientBudget).reader
      cursor limit initial = .error cause afterError := by
    have positive : ¬ (limit == 0) = true := by simp; omega
    unfold Remote.poll Remote.pollFresh
    simp only [positive, active, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, attempt, ordinal]
    exact Hydra.WP.EIO.bind_of_error _ (Hydra.WP.EIO.bind_of_error _ cut)
  obtain ⟨page, raw, rfl, covered⟩ := p.covered_page valid budget trace refused code ok
    matched recordId outcomeId capture
  have reads : Reads state cursor initial ([] ++ progress.reports.toList) progress.cursor b := by
    refine .step (.between (.retry .start interrupted) waited) active accepted ?_
    intro other observed
    rw [attempt, ordinal, page] at observed
    cases observed
    exact covered
  obtain ⟨calls, _, _, protectedRows, marker⟩ := reads.replay resumed known
  have seen : progress.cursor.terminal.isSome := by
    cases eq : progress.cursor.terminal <;>
      simp [Remote.Cursor.outcome, Remote.Cursor.completedMarker, eq] at done ⊢
  rw [← attempt] at served
  exact ⟨interrupted, replay_complete calls protectedRows done (marker seen) served⟩

end Hydra.Evaluator.Grpc.RecordRange
