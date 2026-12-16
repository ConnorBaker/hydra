module

public import HydraEvaluationLinux.ManagedIets.Replay
public import HydraEvaluationLinux.ManagedIets.Observation
public import HydraEvaluationLinux.ManagedIets.Telemetry.Usage
import HydraFoundation.EST
import all Init.System.ST
import all Init.System.IO

/-! Read an optional phase observation for the command of a previously
accepted positive report. A report selects an execution, not a separate
billable segment for each job in that execution. -/

namespace Hydra.Evaluator.ManagedIets.ExitClaim

open Journal IetsJournal Telemetry
open Hydra.Usage.PhaseRecording (Recording)
open Hydra.Usage.PhaseSampler (Reading)

local notation "Token" => ST.Internal.Void IO.RealWorld
local notation "RawPage" => Page ByteArray ByteArray ByteArray

-- A logical outcome alone has no command nonce. Require the checked
-- journal join even when the command failed after some positive reports.
private def select (c : ExitClaim) (ordinal : Nat) (report : ByteArray) (page : RawPage) :
    Option (Nat × UInt32) := do
  guard (page.attempt = c.attempt ∧ page.source = c.source ∧ page.start = ordinal)
  let [row] := page.reports.toList | none
  guard (row.ordinal = ordinal ∧ row.report = report)
  let (parsed, _) ← (decodeReport report).toOption
  guard parsed.result.isOk
  let terminal ← page.terminal
  guard (ordinal < terminal.reportCount)
  let observed ← (decodeObservedTerminal c.attempt c.source terminal.outcome).toOption
  guard (observed.joined.map (·.unit) = some (commandUnit c.nonce))
  match observed.outcome with
  | .completed => return (terminal.reportCount, 0)
  | .commandFailed code _ => return (terminal.reportCount, code)
  | .prelaunchRejected _ => none

/-- Look up the exact report under the protected handle. Require the
journal and command exit receipt to agree on count and status before
reopening both retained files. IO errors propagate to the audit caller. -/
public def reportSample {id : JournalAuthority.Id} (c : ExitClaim)
    (handle : SQLiteJournal.Protected id) (ordinal : Nat) (report : ByteArray)
    (seg : Segment) (files : System.FilePath) (snap : Snapshot) :
    IO (Option (Recording × List Reading)) := do
  unless validNonce c.nonce ∧ seg.target.execution = ⟨id.val, c.attempt, c.nonce⟩ ∧
      matchesSource snap.marker c.source do return none
  let .page page ← handle.store.reader.readPage c.attempt ordinal 1 | return none
  let some (count, code) := c.select ordinal report page | return none
  unless (← c.observe count) = code do return none
  seg.reopen c.directory files snap

variable {id : JournalAuthority.Id} {c : ExitClaim} {ordinal : Nat} {report : ByteArray}
    {handle : SQLiteJournal.Protected id} {page : RawPage}
    {seg : Segment} {files : System.FilePath} {snap : Snapshot}
    {record : Recording} {rows : List Reading} {s t : Token}

/-- The requested positive row, its command status and its join in
a single retained journal page. -/
public def JoinedRow (c : ExitClaim) (ordinal : Nat) (report : ByteArray) (page : RawPage)
    (count : Nat) (code : UInt32) : Prop :=
    page.attempt = c.attempt ∧ page.source = c.source ∧ page.start = ordinal ∧
    page.reports.toList = [⟨ordinal, report⟩] ∧
    (∃ name job text, decodeReport report = .ok (⟨name, .ok job⟩, text)) ∧
    ordinal < count ∧
    ∃ bytes observed, page.terminal = some ⟨count, bytes⟩ ∧
      decodeObservedTerminal c.attempt c.source bytes = .ok observed ∧
      observed.joined.map (·.unit) = some (commandUnit c.nonce) ∧
      ((observed.outcome = .completed ∧ code = 0) ∨
        ∃ message, observed.outcome = .commandFailed code message)

private theorem selected {count code}
    (ok : c.select ordinal report page = some (count, code)) :
    c.JoinedRow ordinal report page count code := by
  unfold select at ok
  simp only [Option.bind_eq_some_iff, Bind.bind] at ok
  obtain ⟨_, first, rest⟩ := ok
  simp [guard] at first
  split at rest <;> try contradiction
  rename_i row found
  simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨_, matchesRow, ⟨⟨name, result⟩, text⟩, parsed, _, positive, ⟨n, bytes⟩,
    sealed, _, bound, observed, decoded, _, same, exit⟩ := rest
  simp [guard] at matchesRow positive bound same
  obtain ⟨atIndex, raw⟩ := matchesRow
  cases row
  simp only at atIndex raw
  subst_vars
  cases result <;> try contradiction
  have fromOption {α : Type} {r : Except String α} {v : α} (h : r.toOption = some v) :
      r = .ok v := by cases r <;> cases h; rfl
  refine ⟨first.1, first.2.1, first.2.2, found, ⟨_, _, _, fromOption parsed⟩, ?_⟩
  split at exit <;> cases exit
  · exact ⟨bound, bytes, observed, sealed, fromOption decoded, by simpa using same, .inl ⟨by assumption, rfl⟩⟩
  · exact ⟨bound, bytes, observed, sealed, fromOption decoded, by simpa using same, .inr ⟨_, by assumption⟩⟩

/-- Success requires the indexed journal row, an actual command receipt
and both retained sample texts. The journal and command use one attempt
and source. The marker and row's join identify the same nonce. -/
public theorem sampled
    (ok : c.reportSample handle ordinal report seg files snap s = .ok (some (record, rows)) t) :
    seg.target.execution = ⟨id.val, c.attempt, c.nonce⟩ ∧
    ∃ page count code u v wire,
      handle.store.reader.readPage c.attempt ordinal 1 s = .ok (.page page) u ∧
      c.JoinedRow ordinal report page count code ∧
      IO.FS.readFile (c.directory / s!"{c.nonce}.exit.json") u = .ok wire v ∧
      c.Recorded count code wire ∧
      seg.reopen c.directory files snap v = .ok (some (record, rows)) t ∧
      seg.verify snap = some (record, rows) := by
  unfold reportSample at ok
  split at ok <;> try cases ok
  rename_i checked
  obtain ⟨reply, u, read, rest⟩ := Hydra.EST.bind_ok.mp ok
  cases reply <;> try cases rest
  rename_i page
  dsimp only at rest
  cases chosen : c.select ordinal report page with
  | none => rw [chosen] at rest; cases rest
  | some value =>
    obtain ⟨count, code⟩ := value
    rw [chosen] at rest
    obtain ⟨status, v, receipt, done⟩ := Hydra.EST.bind_ok.mp rest
    split at done <;> try cases done
    rename_i matched
    subst status
    obtain ⟨wire, file, valid⟩ := recorded receipt
    exact ⟨checked.2.1, page, count, code, u, v, wire, read, selected chosen, file, valid,
      done, (Segment.reopened done).choose_spec.2.2⟩

/-- Successful lookup checked the exact journal source against the
post-spawn marker reopened for this segment. -/
public theorem sampled_source
    (ok : c.reportSample handle ordinal report seg files snap s = .ok (some (record, rows)) t) :
    matchesSource snap.marker c.source = true := by
  unfold reportSample at ok
  split at ok <;> try cases ok
  rename_i checked
  exact checked.2.2

/-- The marker reopened for this report identifies the same attributed
profile binding and operation as the checked journal source. -/
public theorem sampled_origin {binding token other operation : ByteArray}
    (ok : c.reportSample handle ordinal report seg files snap s = .ok (some (record, rows)) t)
    (bound : c.source = Profiles.journalBinding binding (some token))
    (original : Profiles.validOperation token) (valid : Profiles.validOperation operation)
    (marked : matchesSource snap.marker (Profiles.journalBinding other (some operation))) :
    binding = other ∧ token = operation := by
  exact Profiles.journalBinding_attributed_eq original valid
    (bound.symm.trans (source_unique (sampled_source ok) marked))

/-- For the same ordinal-zero lookup, a detached retry can only accept
the original profile binding and operation token. This compares two
callers at one read state, not reads separated by a possible restore. -/
public theorem sampled_replay {authority : Detached.Authority} {a b d : Token}
    {nonce : String} {binding token operation : ByteArray}
    (opened : SQLiteJournal.openProtected authority.sqlite authority.database id a = .ok handle b)
    (generated : freshNonce d = .ok nonce s)
    (ok : c.reportSample handle 0 report seg files snap s = .ok (some (record, rows)) t)
    (bound : c.source = Profiles.journalBinding binding (some token))
    (original : Profiles.validOperation token) (valid : Profiles.validOperation operation)
    (publication : Option DerivationPublication.Config) (telemetry : Option Telemetry.Config)
    (staging : Array InputStaging.Route) (cap : Option Nat) (profile : Profiles.Profile) (exe : String) :
    ∃ page u, handle.store.reader.readPage c.attempt 0 1 s = .ok (.page page) u ∧
      (authority.start publication (some id) telemetry staging cap c.attempt profile exe operation d =
        .ok .replayed u ↔ binding = profile.binding exe ∧ token = operation) := by
  obtain ⟨_, page, _, _, u, _, _, read, row, _⟩ := sampled ok
  exact ⟨page, u, read, authority.replayed_iff opened generated read (row.2.1.trans bound)
    original valid publication telemetry staging cap profile exe⟩

/-- Independent physical provider evidence gives one marked launch
for all the retained samples. A journal row alone cannot supply it. -/
public theorem sampled_launch {Launch : Type} {provider : PhaseTelemetry.Provider Launch}
    (ok : c.reportSample handle ordinal report seg files snap s = .ok (some (record, rows)) t)
    (physical : provider.evidence seg.target rows) :
    ∃ launch, provider.started launch ⟨id.val, c.attempt, c.nonce⟩ seg.target.startedUsec ∧
      provider.owns launch seg.target.worker seg.target.scope seg.target.incarnation ∧
      (∀ r ∈ rows, provider.measured launch r) ∧
      ∀ y, provider.owns y seg.target.worker seg.target.scope seg.target.incarnation → y = launch := by
  obtain ⟨execution, _, _, _, _, _, _, _, _, _, _, _, verified⟩ := sampled ok
  obtain ⟨⟨_, _, accepted⟩, _⟩ := Segment.verified verified
  rw [← execution]
  exact PhaseTelemetry.Provider.attached (checked_binding accepted).2.2.2 physical

open Hydra.Usage.PhaseAccounting

variable {Launch : Type} [DecidableEq Launch] {meter : Usage.SystemdTelemetry.Attachment}
    {epoch : String} {admitted : Launch}
    {histories : List (PhaseTelemetry.Target → Option Reading → Option Launch)}

/-- Audit a returned sample against an independent historical meter and
possible producer histories. Query each history for the marker with `none`
and each full endpoint with `some`. Missing provenance rejects the audit.
A missing metric inside an attributed reading remains unavailable. -/
public def auditAttachment (seg : Segment) (rows : List Reading) (meter : Usage.SystemdTelemetry.Attachment)
    (epoch : String) (admitted : Launch)
    (histories : List (PhaseTelemetry.Target → Option Reading → Option Launch)) : Bool :=
  decide (meter.unit = commandUnit seg.target.execution.id ∧
    meter.invocation = seg.target.incarnation ∧ meter.scope = seg.target.scope ∧
    meter.epoch = some epoch) &&
    !histories.isEmpty && histories.all fun origin =>
      decide (origin seg.target none = some admitted) &&
        rows.all fun r => decide (origin seg.target (some r) = some admitted)

/-- For a successful report lookup, agreement on just the retained prefix
is necessary and sufficient at the pinned unit and meter. Alternatives
can disagree elsewhere. The provider must justify coverage. -/
public theorem auditAttachment_iff
    (ok : c.reportSample handle ordinal report seg files snap s = .ok (some (record, rows)) t) :
    auditAttachment seg rows meter epoch admitted histories = true ↔
      meter.unit = commandUnit c.nonce ∧ meter.invocation = seg.target.incarnation ∧
      some meter.scope = record.profile.scope ∧ meter.epoch = some epoch ∧
      histories ≠ [] ∧ ∀ origin ∈ histories,
        origin seg.target none = some admitted ∧
        ∀ r ∈ rows, origin seg.target (some r) = some admitted := by
  obtain ⟨execution, _, _, _, _, _, _, _, _, _, _, _, verified⟩ := sampled ok
  obtain ⟨⟨_, _, accepted⟩, _⟩ := Segment.verified verified
  have scope := (PhaseTelemetry.Target.identity (checked_binding accepted).2.2.2).2.2.2.2.2.1
  simp only [auditAttachment, execution, scope, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, Option.some.injEq, and_assoc]

/-- If the alternatives cover each actual observation, the admitted
launch produced every retained reading of this journal execution. Even a
successful audit cannot turn a broken counter sequence into a CPU charge. -/
public theorem audited_sample
    (ok : c.reportSample handle ordinal report seg files snap s = .ok (some (record, rows)) t)
    (passed : auditAttachment seg rows meter epoch admitted histories)
    {actual : PhaseTelemetry.Target → Option Reading → Option Launch}
    (covered : ∀ query ∈ none :: rows.map some, ∃ origin ∈ histories,
      actual seg.target query = origin seg.target query) :
    seg.target.execution = ⟨id.val, c.attempt, c.nonce⟩ ∧
    actual seg.target none = some admitted ∧
    (∀ r ∈ rows, actual seg.target (some r) = some admitted) ∧
    (¬ rows.IsChain Advances → cpuTotal record.profile.points.toList = none) := by
  obtain ⟨_, _, _, _, _, agree⟩ := (auditAttachment_iff ok).mp passed
  obtain ⟨execution, _, _, _, _, _, _, _, _, _, _, _, verified⟩ := sampled ok
  obtain ⟨marker, mem, start⟩ := covered none List.mem_cons_self
  refine ⟨execution, start.trans (agree marker mem).1, ?_, ?_⟩
  · intro r hr
    obtain ⟨origin, listed, same⟩ := covered (some r) (List.mem_cons_of_mem _ (List.mem_map_of_mem hr))
    exact same.trans ((agree origin listed).2 r hr)
  · obtain ⟨_, first, tail, _, rfl, _, chain, _⟩ := Segment.verified verified
    exact chain.cpu_gap

/-- Even at identical unit, invocation, epoch and counter values, dropping
a possible replacement can turn rejection into acceptance. The two histories
agree on the admitted marker and disagree on every retained reading. -/
public theorem omitted_replacement
    (ok : c.reportSample handle ordinal report seg files snap s = .ok (some (record, rows)) t)
    (unit : meter.unit = commandUnit c.nonce) (invocation : meter.invocation = seg.target.incarnation)
    (scope : some meter.scope = record.profile.scope) (pinned : meter.epoch = some epoch) :
    let original := fun (_ : PhaseTelemetry.Target) (_ : Option Reading) => some false
    let replaced := fun (_ : PhaseTelemetry.Target) (row : Option Reading) => some row.isSome
    auditAttachment seg rows meter epoch false [original] = true ∧
      auditAttachment seg rows meter epoch false [original, replaced] = false := by
  intro original replaced
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, verified⟩ := sampled ok
  obtain ⟨_, first, tail, _, rfl, _⟩ := Segment.verified verified
  constructor
  · exact (auditAttachment_iff ok).mpr ⟨unit, invocation, scope, pinned, by simp, by simp [original]⟩
  · apply Bool.eq_false_iff.mpr
    intro accepted
    obtain ⟨_, _, _, _, _, agree⟩ := (auditAttachment_iff ok).mp accepted
    have different := (agree replaced (by simp)).2 first List.mem_cons_self
    simp [replaced] at different

end Hydra.Evaluator.ManagedIets.ExitClaim
