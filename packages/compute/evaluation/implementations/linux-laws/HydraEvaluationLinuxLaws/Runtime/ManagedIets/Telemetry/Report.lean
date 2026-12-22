module

public import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Replay
public import HydraMeteringLaws.UsageEndpoints
public import HydraFoundationProof.WP
import all HydraEvaluationLinux.ManagedIets.Telemetry
import all HydraMeteringLaws.UsageEndpoints
import all HydraMetering.PhaseAccounting

/-! A managed observation consists of two separately published files.
Pin the exact text of both for each immutable revision. The caller supplies
the protected revision index and owner assignments. Read an optional phase
observation for the command of a previously accepted positive report. -/

namespace Hydra.Evaluator.ManagedIets

namespace Telemetry

open Lean Hydra.Usage Hydra.UsageWindow Hydra.WP

section
set_option experimental.vcgen true

/-- A correction may replace the evidence for this interval, but cannot
substitute a longer or shorter collection from the same execution. -/
public structure Segment where
  /-- Independent execution, workload and managed meter binding. -/
  target : PhaseTelemetry.Target
  /-- First measured timestamp in the target clock. -/
  firstUsec : Nat
  /-- Final measured timestamp in the target clock. -/
  lastUsec : Nat
  /-- Charge timestamp for the inclusive usage window. -/
  stamp : Nat

/-- Text retained under one revision. Equal paths do not identify the text. -/
public structure Snapshot where
  /-- Original private start marker text. -/
  marker : String
  /-- Original recording envelope, including the retained readings. -/
  recording : String
  deriving DecidableEq

/-- Recheck both files against an independent execution and interval. -/
public def Segment.verify (seg : Segment) (snap : Snapshot) :
    Option (PhaseRecording.Recording × List PhaseSampler.Reading) := do
  guard (validNonce seg.target.execution.id)
  let json ← (Json.parse snap.recording).toOption
  let (record, rows) ← checked seg.target snap.marker json
  let start := seg.target.startedUsec + record.offsetUsec
  guard (start = seg.firstUsec ∧
    start + (record.profile.points.toList.map PhaseProfile.Point.runningUsec).sum = seg.lastUsec)
  return (record, rows)

/-- Require the published names in the private command and recording
directories. Missing files raise IO errors. Changed text withholds the
reading even when it still decodes to a valid recording. -/
public def Segment.reopen (seg : Segment) (commands recordings : System.FilePath)
    (snap : Snapshot) : IO (Option (PhaseRecording.Recording × List PhaseSampler.Reading)) := do
  let nonce := seg.target.execution.id
  unless validNonce nonce do return none
  let wire ← IO.FS.readFile (marker commands nonce)
  let text ← IO.FS.readFile (recordings / s!"{nonce}.json")
  if wire = snap.marker ∧ text = snap.recording then return seg.verify snap
  return none

variable {seg : Segment} {snap : Snapshot} {commands recordings : System.FilePath}
  {s t : World} {record : PhaseRecording.Recording} {rows : List PhaseSampler.Reading}

/-- Successful replay used both retained texts for the exact execution.
The two reads need not constitute an atomic snapshot. -/
public theorem Segment.reopened
    (ok : seg.reopen commands recordings snap s = .ok (some (record, rows)) t) :
    ∃ u, IO.FS.readFile (commands / s!"{seg.target.execution.id}.started.json") s = .ok snap.marker u ∧
      IO.FS.readFile (recordings / s!"{seg.target.execution.id}.json") u = .ok snap.recording t ∧
      seg.verify snap = some (record, rows) := by
  apply Triple.of_ok ok; unfold reopen; vcgen
  all_goals first | contradiction | (
    cases (by assumption : _ = snap.marker ∧ _ = snap.recording)
    subst_vars
    exact ⟨_, by simpa [marker] using (by assumption), by assumption, by assumption⟩)

/-- Independent cumulative CPU readings taken immediately before and
after each end of a segment, in chronological order and microseconds. -/
public structure CpuBrackets where
  /-- Before the first reading. -/
  firstLow : Nat
  /-- After the first reading. -/
  firstHigh : Nat
  /-- Before the last reading. -/
  lastLow : Nat
  /-- After the last reading. -/
  lastHigh : Nat

/-- Require measured intervals and check both absolute counters. Verified
replay makes the first counter plus the total the final counter. -/
public def Segment.cpuWithin (seg : Segment) (snap : Snapshot) (b : CpuBrackets) : Option Nat := do
  let (r, rs) ← seg.verify snap
  let first ← rs.head?
  let start ← first.cpuUsec
  let n ← PhaseAccounting.cpuTotal r.profile.points.toList
  guard (b.firstLow ≤ start ∧ start ≤ b.firstHigh ∧ b.firstHigh ≤ b.lastLow ∧
    b.lastLow ≤ start + n ∧ start + n ≤ b.lastHigh)
  return n

variable {b : CpuBrackets} {n : Nat}

/-- Two independent observations bracketing one retained reading.
Time uses the sampler's monotonic clock. CPU uses cumulative usage_usec.
The provider must authenticate the samples and their order at the meter. -/
public structure CpuBand where
  /-- Monotonic microseconds before the retained reading. -/
  beforeUsec : Nat
  /-- Monotonic microseconds after the retained reading. -/
  afterUsec : Nat
  /-- Earlier cumulative CPU in microseconds. -/
  low : Nat
  /-- Later cumulative CPU in microseconds. -/
  high : Nat

/-- An independently retained series for the exact command-side pin.
That pin names the start marker, profile, worker, unit and meter epoch. -/
public structure CpuTrace where
  /-- Original canonical text of the meter binding. -/
  pin : String
  /-- One band per retained reading, in acquisition order. -/
  bands : List CpuBand

/-- A missing counter supplies no upper or lower bound. -/
public def CpuBand.Contains (b : CpuBand) (r : PhaseSampler.Reading) : Prop :=
  b.beforeUsec ≤ r.clockUsec ∧ r.clockUsec ≤ b.afterUsec ∧
    r.cpuUsec.isSome ∧ b.low ≤ r.cpuUsec.getD 0 ∧ r.cpuUsec.getD 0 ≤ b.high

/-- The inner bounds must also be in chronological and counter order. -/
public def CpuBand.Before (a b : CpuBand) : Prop :=
  a.afterUsec ≤ b.beforeUsec ∧ a.high ≤ b.low

/-- The possible CPU charge and duration between two adjacent observations. -/
public def CpuBand.Bounds (pair : CpuBand × CpuBand) (p : PhaseProfile.Point) : Prop :=
  pair.2.beforeUsec - pair.1.afterUsec ≤ p.runningUsec ∧
  p.runningUsec ≤ pair.2.afterUsec - pair.1.beforeUsec ∧
  ∃ used, p.cpuUsec = some used ∧ pair.2.low - pair.1.high ≤ used ∧ used ≤ pair.2.high - pair.1.low

/-- Every adjacent pair constrains exactly one retained point. This
compares all samples even when the same total admits other histories. -/
public theorem CpuBand.intervals {first tail points last bands}
    (chain : PhaseAccounting.Chain first tail points last)
    (aligned : List.Forall₂ Contains bands (first :: tail)) (ordered : bands.IsChain Before) :
    List.Forall₂ Bounds (bands.zip bands.tail) points := by
  induction chain generalizing bands with
  | nil => cases aligned with | cons _ rest => cases rest; exact .nil
  | @cons first next last tail point points step _ ih =>
    cases aligned with
    | @cons a _ bs _ head rest =>
      cases rest with
      | @cons b _ cs _ second suffix =>
        obtain ⟨prior, later⟩ := List.isChain_cons_cons.mp ordered; refine .cons ?_ (ih (.cons second suffix) later)
        obtain ⟨_, _, dur, charge⟩ := PhaseAccounting.checked step; unfold Contains at head second; unfold Before at prior
        cases x : first.cpuUsec <;> simp [x] at head; cases y : next.cpuUsec <;> simp [y] at second
        rename_i l r; simp only [Bounds]
        exact ⟨by omega, by omega, _, (charge (r - l)).mpr ⟨l, x, by rw [y]; congr; omega⟩, by omega, by omega⟩

/-- Identify the authorized source bytes and its exact meter contract.
Path-only attachment is insufficient for this stronger audit. -/
public def CpuTrace.Bound (trace : CpuTrace) (seg : Segment) (snap : Snapshot)
    (attachment : Attachment) (meter : SystemdTelemetry.Attachment) (source : ByteArray) : Prop :=
  let target := seg.target; let config := attachment.config
  attachment.authority.val = target.execution.authority ∧ config.stat.isSome ∧ meter.epoch.isSome ∧
  config.worker = target.worker ∧ config.workKey = target.workKey ∧
  meter.unit = commandUnit target.execution.id ∧ meter.invocation = target.incarnation ∧
  meter.scope = target.scope ∧ matchesSource snap.marker source ∧ acceptsBinding trace.pin snap.marker config meter

private instance (trace : CpuTrace) (seg : Segment) (snap : Snapshot) (attachment : Attachment)
    (meter : SystemdTelemetry.Attachment) (source : ByteArray) : Decidable (trace.Bound seg snap attachment meter source) := by
  unfold CpuTrace.Bound; dsimp only; infer_instance
private instance (a b : CpuBand) : Decidable (a.Before b) := by unfold CpuBand.Before; infer_instance
private instance (b : CpuBand) (r : PhaseSampler.Reading) : Decidable (b.Contains r) := by unfold CpuBand.Contains; infer_instance

/-- Verify a retained snapshot against the entire independently supplied
series. This optional check returns only the CPU inside the sampled prefix. -/
public def Segment.auditCpu (seg : Segment) (snap : Snapshot) (attachment : Attachment)
    (meter : SystemdTelemetry.Attachment) (source : ByteArray) (trace : CpuTrace) : Option Nat := do
  guard (trace.Bound seg snap attachment meter source)
  let (r, rs) ← seg.verify snap
  guard (List.Forall₂ CpuBand.Contains trace.bands rs ∧ trace.bands.IsChain CpuBand.Before)
  PhaseAccounting.cpuTotal r.profile.points.toList

/-- Read the marker and recording, followed by the original meter pin.
As with segment replay these are separate reads. A valid nonce is checked
before any file name derived from it is used. -/
public def Segment.reopenCpu (seg : Segment) (commands : System.FilePath) (snap : Snapshot)
    (attachment : Attachment) (meter : SystemdTelemetry.Attachment) (source : ByteArray)
    (trace : CpuTrace) : IO (Option Nat) := do
  let some _ ← seg.reopen commands attachment.config.directory snap | return none
  let pin ← IO.FS.readFile (commands / s!"{seg.target.execution.id}.meter.json")
  if pin = trace.pin then return seg.auditCpu snap attachment meter source trace
  return none

variable {trace : CpuTrace} {attachment : Attachment} {meter : SystemdTelemetry.Attachment} {source : ByteArray}

/-- Both bounds refer to observations by the indicated provider. Use the
original full reading so CPU and clock cannot come from different samples. -/
public def CpuTrace.Observed (trace : CpuTrace) (incarnation : String) (measured : PhaseSampler.Reading → Prop) : Prop :=
  ∀ b ∈ trace.bands, ∀ pair ∈ [(b.beforeUsec, b.low), (b.afterUsec, b.high)],
    ∃ r, measured r ∧ r.incarnation = incarnation ∧ r.clockUsec = pair.1 ∧ r.cpuUsec = some pair.2

variable {Key Owner : Type}

/-- A revision identifies the retained text pair and owner for each key.
A malformed or misaligned recording supplies no profile. -/
public def history (segment : Key → Segment) (files : Nat → Key → Option Snapshot)
    (owner : Nat → Key → Owner) : CpuHistory Key Owner where
  stamp k := (segment k).stamp
  source k :=
    let t := (segment k).target
    PhaseTelemetry.source t.execution t.incarnation t.worker t.workKey t.scope .elapsed (pure none)
  profile rev k := do
    let snap ← files rev k; let (r, _) ← (segment k).verify snap; return r.profile
  owner

end
end Telemetry

namespace ExitClaim

open Journal IetsJournal Telemetry
open Hydra.Usage.PhaseRecording (Recording)
open Hydra.Usage.PhaseSampler (Reading)
open Hydra.WP

local notation "RawPage" => Page ByteArray ByteArray ByteArray

private def select (c : ExitClaim) (ordinal : Nat) (report : ByteArray) (page : RawPage) : Option (Nat × UInt32) := do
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
    {record : Recording} {rows : List Reading} {s t : World}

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

private theorem selected {count code} (ok : c.select ordinal report page = some (count, code)) :
    c.JoinedRow ordinal report page count code := by
  unfold select at ok; simp only [Option.bind_eq_some_iff, Bind.bind] at ok; obtain ⟨_, first, rest⟩ := ok; simp [guard] at first
  split at rest <;> try contradiction
  rename_i row found; simp only [Option.bind_eq_some_iff] at rest
  obtain ⟨_, matchesRow, ⟨⟨name, result⟩, text⟩, parsed, _, positive, ⟨n, bytes⟩, sealed, _, bound, observed, decoded, _, same, exit⟩ := rest
  simp [guard] at matchesRow positive bound same; cases row; obtain ⟨rfl, rfl⟩ := matchesRow; cases result <;> try contradiction
  have fromOption {α : Type} {r : Except String α} {v : α} (h : r.toOption = some v) : r = .ok v := by cases r <;> cases h; rfl
  refine ⟨first.1, first.2.1, first.2.2, found, ⟨_, _, _, fromOption parsed⟩, ?_⟩
  split at exit <;> cases exit <;> [exact ⟨bound, bytes, observed, sealed, fromOption decoded, by simpa using same, .inl ⟨‹_›, rfl⟩⟩;
    exact ⟨bound, bytes, observed, sealed, fromOption decoded, by simpa using same, .inr ⟨_, ‹_›⟩⟩]

section
set_option experimental.vcgen true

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
  apply Triple.of_ok ok; unfold reportSample; vcgen
  · exact (by assumption : validNonce c.nonce = true ∧ _ ∧ _).2.1
  · subst_vars; obtain ⟨wire, file, valid⟩ := recorded ‹c.observe _ _ = .ok _ _›
    exact ⟨_, _, _, _, _, wire, ‹_›, selected ‹_›, file, valid, ‹_›, (Segment.reopened ‹_›).choose_spec.2.2⟩
  all_goals contradiction

end

end ExitClaim
end Hydra.Evaluator.ManagedIets

namespace Hydra.Evaluator.ManagedIets.Telemetry

open Hydra.Usage Hydra.WP

/-- A successful `reopenCpu` replays both retained files against the exact
execution, reads the matching meter pin, checks `CpuTrace.Bound`, verifies
per-reading `CpuBand.Contains` and chronological/counter ordering across the
entire retained series, and returns the exact `PhaseAccounting.cpuTotal`. -/
public theorem Segment.reopenCpu_audited
    {seg : Segment} {commands : System.FilePath} {snap : Snapshot}
    {attachment : Attachment} {meter : SystemdTelemetry.Attachment}
    {source : ByteArray} {trace : CpuTrace} {s t : World} {total : Nat}
    (ok : seg.reopenCpu commands snap attachment meter source trace s = .ok (some total) t) :
    ∃ u r rs,
      seg.reopen commands attachment.config.directory snap s = .ok (some (r, rs)) u ∧
      seg.verify snap = some (r, rs) ∧
      IO.FS.readFile (commands / s!"{seg.target.execution.id}.meter.json") u = .ok trace.pin t ∧
      trace.Bound seg snap attachment meter source ∧
      List.Forall₂ CpuBand.Contains trace.bands rs ∧
      trace.bands.IsChain CpuBand.Before ∧
      PhaseAccounting.cpuTotal r.profile.points.toList = some total := by
  unfold reopenCpu at ok
  obtain ⟨opt, u, hreopen, rest⟩ := EIO.bind_ok ok
  cases opt with
  | none => cases (EIO.pure_ok rest).1
  | some pair =>
    obtain ⟨r, rs⟩ := pair
    obtain ⟨pin, w, hpin, tail⟩ := EIO.bind_ok rest
    split at tail
    · rename_i heq
      subst pin
      have ⟨haudit, rfl⟩ := EIO.pure_ok tail
      unfold auditCpu at haudit
      simp only [Bind.bind, Option.bind_eq_some_iff] at haudit
      obtain ⟨_, hbound, ⟨r', rs'⟩, hver, _, hcheck, hcpu⟩ := haudit
      simp only [guard] at hbound hcheck
      split at hbound
      · rename_i hB
        split at hcheck
        · rename_i hC
          have hreopen_ver := (Segment.reopened hreopen).choose_spec.2.2
          rw [hreopen_ver] at hver; cases Option.some.inj hver
          exact ⟨u, r, rs, hreopen, hreopen_ver, hpin, hB, hC.1, hC.2, hcpu⟩
        · cases hcheck
      · cases hbound
    · cases (EIO.pure_ok tail).1

end Hydra.Evaluator.ManagedIets.Telemetry
