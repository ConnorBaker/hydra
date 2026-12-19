module

public import HydraEvaluationLinux.ManagedIets.Telemetry
public import HydraEvaluationLinuxLaws.ManagedIets.Telemetry
public import HydraEvaluationLaws.PhaseTelemetry
public import HydraMeteringLaws.UsageEndpoints
import all HydraEvaluationLinux.ManagedIets.Telemetry
import all HydraMeteringLaws.UsageEndpoints
import all HydraMeteringLaws.UsageCommit
import all HydraMetering.PhaseAccounting
import HydraFoundationProof.WP
public import HydraMeteringLaws.PhaseAccounting

/-! A managed observation consists of two separately published files.
Pin the exact text of both for each immutable revision. The caller supplies
the protected revision index and owner assignments. -/

namespace Hydra.Evaluator.ManagedIets.Telemetry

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

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- After reading a crossed or unattributed marker, the observer returns at
that same state, before querying the manager or binding a first meter. -/
public theorem observe_refused {attachment directory attempt nonce source wire} {s t : Token}
    (read : readStart attachment directory attempt nonce s = .ok (some wire) t)
    (crossed : matchesSource wire source = false) :
    observe attachment directory attempt nonce source s = .ok () t := by
  unfold observe
  rw [EIO.bind_of_ok _ read]
  simp only [crossed, Bool.false_eq_true, ↓reduceIte]
  exact Triple.ok_of (by vcgen)

/-- With the original source and start marker, a refused attachment
ends the observer at that IO state, before any meter binding or recording. -/
public theorem observe_unattached {attachment directory attempt nonce source wire invocation stamp}
    {s t u : Token}
    (read : readStart attachment directory attempt nonce s = .ok (some wire) t)
    (attributed : matchesSource wire source)
    (marked : readMarker ⟨attachment.authority.val, attempt, nonce⟩ wire = some (invocation, stamp))
    (refused : SystemdTelemetry.attachPinned attachment.config.systemctl
      attachment.config.cgroupRoot (commandUnit nonce) invocation attachment.config.stat t =
        .ok none u) :
    observe attachment directory attempt nonce source s = .ok () u := by
  unfold observe
  rw [EIO.bind_of_ok _ read]
  simp only [attributed, marked, ↓reduceIte]
  rw [EIO.bind_of_ok _ refused]
  exact Triple.ok_of (by vcgen)

variable {seg : Segment} {snap : Snapshot} {commands recordings : System.FilePath}
  {s t : Token} {record : PhaseRecording.Recording} {rows : List PhaseSampler.Reading}

/-- Successful replay used both retained texts for the exact execution.
The two reads need not constitute an atomic snapshot. -/
public theorem Segment.reopened
    (ok : seg.reopen commands recordings snap s = .ok (some (record, rows)) t) :
    ∃ u, IO.FS.readFile (commands / s!"{seg.target.execution.id}.started.json") s =
      .ok snap.marker u ∧
      IO.FS.readFile (recordings / s!"{seg.target.execution.id}.json") u = .ok snap.recording t ∧
      seg.verify snap = some (record, rows) := by
  apply Triple.of_ok ok
  unfold reopen
  vcgen
  all_goals first | contradiction | (
    cases (by assumption : _ = snap.marker ∧ _ = snap.recording)
    subst_vars
    exact ⟨_, by simpa [marker] using (by assumption), by assumption, by assumption⟩)

/-- Recover the checked envelope for provider attribution and locate
the exact measured interval in the execution's clock. -/
public theorem Segment.verified (ok : seg.verify snap = some (record, rows)) :
    (∃ json, Json.parse snap.recording = .ok json ∧
      checked seg.target snap.marker json = some (record, rows)) ∧
    ∃ first tail last, rows = first :: tail ∧ last ∈ rows ∧
      PhaseAccounting.Chain first tail record.profile.points.toList last ∧
      first.clockUsec = seg.firstUsec ∧ last.clockUsec = seg.lastUsec := by
  unfold verify at ok
  simp only [Option.bind_eq_some_iff, Bind.bind, Option.pure_def] at ok
  obtain ⟨_, _, json, parsed, ⟨r, rs⟩, checked, _, guardOk, same⟩ := ok
  cases same
  obtain ⟨_, _, _, accepted⟩ := checked_binding checked
  obtain ⟨first, tail, last, rfl, _, chain, start, stop, _⟩ := PhaseTelemetry.Target.intervals accepted
  have mem {a z : PhaseSampler.Reading} {xs ps} (h : PhaseAccounting.Chain a xs ps z) :
      z ∈ a :: xs := by
    induction h with
    | nil => simp
    | cons _ _ ih => exact List.mem_cons_of_mem _ ih
  simp [guard] at guardOk
  exact ⟨⟨json, by cases e : Json.parse snap.recording <;> rw [e] at parsed <;> cases parsed; rfl,
    checked⟩, first, tail, last, rfl, mem chain, chain, start.trans guardOk.1, stop.symm.trans guardOk.2⟩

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

/-- Even a shift preserving every interval charge fails when either
absolute endpoint leaves its bracket. A decrease between successive samples
leaves no measured total. -/
public theorem Segment.cpuWithin_iff {first tail last}
    (verified : seg.verify snap = some (record, first :: tail))
    (chain : PhaseAccounting.Chain first tail record.profile.points.toList last) :
    seg.cpuWithin snap b = some n ↔
      PhaseAccounting.cpuTotal record.profile.points.toList = some n ∧
      ∃ start, first.cpuUsec = some start ∧ last.cpuUsec = some (start + n) ∧
        b.firstLow ≤ start ∧ start ≤ b.firstHigh ∧ b.firstHigh ≤ b.lastLow ∧
        b.lastLow ≤ start + n ∧ start + n ≤ b.lastHigh := by
  simp only [cpuWithin, verified, Bind.bind, Option.bind_some, List.head?_cons]
  cases total : PhaseAccounting.cpuTotal record.profile.points.toList with
  | none => cases first.cpuUsec <;> simp
  | some used =>
    obtain ⟨_, _, start, left, right⟩ := (chain.cpu_exact used).mp total
    simp [left, right, guard]
    grind

/-- With independent provider evidence the checked total belongs to one
launch across the reopened interval. The bounds require external reads
of the same cumulative meter, including continuity between observations. -/
public theorem Segment.cpuWithin_launch {Launch : Type} {provider : PhaseTelemetry.Provider Launch}
    (opened : seg.reopen commands recordings snap s = .ok (some (record, rows)) t)
    (origin : provider.evidence seg.target rows)
    (accepted : seg.cpuWithin snap b = some n) :
    ∃ launch first tail last start,
      provider.started launch seg.target.execution seg.target.startedUsec ∧
      provider.owns launch seg.target.worker seg.target.scope seg.target.incarnation ∧
      (∀ y, provider.owns y seg.target.worker seg.target.scope seg.target.incarnation → y = launch) ∧
      (∀ r ∈ rows, provider.measured launch r) ∧
      rows = first :: tail ∧ last ∈ rows ∧
      PhaseAccounting.Chain first tail record.profile.points.toList last ∧
      PhaseAccounting.cpuTotal record.profile.points.toList = some n ∧
      rows.IsChain PhaseAccounting.Advances ∧
      first.clockUsec = seg.firstUsec ∧ last.clockUsec = seg.lastUsec ∧
      first.cpuUsec = some start ∧ last.cpuUsec = some (start + n) ∧
      b.lastLow - b.firstHigh ≤ n ∧ n ≤ b.lastHigh - b.firstLow := by
  obtain ⟨_, _, _, verified⟩ := reopened opened
  obtain ⟨⟨_, _, checked⟩, first, tail, last, rfl, mem, chain, left, right⟩ :=
    Segment.verified verified
  obtain ⟨_, _, _, valid⟩ := checked_binding checked
  obtain ⟨launch, started, owns, measured, unique⟩ := PhaseTelemetry.Provider.attached valid origin
  obtain ⟨total, start, a, z, lo, hi, _, lo', hi'⟩ := (cpuWithin_iff verified chain).mp accepted
  exact ⟨launch, first, tail, last, start, started, owns, unique, measured, rfl, mem, chain, total,
    ((chain.cpu_exact n).mp total).2.1, left, right, a, z, by omega, by omega⟩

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
  ∃ used, p.cpuUsec = some used ∧ pair.2.low - pair.1.high ≤ used ∧
    used ≤ pair.2.high - pair.1.low

/-- Every adjacent pair constrains exactly one retained point. This
compares all samples even when the same total admits other histories. -/
public theorem CpuBand.intervals {first tail points last bands}
    (chain : PhaseAccounting.Chain first tail points last)
    (aligned : List.Forall₂ Contains bands (first :: tail))
    (ordered : bands.IsChain Before) :
    List.Forall₂ Bounds (bands.zip bands.tail) points := by
  induction chain generalizing bands with
  | nil =>
    cases aligned with
    | cons _ rest => cases rest; exact .nil
  | @cons first next last tail point points step _ ih =>
    cases aligned with
    | @cons a _ bs _ head rest =>
      cases rest with
      | @cons b _ cs _ second suffix =>
        obtain ⟨prior, later⟩ := List.isChain_cons_cons.mp ordered
        refine .cons ?_ (ih (.cons second suffix) later)
        obtain ⟨_, _, dur, charge⟩ := PhaseAccounting.checked step
        unfold Contains at head second
        unfold Before at prior
        cases x : first.cpuUsec <;> simp [x] at head
        cases y : next.cpuUsec <;> simp [y] at second
        rename_i l r
        have eq := (charge (r - l)).mpr ⟨l, x, by rw [y]; congr; omega⟩
        simp only [Bounds]
        exact ⟨by omega, by omega, _, eq, by omega, by omega⟩

/-- Identify the authorized source bytes and its exact meter contract.
Path-only attachment is insufficient for this stronger audit. -/
public def CpuTrace.Bound (trace : CpuTrace) (seg : Segment) (snap : Snapshot)
    (attachment : Attachment) (meter : SystemdTelemetry.Attachment) (source : ByteArray) : Prop :=
  let target := seg.target
  let config := attachment.config
  attachment.authority.val = target.execution.authority ∧
  config.stat.isSome ∧ meter.epoch.isSome ∧ config.worker = target.worker ∧
  config.workKey = target.workKey ∧ meter.unit = commandUnit target.execution.id ∧
  meter.invocation = target.incarnation ∧ meter.scope = target.scope ∧
  matchesSource snap.marker source ∧ acceptsBinding trace.pin snap.marker config meter

private instance (trace : CpuTrace) (seg : Segment) (snap : Snapshot)
    (attachment : Attachment) (meter : SystemdTelemetry.Attachment) (source : ByteArray) :
    Decidable (trace.Bound seg snap attachment meter source) := by
  unfold CpuTrace.Bound
  dsimp only
  infer_instance

private instance (a b : CpuBand) : Decidable (a.Before b) := by
  unfold CpuBand.Before
  infer_instance

private instance (b : CpuBand) (r : PhaseSampler.Reading) : Decidable (b.Contains r) := by
  unfold CpuBand.Contains
  infer_instance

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

variable {trace : CpuTrace} {attachment : Attachment} {meter : SystemdTelemetry.Attachment}
    {source : ByteArray}

/-- A successful audit preserves the complete chain and the meter
contract. Its measured CPU is the difference of the original absolute
counters, and the same bands constrain each duration and increment. -/
public theorem Segment.audited
    (accepted : seg.auditCpu snap attachment meter source trace = some n) :
    trace.Bound seg snap attachment meter source ∧
    ∃ r first tail last start, seg.verify snap = some (r, first :: tail) ∧
      PhaseAccounting.Chain first tail r.profile.points.toList last ∧
      first.clockUsec = seg.firstUsec ∧ last.clockUsec = seg.lastUsec ∧
      first.cpuUsec = some start ∧ last.cpuUsec = some (start + n) ∧
      (first :: tail).IsChain PhaseAccounting.Advances ∧
      List.Forall₂ CpuBand.Contains trace.bands (first :: tail) ∧
      trace.bands.IsChain CpuBand.Before ∧
      List.Forall₂ CpuBand.Bounds (trace.bands.zip trace.bands.tail) r.profile.points.toList := by
  unfold auditCpu at accepted
  simp only [Option.bind_eq_some_iff, Bind.bind] at accepted
  obtain ⟨_, bound, ⟨r, rs⟩, checked, _, valid, total⟩ := accepted
  simp [guard] at bound valid
  obtain ⟨_, first, tail, last, rfl, _, chain, start, stop⟩ := Segment.verified checked
  obtain ⟨_, ordered, initial, left, right⟩ := (chain.cpu_exact n).mp total
  exact ⟨bound, r, first, tail, last, initial, checked, chain, start, stop, left, right,
    ordered, valid.1, valid.2, CpuBand.intervals chain valid.1 valid.2⟩

/-- The audited result used the three specified file contents, in order.
The indexed snapshot, neighboring observations and continuity of the
underlying meter still require independent authentication. -/
public theorem Segment.reopenedCpu
    (opened : seg.reopenCpu commands snap attachment meter source trace s = .ok (some n) t) :
    ∃ u v,
      IO.FS.readFile (commands / s!"{seg.target.execution.id}.started.json") s =
        .ok snap.marker u ∧
      IO.FS.readFile (attachment.config.directory / s!"{seg.target.execution.id}.json") u =
        .ok snap.recording v ∧
      IO.FS.readFile (commands / s!"{seg.target.execution.id}.meter.json") v =
        .ok trace.pin t ∧
      seg.auditCpu snap attachment meter source trace = some n := by
  have hstep :
      ∃ u v,
        IO.FS.readFile (commands / s!"{seg.target.execution.id}.started.json") s =
          .ok snap.marker u ∧
        IO.FS.readFile (attachment.config.directory / s!"{seg.target.execution.id}.json") u =
          .ok snap.recording v ∧
        IO.FS.readFile (commands / s!"{seg.target.execution.id}.meter.json") v =
          .ok trace.pin t ∧
        seg.auditCpu snap attachment meter source trace = some n := by
    apply Triple.of_ok opened
    unfold reopenCpu
    vcgen
    · subst_vars
      obtain ⟨u, first, second, _⟩ := Segment.reopened (by assumption)
      exact ⟨u, _, first, second, by assumption, by grind⟩
    all_goals contradiction
  exact hstep

/-- Both bounds refer to observations by the indicated provider. Use the
original full reading so CPU and clock cannot come from different samples. -/
public def CpuTrace.Observed (trace : CpuTrace) (incarnation : String)
    (measured : PhaseSampler.Reading → Prop) : Prop :=
  ∀ b ∈ trace.bands, ∀ pair ∈ [(b.beforeUsec, b.low), (b.afterUsec, b.high)],
    ∃ r, measured r ∧ r.incarnation = incarnation ∧
      r.clockUsec = pair.1 ∧ r.cpuUsec = some pair.2

/-- Authenticate both observers independently. They need not initially
identify the same physical launch. The provider must preserve ownership
throughout the epoch, including across gaps between observations. -/
public theorem Segment.audited_launch {Launch : Type} {provider : PhaseTelemetry.Provider Launch}
    (accepted : seg.auditCpu snap attachment meter source trace = some n)
    (verified : seg.verify snap = some (record, rows))
    (recorded : provider.evidence seg.target rows)
    (brackets : trace.Observed seg.target.incarnation fun r =>
      ∃ y, provider.measured y r ∧ provider.owns y seg.target.worker seg.target.scope r.incarnation) :
    ∃ x, provider.started x seg.target.execution seg.target.startedUsec ∧
      provider.owns x seg.target.worker seg.target.scope seg.target.incarnation ∧
      (∀ r ∈ rows, provider.measured x r) ∧
      trace.Observed seg.target.incarnation (provider.measured x) ∧
      List.Forall₂ CpuBand.Bounds (trace.bands.zip trace.bands.tail) record.profile.points.toList := by
  obtain ⟨⟨_, _, check⟩, _⟩ := Segment.verified verified
  obtain ⟨_, _, _, valid⟩ := checked_binding check
  obtain ⟨x, started, owns, measured, unique⟩ := PhaseTelemetry.Provider.attached valid recorded
  obtain ⟨_, _, _, _, _, _, same, _, _, _, _, _, _, _, _, bounded⟩ := Segment.audited accepted
  rw [verified] at same
  cases same
  refine ⟨x, started, owns, measured, ?_, bounded⟩
  intro b mem pair member
  obtain ⟨r, ⟨y, observed, owner⟩, incarnation, values⟩ := brackets b mem pair member
  rw [incarnation] at owner
  exact ⟨r, unique y owner ▸ observed, incarnation, values⟩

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
    let snap ← files rev k
    let (r, _) ← (segment k).verify snap
    return r.profile
  owner

/-- The revision index still has to select the correct text pair. After
rereading every live pair, endpoint correspondence and physical counter
increases suffice for the reading premise of committed conservation. -/
public theorem agrees [DecidableEq Key] {segment : Key → Segment}
    {files : Nat → Key → Option Snapshot} {owner : Nat → Key → Owner}
    {cut : CpuCut Key} {Atom : Type} {scope : Key → Finset Atom} {cost : Atom → Nat}
    (counter : Key → Nat → Option Nat)
    (reads : ∀ k ∈ (history segment files owner).live cut,
      ∃ snap commands recordings s t r rows, files cut.revision k = some snap ∧
        (segment k).reopen commands recordings snap s = .ok (some (r, rows)) t ∧
        ∀ a ∈ rows, a.clockUsec = (segment k).firstUsec ∨ a.clockUsec = (segment k).lastUsec →
          counter k a.clockUsec = a.cpuUsec)
    (physical : ∀ k ∈ (history segment files owner).live cut,
      EvaluationCost.cpuDelta (counter k) (segment k).firstUsec (segment k).lastUsec =
        some (∑ a ∈ scope k, cost a)) :
    Agrees ((history segment files owner).live cut) scope
      ((history segment files owner).meter cut) cost := by
  apply CpuHistory.agrees_of_endpoints _ (fun k => (segment k).firstUsec)
    (fun k => (segment k).lastUsec) counter _ physical
  intro k live p present
  obtain ⟨snap, commands, recordings, s, t, r, rows, file, opened, matchesMeter⟩ := reads k live
  obtain ⟨_, _, _, verified⟩ := Segment.reopened opened
  obtain ⟨_, a, tail, b, rfl, last, chain, firstTime, lastTime⟩ := Segment.verified verified
  simp [history, file, verified] at present
  subst p
  refine ⟨a, tail, b, chain, firstTime, lastTime, ?_, ?_⟩
  · rw [← firstTime]
    exact matchesMeter a (by simp) (.inl firstTime)
  · rw [← lastTime]
    exact matchesMeter b last (.inr lastTime)

end

end Hydra.Evaluator.ManagedIets.Telemetry
