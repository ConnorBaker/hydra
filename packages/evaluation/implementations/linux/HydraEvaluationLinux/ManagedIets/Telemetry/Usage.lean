module

public import HydraEvaluationLinux.ManagedIets.Telemetry
public import HydraMetering.UsageEndpoints
import all HydraEvaluationLinux.ManagedIets.Telemetry
import all HydraMetering.UsageEndpoints
import all HydraMetering.UsageCommit
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! A managed observation consists of two separately published files.
Pin the exact text of both for each immutable revision. The caller supplies
the protected revision index and owner assignments. -/

namespace Hydra.Evaluator.ManagedIets.Telemetry

open Lean Hydra.Usage Hydra.UsageWindow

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
  erw [Hydra.EST.bind_of_ok _ read]
  simp only [crossed, Bool.false_eq_true, ↓reduceIte]
  rfl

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
  unfold reopen at ok
  split at ok <;> try cases ok
  obtain ⟨wire, u, read, rest⟩ := Hydra.EST.bind_ok.mp ok
  obtain ⟨text, v, saved, result⟩ := Hydra.EST.bind_ok.mp rest
  split at result
  · rename_i same
    obtain ⟨rfl, rfl⟩ := same
    obtain ⟨checked, rfl⟩ := EST.Out.ok.inj result
    exact ⟨_, read, saved, checked⟩
  · cases result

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

end Hydra.Evaluator.ManagedIets.Telemetry
