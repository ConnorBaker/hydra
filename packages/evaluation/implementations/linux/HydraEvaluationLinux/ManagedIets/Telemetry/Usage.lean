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
