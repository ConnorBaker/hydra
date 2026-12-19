module

public import HydraSystemLaws.Placement.Planning.RecordingFile.Trace
public import HydraSystemLaws.Placement.RecordingForecast.RetainedCpu
import all HydraSystemLaws.Placement.Planning.RecordingFile.Trace

/-! Replay a changed file comparison on its original recordings,
held inputs and clocks. No second file read. -/

namespace Hydra.Controller.Planning.RecordingFile

open Hydra.Scheduler Hydra.Scheduler.RecordingForecast Hydra.Completion Lean
open Hydra.Usage.PhaseRecording

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Each successful replay on these exact inputs locates the measured
rates in the snapshot passed to the planner. This concerns one alternative
at a time, whether the planner chose it or not. -/
public def RetainedRates (cfg : Config) (rows : Array Recording) (now : Nat)
    (mode : Coverage) (hard : Snapshot) (inc : Snapshot.Plan) (acquired : Nat)
    (input : Snapshot) : Prop :=
  ∀ request alternative r,
    retainedCpu? cfg rows now mode hard inc acquired request alternative = some r →
    r.projection = input ∧ r.offer.selection.select rows cfg.cutMs = .ok r.recording ∧
    ∃ job ∈ input.requests, job.id = request ∧ r.alternative ∈ job.alternatives ∧
      r.alternative.id = alternative ∧
    ∃ scope used, ∃ rate : Nat → Nat,
      r.recording.profile.scope = some scope ∧
      r.recording.profile.cpuFor scope .elapsed r.offer.selection.execution r.offer.selection.kind
        r.offer.selection.worker r.offer.selection.workKey = some used ∧
      (∀ i < cfg.grid.slots, ∃ j, hard.resources.size ≤ j ∧ ∃ h : j < input.resources.size,
        input.resources[j].name = PhaseTelemetry.name r.alternative.machine .cpuMilli i ∧
        r.alternative.charges[j]? = some (rate i)) ∧
      used * 1000 ≤ ∑ i ∈ Finset.range cfg.grid.slots, rate i * cfg.grid.slotUsec

private theorem retained {cfg : Config} {rows : Array Recording} {now acquired : Nat}
    {hard input : Snapshot} {inc : Snapshot.Plan} {feed : Report}
    {comparison : PhaseAdvice.Comparison}
    (projected : project cfg rows now = .ok feed)
    (prepared : PhaseAdvice.prepare hard inc (feed.report.forecast hard.id (some acquired)) =
      .ok comparison)
    (sent : comparison.projection = some input) (mode : Coverage) :
    RetainedRates cfg rows now mode hard inc acquired input := by
  intro request alternative r ok
  obtain ⟨_, _, job, generated, _, ready, out, mem, jobId, listed, altId, dims,
    _, _, _, worker, _, selected, _, dest, _⟩ := retainedCpu_source ok
  cases Except.ok.inj (generated.symm.trans projected)
  cases Except.ok.inj (ready.symm.trans prepared)
  cases Option.some.inj (out.symm.trans sent)
  obtain ⟨scope, used, rate, actual, cpu, cells, bound⟩ := retainedCpu_bound ok
  refine ⟨rfl, selected, job, mem, jobId, listed, altId, scope, used, rate, actual, cpu, ?_, bound⟩
  intro i hi
  obtain ⟨j, after, valid, name, charge⟩ := RetainedCpu.rate_index (cells i hi).1
  exact ⟨j, dims ▸ after, valid, by rw [name, dest, worker], charge⟩

/-- Recover the actual comparison call. On the fixed-grid branch the
recording read sequence ends at the wall timestamp used for projection.
The decision clock supplies acquisition separately, before the two checks
around the planner. With meters, acquisition instead supplies both the
grid origin and projection time. No success of the diagnostic is assumed or implied. -/
public theorem changed_rates {offers : Offers UInt64 UInt64 String} {inc : Snapshot.Plan}
    {advice : PhaseAdvice.Advice offers.snapshot inc} {clock : IO Nat}
    {file : System.FilePath} {lineage : Option LedgerLineage} {pool : String}
    {planner : Snapshot → IO (Except String Snapshot.Plan)} {s t : Token}
    (run : refine clock file lineage pool planner offers inc s = .ok advice t)
    (changed : advice.result.1 ≠ inc) :
    ∃ authority text raw obj mode u v feed acquired w comparison input before plan after x y z,
      lineage = some authority ∧ authority.verify s = .ok () u ∧
      IO.FS.readFile file u = .ok text v ∧ Json.parse text = .ok raw ∧ raw.getObj? = .ok obj ∧
      Coverage.parse raw = .ok mode ∧ Generated clock raw feed acquired v w ∧
      feed.checkCoverage (mode.getD .common) = .ok () ∧
      feed.report.forecastGuard.accepts offers.snapshot.id acquired = true ∧
      PhaseAdvice.prepare offers.snapshot inc
        (feed.report.forecast offers.snapshot.id (some acquired)) = .ok comparison ∧
      comparison.projection = some input ∧
      clock w = .ok before x ∧ acquired ≤ before ∧
      feed.report.forecastGuard.accepts offers.snapshot.id before = true ∧
      planner input x = .ok (.ok plan) y ∧ input.validate plan = .ok () ∧
      authority.verify y = .ok () z ∧ clock z = .ok after t ∧ before ≤ after ∧
      feed.report.forecastGuard.accepts offers.snapshot.id after = true ∧
      advice.result.1 = PhaseAdvice.finish comparison (some plan) ∧
      if obj.contains "baseline" then
        acquired = feed.cutMs ∧
        ∃ (paths : Array System.FilePath) (policies : Array Baseline.FilePolicy)
            (cfg : Config) (rows : Array Recording) (pairs : Array Baseline.Pair) (a b : Token),
          MeteredGrid raw paths policies pairs acquired cfg ∧
          Reads paths.toList v rows.toList a ∧
          Reads (policies.toList.map (·.sample)) a pairs.toList b ∧
          clock b = .ok acquired w ∧ project cfg rows acquired = .ok feed ∧
          RetainedRates cfg rows acquired (mode.getD .common) offers.snapshot inc acquired input
      else
        ∃ (cfg : Config) (rows : Array Recording) (a : Token) (now : Std.Time.Timestamp) (b : Token),
          fromJson? raw = .ok cfg ∧ Reads cfg.recordings.toList v rows.toList a ∧
          Std.Time.Timestamp.now a = .ok now b ∧
          project cfg rows now.toMillisecondsSinceUnixEpoch.val.toNat = .ok feed ∧
          clock b = .ok acquired w ∧ feed.cutMs = cfg.cutMs ∧
          RetainedRates cfg rows now.toMillisecondsSinceUnixEpoch.val.toNat
            (mode.getD .common) offers.snapshot inc acquired input := by
  obtain ⟨authority, text, raw, mode, _, u, v, feed, acquired, w, auth, verify, fileRead,
    parse, coverage, _, _, _, _, _, _, _, generated, used, complete, compared⟩ :=
    changed_manifest run changed
  obtain ⟨_, _, _, fresh, comparison, input, before, plan, after, x, y, z, prepared, sent,
    start, ordered, ready, called, valid, checked, stop, later, current, result⟩ :=
    Measured.changed_trace compared changed
  obtain ⟨obj, source, reads⟩ := generated.reads used
  have covered : feed.checkCoverage (mode.getD .common) = .ok () := by
    refine (feed.checkCoverage_iff _).mpr ⟨used, fun h => complete ?_⟩
    cases mode with
    | none => cases h
    | some _ => exact congrArg some h
  refine ⟨authority, text, raw, obj, mode, u, v, feed, acquired, w, comparison, input, before,
    plan, after, x, y, z, auth, verify, fileRead, parse, source, coverage, generated, covered, fresh,
    prepared, sent, start, ordered, ready, called, valid, checked, stop, later, current, result, ?_⟩
  split at reads <;> rename_i route
  · rw [ite_eq_left route]
    obtain ⟨other, parsed, call⟩ := generated
    cases Except.ok.inj (source.symm.trans parsed)
    rw [ite_eq_left route] at call
    obtain ⟨done, rfl⟩ := call
    obtain ⟨paths, policies, cfg, rows, pairs, a, b, grid, history, meters, timed, projected, _⟩ :=
      metered_grid done used
    exact ⟨rfl, paths, policies, cfg, rows, pairs, a, b, grid, history, meters, timed, projected,
      retained projected prepared sent _⟩
  · rw [ite_eq_right route]
    obtain ⟨cfg, rows, a, now, b, decoded, read, wall, projected, timed, cut, _⟩ := reads
    exact ⟨cfg, rows, a, now, b, decoded, read, wall, projected, timed, cut,
      retained projected prepared sent _⟩

private theorem Reads.split {paths : List System.FilePath} {rows : List Recording}
    {s t : Token} {r : Recording} (read : Reads paths s rows t) (mem : r ∈ rows) :
    ∃ prior path rest before after u text v,
      paths = prior ++ path :: rest ∧ rows = before ++ r :: after ∧
      Reads prior s before u ∧ IO.FS.readFile path u = .ok text v ∧
      (Json.parse text >>= fromJson?) = .ok r ∧ Reads rest v after t := by
  induction read with
  | nil => cases mem
  | @cons path paths text row rows s u t got decode tail ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨[], path, paths, [], rows, s, text, u, rfl, rfl, .nil _, got, decode, tail⟩
    obtain ⟨ps, p, qs, xs, ys, a, contents, b, rfl, rfl, prefixRead, middle, ok, suffixRead⟩ :=
      ih later
    exact ⟨path :: ps, p, qs, row :: xs, ys, a, contents, b, rfl, rfl,
      .cons got decode prefixRead, middle, ok, suffixRead⟩

open Hydra.Usage.PhaseAccounting Hydra.Usage.PhaseSampler Hydra.Usage.PhaseProfile

/-- Locate a replayed alternative in the original read sequence. The
file alone cannot recover the readings or authenticate the incarnation. -/
public theorem RetainedRates.reading_bound {cfg : Config} {rows : Array Recording}
    {now acquired : Nat} {mode : Coverage} {hard input : Snapshot} {inc : Snapshot.Plan}
    {paths : List System.FilePath} {s t : Token} {request alternative : String} {r : RetainedCpu}
    (rates : RetainedRates cfg rows now mode hard inc acquired input)
    (read : Reads paths s rows.toList t)
    (ok : retainedCpu? cfg rows now mode hard inc acquired request alternative = some r) :
    ∃ prior path rest before after u text v,
      paths = prior ++ path :: rest ∧ rows.toList = before ++ r.recording :: after ∧
      Reads prior s before u ∧ IO.FS.readFile path u = .ok text v ∧
      (Json.parse text >>= fromJson?) = .ok r.recording ∧ Reads rest v after t ∧
      rows.filter (·.profile.citation == r.offer.selection.profile) = #[r.recording] ∧
      r.recording.profile.citation.recordedAtMs ≤ cfg.cutMs ∧
      cfg.cutMs ≤ r.recording.profile.citation.recordedAtMs + r.offer.selection.maxAgeMs ∧
      r.projection = input ∧
      ∀ (first last : Reading) (tail : List Reading),
        first.incarnation = r.recording.profile.citation.build →
        Chain first tail r.recording.profile.points.toList last →
        first.incarnation = r.offer.selection.profile.build ∧
        first.clockUsec + cfg.grid.slots * cfg.grid.slotUsec = last.clockUsec ∧
        (first :: tail).IsChain Advances ∧
        ∃ start used, first.cpuUsec = some start ∧ last.cpuUsec = some (start + used) ∧
          ∃ rate : Nat → Nat,
            (∀ i < cfg.grid.slots, ∃ j, hard.resources.size ≤ j ∧ ∃ h : j < input.resources.size,
              input.resources[j].name = PhaseTelemetry.name r.alternative.machine .cpuMilli i ∧
              r.alternative.charges[j]? = some (rate i)) ∧
            used * 1000 ≤ ∑ i ∈ Finset.range cfg.grid.slots, rate i * cfg.grid.slotUsec := by
  obtain ⟨same, selected, _, _, _, _, _, scope, used, rate, _, cpu, cells, bound⟩ :=
    rates request alternative r ok
  obtain ⟨unique, checked⟩ := select_ok_iff.mp selected
  obtain ⟨_, citation, _, _, _, _, _, lower, upper⟩ := (Selection.check_ok_iff ..).mp checked
  have mem : r.recording ∈ rows.toList := by
    rw [Array.mem_toList_iff]
    exact (Array.mem_filter.mp (show r.recording ∈ rows.filter
      (·.profile.citation == r.offer.selection.profile) by rw [unique]; simp)).1
  obtain ⟨ps, p, qs, xs, ys, u, text, v, pathsEq, rowsEq, prior, got, decoded, rest⟩ :=
    read.split mem
  refine ⟨ps, p, qs, xs, ys, u, text, v, pathsEq, rowsEq, prior, got, decoded, rest,
    unique, lower, upper, same, ?_⟩
  intro first last tail identity chain
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, span⟩ :=
    retainedCpu_source ok
  obtain ⟨_, _, _, _, _, _, _, _, advances, start, lo, hi⟩ :=
    (RetainedProfile.cpuFor_eq_some_iff _ _ _ _ _ _ _ chain used).mp cpu
  exact ⟨by rw [identity, citation], by rw [← span]; exact chain.elapsed,
    advances, start, used, lo, hi, rate, cells, bound⟩

end Hydra.Controller.Planning.RecordingFile
