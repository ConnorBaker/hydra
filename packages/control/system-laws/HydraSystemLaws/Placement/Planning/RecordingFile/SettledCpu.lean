module

public import HydraSystemLaws.Placement.Planning.RecordingFile.Trace
public import HydraSystemLaws.Placement.RecordingForecast.Selection
public import HydraSystemLaws.Placement.Pause
public import HydraMeteringLaws.UsageEndpoints
public import HydraFoundationProof.WP
import all HydraSystemLaws.Placement.Planning.RecordingFile.Trace
import all HydraSystemLaws.Placement.RecordingForecast.Rate
import all HydraPlanning.Planning.Baseline
import all HydraPlanning.Planning.Baseline.Json
import all HydraPlanningFiles.RecordingForecast
import all HydraPlanning.PhaseAdvice
import all HydraPlanning.PhaseTelemetry.Advice
import all HydraPlanning.HeldLoad
import all HydraMeteringLaws.UsageEndpoints
import HydraMeteringLaws.EvaluationCost
import Mathlib.Algebra.BigOperators.Ring.List

/-! Replay a changed file comparison on its original recordings, held inputs,
and settled CPU observations without a second file read. -/

namespace Hydra.Scheduler.RecordingForecast

open Hydra.Usage.PhaseRecording (Recording)

private theorem projected {cfg : Config} {rows : Array Recording} {now : Nat} {feed : Report}
    (ok : project cfg rows now = .ok feed) :
    ∀ res ∈ feed.report.resources, ∃ series ∈ cfg.grid.series, ∃ i < series.held.size,
      res.name = PhaseTelemetry.name series.worker series.metric i ∧
      res.limit = series.limit ∧ series.held[i]? = some (some res.held) := by
  unfold project at ok
  obtain ⟨_, _, loop⟩ := bind_ok ok; obtain ⟨_, _, finish⟩ := bind_ok loop
  obtain ⟨base, built, final⟩ := bind_ok finish
  let valid := fun (res : Snapshot.Resource) =>
    ∃ series ∈ cfg.grid.series, ∃ i < series.held.size,
      res.name = PhaseTelemetry.name series.worker series.metric i ∧
      res.limit = series.limit ∧ series.held[i]? = some (some res.held)
  have kept : ∀ res ∈ base.2, valid res := by
    refine loop_inv (fun _ z => ∀ res ∈ z.2, valid res) (by simp) ?_ built
    rintro ⟨col, i⟩ mem a b past step old; dsimp only at step
    split at step
    · split at step <;> cases step; rename_i held known; intro res got
      rcases Array.mem_push.mp got with prev | rfl; · exact old _ prev
      have idx := Array.mem_zipIdx mem; simp only [Nat.zero_add, Nat.sub_zero] at idx
      have member := Array.getElem_mem idx.2.1; rw [← idx.2.2] at member
      obtain ⟨series, present, hit⟩ := Array.mem_flatMap.mp member
      obtain ⟨slot, bound, rfl⟩ := Array.mem_mapIdx.mp hit
      exact ⟨_, present, slot, bound, rfl, rfl, by rw [Array.getElem?_eq_getElem bound]; exact congrArg some known⟩
    · cases step; exact old
  dsimp only at final; split at final
  · cases final; exact kept
  · obtain ⟨_, _, ret⟩ := bind_ok final; cases ret; exact kept

private theorem suffix {hard input : Snapshot} {inc : Snapshot.Plan} {feed : Report}
    {comparison : PhaseAdvice.Comparison} {acquired : Nat}
    (prepared : PhaseAdvice.prepare hard inc (feed.report.forecast hard.id (some acquired)) =
      .ok comparison)
    (sent : comparison.projection = some input) :
    input.resources = hard.resources ++ feed.report.resources := by
  unfold PhaseAdvice.prepare at prepared
  split at prepared <;> cases prepared
  simp only [PhaseTelemetry.Report.forecast] at sent
  split at sent <;> simp [PhaseAdvice.project, Option.bind_eq_some_iff] at sent
  grind

end Hydra.Scheduler.RecordingForecast

namespace Hydra.Controller.Planning.RecordingFile

open Hydra.Scheduler Hydra.Scheduler.RecordingForecast Hydra.Completion Lean Hydra.WP
open Hydra.Usage.PhaseRecording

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
  refine ⟨rfl, selected, job, mem, jobId, listed, altId, scope, used, rate, actual, cpu, fun i hi => ?_, bound⟩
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
    {planner : Snapshot → IO (Except String Snapshot.Plan)} {s t : World}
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
            (cfg : Config) (rows : Array Recording) (pairs : Array Baseline.Pair) (a b : World),
          MeteredGrid raw paths policies pairs acquired cfg ∧
          Reads paths.toList v rows.toList a ∧
          Reads (policies.toList.map (·.sample)) a pairs.toList b ∧
          clock b = .ok acquired w ∧ project cfg rows acquired = .ok feed ∧
          RetainedRates cfg rows acquired (mode.getD .common) offers.snapshot inc acquired input
      else
        ∃ (cfg : Config) (rows : Array Recording) (a : World) (now : Std.Time.Timestamp) (b : World),
          fromJson? raw = .ok cfg ∧ Reads cfg.recordings.toList v rows.toList a ∧
          Std.Time.Timestamp.now a = .ok now b ∧
          project cfg rows now.toMillisecondsSinceUnixEpoch.val.toNat = .ok feed ∧
          clock b = .ok acquired w ∧ feed.cutMs = cfg.cutMs ∧
          RetainedRates cfg rows now.toMillisecondsSinceUnixEpoch.val.toNat
            (mode.getD .common) offers.snapshot inc acquired input := by
  obtain ⟨authority, text, raw, mode, _, u, v, feed, acquired, w, auth, verify, fileRead,
    parse, coverage, _, _, _, _, _, _, _, generated, used, complete, compared⟩ := changed_manifest run changed
  obtain ⟨_, _, _, fresh, comparison, input, before, plan, after, x, y, z, prepared, sent,
    start, ordered, ready, called, valid, checked, stop, later, current, result⟩ := Measured.changed_trace compared changed
  obtain ⟨obj, source, reads⟩ := generated.reads used
  have covered : feed.checkCoverage (mode.getD .common) = .ok () :=
    (feed.checkCoverage_iff _).mpr ⟨used, fun h => complete (by cases mode <;> simp_all)⟩
  refine ⟨authority, text, raw, obj, mode, u, v, feed, acquired, w, comparison, input, before,
    plan, after, x, y, z, auth, verify, fileRead, parse, source, coverage, generated, covered, fresh,
    prepared, sent, start, ordered, ready, called, valid, checked, stop, later, current, result, ?_⟩
  split at reads <;> rename_i route
  · rw [ite_eq_left route]; obtain ⟨other, parsed, call⟩ := generated
    cases Except.ok.inj (source.symm.trans parsed); rw [ite_eq_left route] at call
    obtain ⟨done, rfl⟩ := call
    obtain ⟨paths, policies, cfg, rows, pairs, a, b, grid, history, meters, timed, projected, _⟩ := metered_grid done used
    exact ⟨rfl, paths, policies, cfg, rows, pairs, a, b, grid, history, meters, timed, projected, retained projected prepared sent _⟩
  · rw [ite_eq_right route]
    obtain ⟨cfg, rows, a, now, b, decoded, read, wall, projected, timed, cut, _⟩ := reads
    exact ⟨cfg, rows, a, now, b, decoded, read, wall, projected, timed, cut, retained projected prepared sent _⟩

private theorem Reads.split {paths : List System.FilePath} {rows : List Recording}
    {s t : World} {r : Recording} (read : Reads paths s rows t) (mem : r ∈ rows) :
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

section
open Hydra.Usage.PhaseAccounting Hydra.Usage.PhaseSampler Hydra.Usage.PhaseProfile

/-- Locate a replayed alternative in the original read sequence. The
file alone cannot recover the readings or authenticate the incarnation. -/
public theorem RetainedRates.reading_bound {cfg : Config} {rows : Array Recording}
    {now acquired : Nat} {mode : Coverage} {hard input : Snapshot} {inc : Snapshot.Plan}
    {paths : List System.FilePath} {s t : World} {request alternative : String} {r : RetainedCpu}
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
  obtain ⟨ps, p, qs, xs, ys, u, text, v, pathsEq, rowsEq, prior, got, decoded, rest⟩ := read.split mem
  refine ⟨ps, p, qs, xs, ys, u, text, v, pathsEq, rowsEq, prior, got, decoded, rest,
    unique, lower, upper, same, fun first last tail identity chain => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, span⟩ := retainedCpu_source ok
  obtain ⟨_, _, _, _, _, _, _, _, advances, start, lo, hi⟩ :=
    (RetainedProfile.cpuFor_eq_some_iff _ _ _ _ _ _ _ chain used).mp cpu
  exact ⟨by rw [identity, citation], by rw [← span]; exact chain.elapsed,
    advances, start, used, lo, hi, rate, cells, bound⟩

end

/-- Check the worker, metric and slot interpretation of a single resource
name on this grid. No injectivity assumption on the general JSON codec. -/
public def identifiesCpu (cfg : Config) (worker : String) (slot : Nat) : Bool :=
  cfg.grid.series.all fun series => (Array.range series.held.size).all fun i =>
    decide (PhaseTelemetry.name series.worker series.metric i = PhaseTelemetry.name worker .cpuMilli slot →
      series.worker = worker ∧ series.metric = .cpuMilli ∧ i = slot)

private theorem related {ps : List (Baseline.FilePolicy × Baseline.Pair)} {bs : List HeldLoad.Binding}
    {b : HeldLoad.Binding} {cut : Nat}
    (bindings : List.Forall₂ (fun px q => Baseline.bindAt cut px.1.toPolicy px.2 = some q) ps bs)
    (mem : b ∈ bs) :
    ∃ p ∈ ps, Baseline.bindAt cut p.1.toPolicy p.2 = some b := by
  induction bindings with
  | nil => cases mem
  | cons matchHead _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_, List.mem_cons_self, matchHead⟩
    · obtain ⟨pair, inside, aligned⟩ := ih rest; exact ⟨pair, List.mem_cons_of_mem _ inside, aligned⟩

private theorem pair_read {policies : List Baseline.FilePolicy} {pairs : List Baseline.Pair}
    {s t : World} {policy : Baseline.FilePolicy} {pair : Baseline.Pair}
    (files : Reads (policies.map (·.sample)) s pairs t)
    (present : (policy, pair) ∈ policies.zip pairs) :
    pair ∈ pairs ∧ ∃ prior rest before after u text v,
      policies = prior ++ policy :: rest ∧ pairs = before ++ pair :: after ∧
      Reads (prior.map (·.sample)) s before u ∧ IO.FS.readFile policy.sample u = .ok text v ∧
      (Json.parse text >>= fromJson?) = .ok pair ∧ Reads (rest.map (·.sample)) v after t := by
  induction policies generalizing s pairs with
  | nil => simp at present
  | cons p ps ih =>
    cases pairs with
    | nil => simp at present
    | cons q qs =>
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at present
      cases files with
      | cons got decode tail =>
        rcases present with ⟨rfl, rfl⟩ | later
        · exact ⟨List.mem_cons_self, [], ps, [], qs, _, _, _, rfl, rfl, .nil _, got, decode, tail⟩
        · obtain ⟨mem, xs, ys, as, bs, u, text, v, rfl, rfl, pre, read, ok, post⟩ := ih tail later
          exact ⟨List.mem_cons_of_mem _ mem, p :: xs, ys, q :: as, bs, u, text, v, rfl, rfl,
            .cons got decode pre, read, ok, post⟩

/-- A competing-load prediction at one CPU cell. The sample comes from
the file named by its own binding and the delay consumes both budgets. -/
public def HeldInput (policies : Array Baseline.FilePolicy) (pairs : Array Baseline.Pair)
    (s t : World) (worker : String) (cut slot width : Nat) (res : Snapshot.Resource)
    (elapsed delta : Nat) : Prop :=
  (∀ n, res.held ≤ n ↔ delta * 1000 ≤ n * elapsed) ∧
  ∃ policy pair prior rest before after u text v start,
    policies.toList = prior ++ policy :: rest ∧ pairs.toList = before ++ pair :: after ∧
    Reads (prior.map (·.sample)) s before u ∧ IO.FS.readFile policy.sample u = .ok text v ∧
    (Json.parse text >>= fromJson?) = .ok pair ∧ Reads (rest.map (·.sample)) v after t ∧
    pair.meter = policy.expected ∧ pair.meter.worker = worker ∧
    pair.first.incarnation = pair.meter.incarnation ∧ pair.last.incarnation = pair.meter.incarnation ∧
    pair.first.clockUsec < pair.last.clockUsec ∧ pair.lastAtMs ≤ cut ∧
    pair.last.clockUsec - pair.first.clockUsec + (cut - pair.lastAtMs) * 1000 ≤ policy.maxAgeUsec ∧
    (cut - pair.lastAtMs) * 1000 + (slot + 1) * width ≤ policy.persistUsec ∧
    pair.first.cpuUsec = some start ∧ pair.last.cpuUsec = some (start + delta) ∧
    elapsed = pair.last.clockUsec - pair.first.clockUsec

section PairedCpu
variable {raw : Json} {paths : Array System.FilePath} {policies : Array Baseline.FilePolicy}
  {pairs : Array Baseline.Pair} {cut slot : Nat} {cfg : Config} {s t : World}
  {worker : String} {res : Snapshot.Resource} {rows : Array Recording}

private theorem cell {load : HeldLoad.Config} {samples : Array HeldLoad.Sample} {budget : HeldLoad.Budget}
    (time : load.plan.cutMs = cut) (origin : load.plan.originMs = cut)
    (bindings : List.Forall₂ (fun px b => Baseline.bindAt cut px.1.toPolicy px.2 = some b)
      (policies.toList.zip pairs.toList) load.plan.bindings.toList)
    (observed : samples.toList = pairs.toList.map (fun p => ⟨p.meter, p.first, p.last⟩))
    (files : Reads (policies.toList.map (·.sample)) s pairs.toList t)
    (cpu : budget.metric = .cpuMilli)
    (known : (HeldLoad.held load samples budget)[slot]? = some (some res.held)) :
    ∃ elapsed delta, HeldInput policies pairs s t budget.worker cut slot load.slotUsec res elapsed delta := by
  obtain ⟨b, sample, expect, unique, _⟩ := HeldLoad.cell_measurement known
  have hit : b ∈ load.plan.bindings.filter (·.expected.worker == budget.worker) := by rw [expect]; simp
  obtain ⟨⟨policy, pair⟩, member, matchPair⟩ := related bindings
    (Array.mem_toList_iff.mpr (Array.mem_filter.mp hit).1)
  obtain ⟨present, ps, qs, xs, ys, u, text, v, eqp, eqs, pre, read, parsed, post⟩ := pair_read files member
  change Baseline.bindAt cut policy.toPolicy pair = some b at matchPair
  have ⟨meter, worker⟩ : pair.meter = policy.expected ∧ pair.meter.worker = budget.worker := by
    unfold Baseline.bindAt at matchPair; split at matchPair <;> cases matchPair
    have ⟨same, _⟩ : pair.meter = policy.toPolicy.expected ∧ pair.lastAtMs ≤ cut := by assumption
    exact ⟨same, same.symm ▸ beq_iff_eq.mp (Array.mem_filter.mp hit).2⟩
  have inSamples : (⟨pair.meter, pair.first, pair.last⟩ : HeldLoad.Sample) ∈ samples := by
    rw [← Array.mem_toList_iff, observed]; exact List.mem_map.mpr ⟨pair, present, rfl⟩
  have selected : (⟨pair.meter, pair.first, pair.last⟩ : HeldLoad.Sample) ∈
      samples.filter (·.meter.worker == budget.worker) := Array.mem_filter.mpr ⟨inSamples, beq_iff_eq.mpr worker⟩
  rw [unique] at selected
  have eq : sample = ⟨pair.meter, pair.first, pair.last⟩ := by symm; simpa using selected
  subst sample
  obtain ⟨_, same, first, last, _, _, _, ordered, _, _, _, age, horizon, start, delta, a, z, least⟩ :=
    (HeldLoad.cpu_cell_iff cpu expect unique).mp known
  simp only [origin, time, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at horizon
  obtain ⟨_, before, fresh, persist⟩ :=
    (Baseline.bindAt_window_iff cut ((slot + 1) * load.slotUsec) policy.toPolicy pair ordered).mp
      ⟨b, matchPair, age, horizon⟩
  exact ⟨pair.last.clockUsec - pair.first.clockUsec, delta, least, policy, pair, ps, qs, xs, ys,
    u, text, v, start, eqp, eqs, pre, read, parsed, post, meter, worker,
    first.trans (congrArg _ same.symm), last.trans (congrArg _ same.symm), ordered, before, fresh, persist, a, z, rfl⟩

private theorem held_at {feed : Report}
    (grid : MeteredGrid raw paths policies pairs cut cfg)
    (files : Reads (policies.toList.map (·.sample)) s pairs.toList t)
    (ok : project cfg rows cut = .ok feed)
    (mem : res ∈ feed.report.resources)
    (name : res.name = PhaseTelemetry.name worker .cpuMilli slot)
    (checked : identifiesCpu cfg worker slot) :
    (∃ load, MeteredPlan raw load ∧ ∃ budget ∈ load.budgets,
      budget.worker = worker ∧ budget.metric = .cpuMilli ∧ budget.limit = res.limit) ∧
    ∃ elapsed delta, HeldInput policies pairs s t worker cut slot cfg.grid.slotUsec res elapsed delta := by
  obtain ⟨series, present, i, hi, title, bound, known⟩ := RecordingForecast.projected ok res mem
  have coords : series.worker = worker ∧ series.metric = .cpuMilli ∧ i = slot := by
    obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp present
    simp only [identifiesCpu, Array.all_eq_true, decide_eq_true_eq] at checked
    simp only [Array.size_range, Array.getElem_range] at checked
    exact checked k hk i hi (title.symm.trans name)
  obtain ⟨machine, cpu, index⟩ := coords; subst worker slot
  obtain ⟨load, samples, time, origin, bindings, observed, rfl, plan⟩ := grid.derived
  simp only [HeldLoad.grid] at present; obtain ⟨budget, listed, rfl⟩ := Array.mem_map.mp present
  exact ⟨⟨load, plan, budget, listed, rfl, cpu, bound.symm⟩, cell time origin bindings observed files cpu known⟩

/-- Replaying this candidate at the acquisition cut identifies both
charges at the same resource index of the actual comparison. The held
charge uses the live pair. The proposal uses the selected past recording. -/
public theorem RetainedRates.paired {mode : Coverage} {hard input : Snapshot} {inc : Snapshot.Plan}
    {request alternative : String} {r : RetainedCpu}
    (grid : MeteredGrid raw paths policies pairs cut cfg)
    (files : Reads (policies.toList.map (·.sample)) s pairs.toList t)
    (rates : RetainedRates cfg rows cut mode hard inc cut input)
    (ok : retainedCpu? cfg rows cut mode hard inc cut request alternative = some r) :
    r.projection = input ∧
    (∃ job ∈ input.requests, job.id = request ∧ r.alternative ∈ job.alternatives ∧
      r.alternative.id = alternative) ∧
    ∃ scope used, ∃ rate : Nat → Nat,
      r.recording.profile.scope = some scope ∧
      r.recording.profile.cpuFor scope .elapsed r.offer.selection.execution r.offer.selection.kind
        r.offer.selection.worker r.offer.selection.workKey = some used ∧
      used * 1000 ≤ ∑ i ∈ Finset.range cfg.grid.slots, rate i * cfg.grid.slotUsec ∧
      ∀ i < cfg.grid.slots, identifiesCpu cfg r.alternative.machine i →
        ∃ j, hard.resources.size ≤ j ∧ ∃ h : j < input.resources.size,
          input.resources[j].name = PhaseTelemetry.name r.alternative.machine .cpuMilli i ∧
          r.alternative.charges[j]? = some (rate i) ∧
          (∃ load, MeteredPlan raw load ∧ ∃ budget ∈ load.budgets,
            budget.worker = r.alternative.machine ∧ budget.metric = .cpuMilli ∧
            budget.limit = input.resources[j].limit) ∧
          ∃ elapsed delta, HeldInput policies pairs s t r.alternative.machine cut i
            cfg.grid.slotUsec input.resources[j] elapsed delta := by
  obtain ⟨same, _, job, listed, requestId, present, altId, scope, used, rate, source, cpu, cells, bound⟩ :=
    rates request alternative r ok
  obtain ⟨feed, _, _, generated, _, prepared, projection, _⟩ := retainedCpu_source ok
  have layout := suffix prepared (projection.trans (congrArg some same))
  refine ⟨same, ⟨job, listed, requestId, present, altId⟩, scope, used, rate, source, cpu, bound,
    fun i hi checked => ?_⟩
  obtain ⟨j, after, valid, name, value⟩ := cells i hi
  have mem : input.resources[j] ∈ feed.report.resources := Array.mem_iff_getElem?.mpr ⟨j - hard.resources.size,
    (Array.getElem?_append_right after).symm.trans
      ((congrArg (fun rs : Array Snapshot.Resource => rs[j]?) layout.symm).trans (Array.getElem?_eq_getElem valid))⟩
  exact ⟨j, after, valid, name, value, held_at grid files generated mem name checked⟩

open Hydra.EvaluationCost (cpuTotal cpuTotal_union_add_inter)

/-- Count the held interval once, at its actual duration. Given the
physical increments represented by each measurement, the excess in the
sum of the two measurements is exactly the CPU in their intersection.
The integrated rates bound the sum including this excess. -/
public theorem HeldInput.overlap {elapsed delta width used slots : Nat}
    {Atom : Type} [DecidableEq Atom] (cost : Atom → Nat) (past live : Finset Atom)
    (held : HeldInput policies pairs s t worker cut slot width res elapsed delta)
    (rate : Nat → Nat) (bound : used * 1000 ≤ ∑ i ∈ Finset.range slots, rate i * width)
    (recording : cpuTotal cost past = used) (meter : cpuTotal cost live = delta) :
    (cpuTotal cost (past ∪ live) = used + delta ↔ cpuTotal cost (past ∩ live) = 0) ∧
    (cpuTotal cost (past ∪ live) + cpuTotal cost (past ∩ live)) * 1000 ≤
      (∑ i ∈ Finset.range slots, rate i * width) + res.held * elapsed := by
  have total := cpuTotal_union_add_inter cost past live
  rw [recording, meter] at total
  exact ⟨by omega, by rw [total, Nat.add_mul]; exact Nat.add_le_add bound ((held.1 res.held).mp le_rfl)⟩

/-- Replay every alternative of the actual planner input, including losing
offers. Compare complete snapshots and charges, not just labels. This
diagnostic repeats projection per alternative on bounded, retained inputs. -/
public def auditCpu (cfg : Config) (rows : Array Recording) (now : Nat) (mode : Coverage)
    (hard : Snapshot) (inc : Snapshot.Plan) (acquired : Nat) (input : Snapshot) : Bool :=
  decide (0 < input.requests.size) && input.requests.all fun job =>
    decide (0 < job.alternatives.size) && job.alternatives.all fun alt =>
      (retainedCpu? cfg rows now mode hard inc acquired job.id alt.id).any fun r =>
        decide (r.projection = input ∧ r.alternative = alt) &&
          (Array.range cfg.grid.slots).all (identifiesCpu cfg alt.machine)

/-- Neither empty input nor an unchecked losing offer counts as evidence. -/
public theorem auditCpu_iff {now acquired : Nat} {mode : Coverage} {hard input : Snapshot}
    {inc : Snapshot.Plan} :
    auditCpu cfg rows now mode hard inc acquired input = true ↔
      0 < input.requests.size ∧ ∀ job ∈ input.requests,
        0 < job.alternatives.size ∧ ∀ alt ∈ job.alternatives, ∃ r,
          retainedCpu? cfg rows now mode hard inc acquired job.id alt.id = some r ∧
          (r.projection = input ∧ r.alternative = alt) ∧
          ∀ i < cfg.grid.slots, identifiesCpu cfg alt.machine i = true := by
  simp only [auditCpu, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true,
    Option.any_eq_true, Array.forall_mem_iff_forall_getElem]
  simp only [Array.size_range, Array.getElem_range]

private theorem selected_fits {input : Snapshot} {plan : Snapshot.Plan} {pick : Snapshot.Selection}
    (accepted : input.validate plan = .ok ()) (selected : pick ∈ plan.selected.toList)
    {j n : Nat} (valid : j < input.resources.size) (value : pick.alternative.charges[j]? = some n) :
    n ≤ input.resources[j].limit - input.resources[j].held := by
  let cost := fun x : Snapshot.Selection =>
    x.alternative.charges[j]?.getD (input.resources[j].limit + 1)
  have mem : n ∈ plan.selected.toList.map cost :=
    List.mem_map.mpr ⟨pick, selected, by simp [cost, value]⟩
  have fits : input.resources[j].held + (plan.selected.toList.map cost).sum ≤
      input.resources[j].limit := input.validate_capacity plan accepted ⟨j, valid⟩
  have le := List.le_sum_of_mem mem
  omega

/-- For any selected placement, the measured CPU of its entire historical
prefix fits the integrated spare capacity on that worker. Each slot uses
the held load recovered from the files and the exact selected charge at
the same resource index. No assertion about unmeasured or future work. -/
public theorem RetainedRates.selected_cpu {mode : Coverage} {hard input : Snapshot}
    {inc plan : Snapshot.Plan} {pick : Snapshot.Selection}
    (grid : MeteredGrid raw paths policies pairs cut cfg)
    (files : Reads (policies.toList.map (·.sample)) s pairs.toList t)
    (rates : RetainedRates cfg rows cut mode hard inc cut input)
    (checked : auditCpu cfg rows cut mode hard inc cut input = true)
    (accepted : input.validate plan = .ok ()) (selected : pick ∈ plan.selected.toList) :
    ∃ r scope used, ∃ rate spare : Nat → Nat,
      retainedCpu? cfg rows cut mode hard inc cut pick.requestId pick.alternative.id = some r ∧
      r.alternative = pick.alternative ∧
      r.recording.profile.scope = some scope ∧
      r.recording.profile.cpuFor scope .elapsed r.offer.selection.execution r.offer.selection.kind
        r.offer.selection.worker r.offer.selection.workKey = some used ∧
      used * 1000 ≤ ∑ i ∈ Finset.range cfg.grid.slots, rate i * cfg.grid.slotUsec ∧
      (∑ i ∈ Finset.range cfg.grid.slots, rate i * cfg.grid.slotUsec) ≤
        ∑ i ∈ Finset.range cfg.grid.slots, spare i * cfg.grid.slotUsec ∧
      ∀ i < cfg.grid.slots, ∃ j, hard.resources.size ≤ j ∧ ∃ h : j < input.resources.size,
        input.resources[j].name = PhaseTelemetry.name pick.alternative.machine .cpuMilli i ∧
        pick.alternative.charges[j]? = some (rate i) ∧
        spare i = input.resources[j].limit - input.resources[j].held ∧
        ∃ elapsed delta, HeldInput policies pairs s t pick.alternative.machine cut i
          cfg.grid.slotUsec input.resources[j] elapsed delta := by
  obtain ⟨job, listed, id, _, member⟩ := (input.validate_selections plan accepted).2.2 pick selected
  obtain ⟨r, ok, ⟨_, exactAlt⟩, names⟩ :=
    ((auditCpu_iff.mp checked).2 job (by simpa using listed)).2 pick.alternative (by simpa using member)
  rw [id] at ok
  obtain ⟨_, _, scope, used, rate, observed, cpu, bound, cells⟩ := rates.paired grid files ok
  rw [exactAlt] at cells
  have existsSpare (i : Nat) : ∃ room, i < cfg.grid.slots → rate i ≤ room ∧
      ∃ j, hard.resources.size ≤ j ∧ ∃ h : j < input.resources.size,
        input.resources[j].name = PhaseTelemetry.name pick.alternative.machine .cpuMilli i ∧
        pick.alternative.charges[j]? = some (rate i) ∧ room = input.resources[j].limit - input.resources[j].held ∧
        ∃ elapsed delta, HeldInput policies pairs s t pick.alternative.machine cut i
          cfg.grid.slotUsec input.resources[j] elapsed delta := by
    by_cases hi : i < cfg.grid.slots
    · obtain ⟨j, after, valid, name, charge, _, held⟩ := cells i hi (names i hi)
      exact ⟨_, fun _ => ⟨selected_fits accepted selected valid charge, j, after, valid, name, charge, rfl, held⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  let spare := fun i => Classical.choose (existsSpare i)
  have fit := fun i hi => Classical.choose_spec (existsSpare i) hi
  exact ⟨r, scope, used, rate, spare, ok, exactAlt, observed, cpu, bound,
    Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ (fit i (Finset.mem_range.mp hi)).1,
    fun i hi => (fit i hi).2⟩

open Hydra.Usage

/-- Independent attribution from a selected call to an observed occurrence.
The provider calibrates one grid origin and event on the sampler's clock. -/
public structure Run where
  /-- Request generation. -/
  request : String
  /-- Placement in this generation. -/
  alternative : String
  /-- Selected destination. -/
  worker : String
  /-- Execution assigned to this placement. -/
  execution : PhaseProfile.Execution
  /-- Incarnation of its meter. -/
  build : String
  /-- Exact measured population. -/
  scope : PhaseProfile.Scope
  /-- Meaning of the observed event. -/
  reference : Hydra.Usage.PhaseRecording.Reference
  /-- Forecast origin in Unix milliseconds. -/
  originMs : Nat
  /-- Corresponding reading of the elapsed clock in microseconds. -/
  originUsec : Nat
  /-- Event on that same elapsed clock. -/
  eventUsec : Nat

/-- Check the measured portion of this execution against the selected
alternative. Require a nonempty range of whole slots wholly inside the
grid. Earlier unobserved time is never filled with zeros. -/
public def Run.fits (run : Run) (cfg : Config) (r : RetainedCpu) (row : Recording) : Bool :=
  let offer := { r.offer with offsetUsec := run.eventUsec - run.originUsec }
  let left := offer.offsetUsec + row.offsetUsec
  let span := (row.profile.points.toList.map (·.runningUsec)).sum
  let width := cfg.grid.slotUsec
  let lo := left / width
  let hi := (left + span) / width
  let charges := offer.recordedCharges cfg.grid row row.profile.citation.recordedAtMs r.series
  row.validate.isOk &&
    decide (run.request = r.offer.request ∧ run.alternative = r.offer.alternative ∧
      run.worker = r.offer.selection.worker ∧ row.profile.citation.worker = run.worker ∧
      row.profile.citation.key = r.offer.selection.workKey ∧ row.profile.kind = r.offer.selection.kind ∧
      row.profile.execution = run.execution ∧ run.execution ≠ r.offer.selection.execution ∧
      row.profile.citation.build = run.build ∧ row.profile.scope = some run.scope ∧
      row.reference = run.reference ∧ run.reference = r.offer.selection.reference ∧
      run.originMs = cfg.grid.originMs ∧ run.originUsec ≤ run.eventUsec ∧
      run.originMs + (left + span) / 1000 ≤ row.profile.citation.recordedAtMs ∧
      0 < width ∧ lo * width = left ∧ hi * width = left + span ∧ lo < hi ∧ hi ≤ cfg.grid.slots) &&
    (Array.range cfg.grid.slots).all fun i => !decide (lo ≤ i ∧ i < hi) ||
      (identifiesCpu cfg run.worker i && (r.rate? i).any fun price =>
        (charges[i]?.bind Except.toOption).any (· ≤ price))

/-- Every interval touching a checked cell has a measured CPU average
bounded by the selected rate at the corresponding planner index. -/
public theorem Run.fits_selected {run : Run} {r : RetainedCpu} {row : Recording}
    {now acquired : Nat} {mode : Coverage} {hard : Snapshot}
    {inc plan : Snapshot.Plan} {pick : Snapshot.Selection}
    (replay : retainedCpu? cfg rows now mode hard inc acquired pick.requestId pick.alternative.id = some r)
    (exactPick : r.alternative = pick.alternative)
    (accepted : r.projection.validate plan = .ok ()) (selected : pick ∈ plan.selected.toList)
    (ok : run.fits cfg r row = true) :
    let left := run.eventUsec - run.originUsec + row.offsetUsec
    let width := cfg.grid.slotUsec
    run.request = pick.requestId ∧ run.alternative = pick.alternative.id ∧
    run.worker = pick.alternative.machine ∧ row.profile.execution = run.execution ∧
    row.profile.citation.build = run.build ∧ row.profile.scope = some run.scope ∧
    row.reference = run.reference ∧ run.reference = r.offer.selection.reference ∧
    run.originMs = cfg.grid.originMs ∧
    run.originMs + (left + (row.profile.points.toList.map (·.runningUsec)).sum) / 1000 ≤
      row.profile.citation.recordedAtMs ∧
    run.originUsec ≤ run.eventUsec ∧ 0 < width ∧
    ∃ lo hi, lo * width = left ∧
      hi * width = left + (row.profile.points.toList.map (·.runningUsec)).sum ∧
      lo < hi ∧ hi ≤ cfg.grid.slots ∧ ∀ i, lo ≤ i → i < hi →
      ∃ j, hard.resources.size ≤ j ∧ ∃ h : j < r.projection.resources.size,
        r.projection.resources[j].name = PhaseTelemetry.name run.worker .cpuMilli i ∧
        ∃ price, pick.alternative.charges[j]? = some price ∧
          price ≤ r.projection.resources[j].limit - r.projection.resources[j].held ∧
          (∃ p, PhaseAlignment.Overlaps row.profile.points.toList left (i * width) width p) ∧
          ∀ p, PhaseAlignment.Overlaps row.profile.points.toList left (i * width) width p →
            Bounds p price := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, prefixSize, _, req, alt, worker, _, _, _,
    target, metric, _, count, _⟩ := retainedCpu_source replay
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true] at ok
  obtain ⟨⟨_, request, alternative, dest, _, _, _, execution, _, build, scope, ref,
    eventRef, origin, event, stamp, width, start, stop, lt, le⟩, all⟩ := ok
  refine ⟨request.trans req, alternative.trans alt, dest.trans (worker.trans (by rw [exactPick])),
    execution, build, scope, ref, eventRef, origin, stamp, event, width, _, _, start, stop, lt, le,
    fun i lo hi => ?_⟩
  simp only [Array.size_range, Array.getElem_range] at all
  have cell := all i (Nat.lt_of_lt_of_le hi le)
  simp [lo, hi, Option.any_eq_true, Option.bind_eq_some_iff] at cell
  obtain ⟨_, price, rate, used, ⟨charge, got, value⟩, fits⟩ := cell
  have cost := RetainedCpu.rate_index rate
  rw [prefixSize, exactPick, target, ← dest] at cost
  obtain ⟨j, after, h, name, valueAt⟩ := cost
  refine ⟨j, after, h, name, price, valueAt, selected_fits accepted selected h valueAt, ?_⟩
  rcases charge with _ | n
  · cases value
  · cases Option.some.inj value
    obtain ⟨⟨p, _, overlap, _⟩, bounded⟩ := Offer.recorded_points
      (offer := {r.offer with offsetUsec := run.eventUsec - run.originUsec})
      (series := r.series) target (by omega) got
    refine ⟨⟨p, overlap⟩, fun q hit => ?_⟩
    obtain ⟨amount, known, lePrice⟩ := bounded q hit
    rw [metric] at known; exact (pointValue_le_iff ..).mp ⟨amount, known, lePrice.trans fits⟩

end PairedCpu

namespace SettledCpu
open Hydra.Usage Hydra.UsageWindow

/-- The worker's competing population excludes shared services.
Each placement contributes its own independently identified occurrence. -/
public inductive Role where
  /-- Competing work excluding shared services and selected placements. -/
  | held
  /-- Work shared by multiple consumers, charged once on this worker. -/
  | shared
  /-- One placement in the validated reply. -/
  | proposed (pick : Snapshot.Selection)
  deriving DecidableEq

/-- Protected inputs for one worker. The provider calibrates the origin
and identifies one uninterrupted physical epoch for each role. -/
public structure Observation (I Key Owner Epoch : Type) where
  /-- The selected destination under audit. -/
  worker : String
  /-- Grid origin on the Unix clock, in milliseconds. -/
  originMs : Nat
  /-- Calibrated origin on the worker’s elapsed clock, in microseconds. -/
  originUsec : Nat
  /-- Physical counter identity throughout the grid. -/
  epoch : Role → Epoch
  /-- Execution, scope and counter contract for each role. The read action is unused. -/
  source : Role → PhaseSampler.Source
  /-- Independent attribution of each local selection to its execution and start. -/
  assignment : Snapshot.Selection → Run
  /-- All owners appearing in the settled statements. -/
  owners : Finset Owner
  /-- Independent settlement covering each complete grid slot. -/
  slot : Nat → CpuHistory.Settlement I Key Owner Epoch

variable {I Key Owner Epoch : Type} [DecidableEq I] [DecidableEq Key]
  [DecidableEq Owner] [DecidableEq Epoch]

namespace Observation

variable (obs : Observation I Key Owner Epoch)

/-- Include the entire local selection, even when some prices are zero. -/
public def picks (plan : Snapshot.Plan) :=
  plan.selected.toList.filter fun p => p.alternative.machine == obs.worker

/-- One distinct epoch per role, with shared work counted once. -/
public def roster (plan : Snapshot.Plan) :=
  Role.held :: Role.shared :: (obs.picks plan).map Role.proposed

/-- The acquired event must start at the protected elapsed origin. -/
public def matchesRun (cfg : Config) (pick : Snapshot.Selection) (r : RetainedCpu) : Prop :=
  let run := obs.assignment pick
  let src := obs.source (.proposed pick)
  run.request = pick.requestId ∧ run.alternative = pick.alternative.id ∧
  run.worker = obs.worker ∧ run.execution = src.execution ∧
  run.execution ≠ r.offer.selection.execution ∧ run.build = src.incarnation ∧
  run.scope = src.scope ∧ run.reference = r.offer.selection.reference ∧
  run.originMs = cfg.grid.originMs ∧ run.originUsec = obs.originUsec ∧
  run.eventUsec = obs.originUsec ∧ src.kind = r.offer.selection.kind ∧
  src.workKey = r.offer.selection.workKey ∧
  (obs.source .held).scope.domain = src.scope.domain ∧
  (obs.source .shared).scope.domain = src.scope.domain ∧
  r.recording.profile.scope.map (·.domain) = some src.scope.domain

private instance (cfg : Config) (pick : Snapshot.Selection) (r : RetainedCpu) :
    Decidable (obs.matchesRun cfg pick r) := by
  unfold matchesRun; infer_instance

/-- CPU microseconds in this role at this slot. Interpret only after the
settlement has checked presence and monotonicity of both counters. -/
public def used (i : Nat) (role : Role) :=
  let span := (obs.slot i).window (obs.epoch role)
  span.hi - span.lo

/-- All statement sources and owners are bound to the protected roster.
Every role tiles the same elapsed grid with matching absolute joins. -/
public def Aligned (plan : Snapshot.Plan) (i width : Nat) : Prop :=
  let b := obs.slot i
  let epochs := (obs.roster plan).map obs.epoch
  epochs.Nodup ∧ epochs.toFinset = b.epochs ∧
  (∀ j ∈ b.ids, ∀ k ∈ (b.row j).statement.keys, (b.row j).statement.owner k ∈ obs.owners) ∧
  ∀ role ∈ obs.roster plan,
    let e := obs.epoch role
    let w := b.window e
    (obs.source role).worker = obs.worker ∧
    w.first.clockUsec = obs.originUsec + i * width ∧
    w.last.clockUsec = obs.originUsec + (i + 1) * width ∧
    (i ≠ 0 → w.first.cpuUsec = ((obs.slot (i - 1)).window e).last.cpuUsec) ∧
    ∀ j ∈ b.ids, (b.row j).statement.epoch = e →
      CpuHistory.SameMeter (b.row j).source (obs.source role)

private instance (plan : Snapshot.Plan) (i width : Nat) : Decidable (obs.Aligned plan i width) := by
  simp only [Aligned, CpuHistory.SameMeter]; infer_instance

/-- Shared services draw from the same baseline budget as competing
work, independently of each selected placement's CPU charge. -/
public def Fits (plan : Snapshot.Plan) (i width j held : Nat) : Prop :=
  (obs.used i .held + obs.used i .shared) * 1000 ≤ held * width ∧
  ∀ p ∈ obs.picks plan,
    (p.alternative.charges[j]?).isSome ∧
    obs.used i (.proposed p) * 1000 ≤ (p.alternative.charges[j]?).getD 0 * width

private instance (plan : Snapshot.Plan) (i width j held : Nat) :
    Decidable (obs.Fits plan i width j held) := by
  unfold Fits; infer_instance

/-- Replay every alternative, validate the supplied reply and compare
every local slot, including any idle suffix, with actual settled use. -/
public def check (cfg : Config) (rows : Array Recording) (now : Nat)
    (hard : Snapshot) (inc : Snapshot.Plan) (acquired : Nat)
    (input : Snapshot) (plan : Snapshot.Plan) : Bool :=
  auditCpu cfg rows now .complete hard inc acquired input &&
  (input.validate plan).isOk &&
  decide (obs.originMs = cfg.grid.originMs ∧ 0 < cfg.grid.slots ∧ 0 < cfg.grid.slotUsec ∧
    obs.picks plan ≠ []) &&
  decide (((obs.roster plan).map fun role => (obs.source role).execution).Nodup ∧
    ∀ role ∈ obs.roster plan, ∀ row ∈ rows.toList,
      (obs.source role).execution ≠ row.profile.execution) &&
  (obs.picks plan).all (fun p =>
    (retainedCpu? cfg rows now .complete hard inc acquired p.requestId p.alternative.id).any
      fun r => decide (obs.matchesRun cfg p r)) &&
  (Array.range cfg.grid.slots).all fun i =>
    let name := PhaseTelemetry.name obs.worker .cpuMilli i
    (input.resources.findIdx? (·.name == name)).any fun j =>
      (input.resources[j]?).any fun res =>
        decide (hard.resources.size ≤ j ∧ res.name = name ∧
          obs.Aligned plan i cfg.grid.slotUsec ∧ obs.Fits plan i cfg.grid.slotUsec j res.held) &&
        (obs.slot i).combine.isSome

private theorem bound {input : Snapshot} {plan : Snapshot.Plan} {i width j : Nat}
    {paid : Owner → Nat} (accepted : input.validate plan = .ok ())
    (valid : j < input.resources.size) (settled : (obs.slot i).combine = some paid)
    (aligned : obs.Aligned plan i width)
    (fits : obs.Fits plan i width j input.resources[j].held) :
    (∑ o ∈ obs.owners, paid o) * 1000 ≤ input.resources[j].limit * width := by
  let cost := fun p : Snapshot.Selection => p.alternative.charges[j]?.getD (input.resources[j].limit + 1)
  let usage := fun p => obs.used i (.proposed p)
  have localBound : ((obs.picks plan).map usage).sum * 1000 ≤ (plan.selected.toList.map cost).sum * width := by
    have sub : (obs.picks plan).Sublist plan.selected.toList := List.filter_sublist
    refine le_trans ?_ (Nat.mul_le_mul_right width ((sub.map cost).sum_le_sum fun _ _ => Nat.zero_le _))
    rw [← List.sum_map_mul_right, ← List.sum_map_mul_right]
    refine List.sum_le_sum fun p hp => ?_
    obtain ⟨present, le⟩ := fits.2 p hp
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp present
    simpa only [usage, cost, hn, Option.getD_some] using le
  have capacity := input.validate_capacity plan accepted ⟨j, valid⟩
  obtain ⟨unique, complete, listed, _⟩ := aligned
  rw [(obs.slot i).total settled obs.owners listed, ← complete, List.sum_toFinset _ unique]
  simp only [roster, List.map_cons, List.map_map, List.sum_cons]
  change (obs.used i .held + (obs.used i .shared + ((obs.picks plan).map usage).sum)) * 1000 ≤ _
  rw [← Nat.add_assoc, Nat.add_mul]
  exact (Nat.add_le_add fits.1 localBound).trans (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right width capacity)

/-- Sum the replayed bills of every owner, at the same planner resource
as the local prices and baseline. No slot can be skipped. -/
public theorem checked {cfg : Config} {rows : Array Recording} {now acquired : Nat}
    {hard input : Snapshot} {inc plan : Snapshot.Plan}
    (ok : obs.check cfg rows now hard inc acquired input plan = true) :
    auditCpu cfg rows now .complete hard inc acquired input = true ∧
    input.validate plan = .ok () ∧ obs.originMs = cfg.grid.originMs ∧
    0 < cfg.grid.slots ∧ 0 < cfg.grid.slotUsec ∧ obs.picks plan ≠ [] ∧
    ((obs.roster plan).map fun role => (obs.source role).execution).Nodup ∧
    (∀ role ∈ obs.roster plan, ∀ row ∈ rows.toList,
      (obs.source role).execution ≠ row.profile.execution) ∧
    (∀ p ∈ obs.picks plan, ∃ r,
      retainedCpu? cfg rows now .complete hard inc acquired p.requestId p.alternative.id = some r ∧
      obs.matchesRun cfg p r) ∧
    ∀ i < cfg.grid.slots, ∃ j, hard.resources.size ≤ j ∧ ∃ h : j < input.resources.size,
      input.resources[j].name = PhaseTelemetry.name obs.worker .cpuMilli i ∧
      obs.Aligned plan i cfg.grid.slotUsec ∧ obs.Fits plan i cfg.grid.slotUsec j input.resources[j].held ∧
      ∃ paid, (obs.slot i).combine = some paid ∧
        (∑ o ∈ obs.owners, paid o) * 1000 ≤ input.resources[j].limit * cfg.grid.slotUsec := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true, Option.any_eq_true,
    Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨⟨⟨audit, valid⟩, origin, slots, width, picked⟩, distinct, fresh⟩, assignments⟩, all⟩ := ok
  have accepted : input.validate plan = .ok () := by
    cases h : input.validate plan <;> simp [h, Except.isOk, Except.toBool] at valid ⊢
  refine ⟨audit, accepted, origin, slots, width, picked, distinct, fresh,
    by simpa only [List.all_eq_true, Option.any_eq_true, decide_eq_true_eq] using assignments, fun i hi => ?_⟩
  simp only [Array.size_range, Array.getElem_range] at all
  obtain ⟨j, _, res, cell, ⟨after, name, aligned, fits⟩, paid, settled⟩ := all i hi
  obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp cell
  exact ⟨j, after, h, name, aligned, fits, paid, settled, obs.bound accepted h settled aligned fits⟩

end Observation
end SettledCpu
end Hydra.Controller.Planning.RecordingFile
