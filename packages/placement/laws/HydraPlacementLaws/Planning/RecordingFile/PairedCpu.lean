module

public import HydraPlacementLaws.Planning.RecordingFile.RetainedCpu
import all HydraPlacementLaws.Planning.RecordingFile.RetainedCpu
public import HydraPlacementLaws.HeldLoad
import all HydraPlanning.Planning.Baseline
import all HydraPlanning.Planning.Baseline.Json
import all HydraPlacementLaws.RecordingForecast.Selection
import all HydraPlacementLaws.Planning.RecordingFile.Trace
import all HydraForecast.RecordingForecast
import all HydraForecast.PhaseAdvice
import all HydraForecast.PhaseTelemetry.Advice
import all HydraForecast.HeldLoad
import all Init.System.IO
import all Init.System.ST

/-! Trace the competing load and proposal at one forecast resource.
The measurement intervals can have different lengths and populations. -/

namespace Hydra.Scheduler.RecordingForecast

open Hydra.Usage.PhaseRecording (Recording)

private theorem projected {cfg : Config} {rows : Array Recording} {now : Nat} {feed : Report}
    (ok : project cfg rows now = .ok feed) :
    ∀ res ∈ feed.report.resources, ∃ series ∈ cfg.grid.series, ∃ i < series.held.size,
      res.name = PhaseTelemetry.name series.worker series.metric i ∧
      res.limit = series.limit ∧ series.held[i]? = some (some res.held) := by
  unfold project at ok
  obtain ⟨_, _, loop⟩ := bind_ok ok
  obtain ⟨_, _, finish⟩ := bind_ok loop
  obtain ⟨base, built, final⟩ := bind_ok finish
  let valid := fun (res : Snapshot.Resource) =>
    ∃ series ∈ cfg.grid.series, ∃ i < series.held.size,
      res.name = PhaseTelemetry.name series.worker series.metric i ∧
      res.limit = series.limit ∧ series.held[i]? = some (some res.held)
  have kept : ∀ res ∈ base.2, valid res := by
    refine loop_inv (fun _ z => ∀ res ∈ z.2, valid res) (by simp) ?_ built
    rintro ⟨col, i⟩ mem a b past step old
    dsimp only at step
    split at step
    · split at step
      · rename_i held known
        cases step
        intro res got
        rcases Array.mem_push.mp got with prev | rfl
        · exact old _ prev
        have idx := Array.mem_zipIdx mem
        simp only [Nat.zero_add, Nat.sub_zero] at idx
        have member := Array.getElem_mem idx.2.1
        rw [← idx.2.2] at member
        obtain ⟨series, present, hit⟩ := Array.mem_flatMap.mp member
        obtain ⟨slot, bound, rfl⟩ := Array.mem_mapIdx.mp hit
        exact ⟨_, present, slot, bound, rfl, rfl, by
          rw [Array.getElem?_eq_getElem bound]
          exact congrArg some known⟩
      · cases step
    · cases step
      exact old
  dsimp only at final
  split at final
  · cases final; exact kept
  · obtain ⟨_, _, ret⟩ := bind_ok final
    cases ret
    exact kept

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

open Hydra.Scheduler Hydra.Scheduler.RecordingForecast
open Hydra.Usage.PhaseRecording (Recording)
open Lean
local notation "Token" => ST.Internal.Void IO.RealWorld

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
    obtain ⟨pair, inside, aligned⟩ := ih rest
    exact ⟨pair, List.mem_cons_of_mem _ inside, aligned⟩

private theorem pair_read {policies : List Baseline.FilePolicy} {pairs : List Baseline.Pair}
    {s t : Token} {policy : Baseline.FilePolicy} {pair : Baseline.Pair}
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
        obtain ⟨mem, xs, ys, as, bs, u, text, v, rfl, rfl, pre, read, ok, post⟩ := ih tail later
        exact ⟨List.mem_cons_of_mem _ mem, p :: xs, ys, q :: as, bs, u, text, v, rfl, rfl,
          .cons got decode pre, read, ok, post⟩

/-- A competing-load prediction at one CPU cell. The sample comes from
the file named by its own binding and the delay consumes both budgets. -/
public def HeldInput (policies : Array Baseline.FilePolicy) (pairs : Array Baseline.Pair)
    (s t : Token) (worker : String) (cut slot width : Nat) (res : Snapshot.Resource)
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

variable {raw : Json} {paths : Array System.FilePath} {policies : Array Baseline.FilePolicy}
  {pairs : Array Baseline.Pair} {cut slot : Nat} {cfg : Config} {s t : Token}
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
  obtain ⟨present, ps, qs, xs, ys, u, text, v, eqp, eqs, pre, read, parsed, post⟩ :=
    pair_read files member
  change Baseline.bindAt cut policy.toPolicy pair = some b at matchPair
  have matched : pair.meter = policy.expected ∧ pair.meter.worker = budget.worker := by
    have matchWorker := beq_iff_eq.mp (Array.mem_filter.mp hit).2
    unfold Baseline.bindAt at matchPair
    split at matchPair <;> cases matchPair
    have same : pair.meter = policy.toPolicy.expected ∧ pair.lastAtMs ≤ cut := by assumption
    rw [same.1]
    exact ⟨rfl, matchWorker⟩
  obtain ⟨meter, worker⟩ := matched
  have inSamples : (⟨pair.meter, pair.first, pair.last⟩ : HeldLoad.Sample) ∈ samples := by
    rw [← Array.mem_toList_iff, observed]
    exact List.mem_map.mpr ⟨pair, present, rfl⟩
  have selected : (⟨pair.meter, pair.first, pair.last⟩ : HeldLoad.Sample) ∈
      samples.filter (·.meter.worker == budget.worker) := Array.mem_filter.mpr
    ⟨inSamples, beq_iff_eq.mpr worker⟩
  rw [unique] at selected
  have eq : sample = ⟨pair.meter, pair.first, pair.last⟩ := by symm; simpa using selected
  subst sample
  obtain ⟨_, same, first, last, _, _, _, ordered, _, _, _, age, horizon, start, delta, a, z, least⟩ :=
    (HeldLoad.cpu_cell_iff cpu expect unique).mp known
  simp only [origin, time, Nat.sub_self, Nat.zero_mul, Nat.add_zero] at horizon
  obtain ⟨_, before, fresh, persist⟩ :=
    (Baseline.bindAt_window_iff cut ((slot + 1) * load.slotUsec) policy.toPolicy pair ordered).mp
      ⟨b, matchPair, age, horizon⟩
  exact ⟨pair.last.clockUsec - pair.first.clockUsec, delta, least, policy, pair, ps, qs, xs, ys, u, text, v, start, eqp, eqs, pre, read,
    parsed, post, meter, worker, first.trans (congrArg _ same.symm),
    last.trans (congrArg _ same.symm), ordered, before, fresh, persist, a, z, rfl⟩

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
  obtain ⟨machine, cpu, index⟩ := coords
  subst worker slot
  obtain ⟨load, samples, time, origin, bindings, observed, rfl, plan⟩ := grid.derived
  simp only [HeldLoad.grid] at present
  obtain ⟨budget, listed, rfl⟩ := Array.mem_map.mp present
  exact ⟨⟨load, plan, budget, listed, rfl, cpu, bound.symm⟩,
    cell time origin bindings observed files cpu known⟩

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
  refine ⟨same, ⟨job, listed, requestId, present, altId⟩, scope, used, rate, source, cpu, bound, ?_⟩
  intro i hi checked
  obtain ⟨j, after, valid, name, value⟩ := cells i hi
  have mem : input.resources[j] ∈ feed.report.resources := by
    exact Array.mem_iff_getElem?.mpr ⟨j - hard.resources.size,
      (Array.getElem?_append_right after).symm.trans
        ((congrArg (fun rs : Array Snapshot.Resource => rs[j]?) layout.symm).trans
          (Array.getElem?_eq_getElem valid))⟩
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
  constructor
  · omega
  · rw [total, Nat.add_mul]
    exact Nat.add_le_add bound ((held.1 res.held).mp le_rfl)

end Hydra.Controller.Planning.RecordingFile
