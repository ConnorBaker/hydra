module

public import HydraPlanning.Planning.Measured
public import HydraPlanningFiles.Planning.RecordingFile
public import HydraPlanningFiles.Planning.Baseline.File
public import Lean.Data.Json
public import HydraPlanningFiles.RecordingForecast
public import HydraPlanning.Planning.Baseline.Json
public import HydraMetering.PhaseRecording
public import Std.Time
public import HydraFoundationProof.WP
import all HydraPlanning.Planning.Measured
import all HydraPlanning.PhaseAdvice
import all HydraPlanning.RecordingForecast.Coverage
import all HydraPlanningFiles.RecordingForecast
import all HydraPlanningFiles.Planning.Baseline.File
import all HydraPlanning.HeldLoad
import all HydraPlanningFiles.Planning.RecordingFile
import all Init.Data.Stream
import HydraSystemLaws.Placement.RecordingForecast.Selection
import all HydraSystemLaws.Placement.RecordingForecast.Rate

/-! Changed placements from live observations and recording files: trace the
manifest, its checked bindings, the generated report, and the checked reply. -/

namespace Hydra.Controller.Planning.Measured

open Hydra.Scheduler Hydra.WP Std.WP
open Hydra.Completion (LedgerLineage)

variable {clock : IO Nat} {authority : LedgerLineage}
  {planner : Snapshot → IO (Except String Snapshot.Plan)}
  {snapshot : Snapshot} {incumbent : Snapshot.Plan} {report : PhaseTelemetry.Report}
  {acquired : Nat} {s t : World} {advice : PhaseAdvice.Advice snapshot incumbent}

private theorem changed_compared {comparison : PhaseAdvice.Comparison} {projected : Snapshot}
    {reply : Except String Snapshot.Plan}
    (prepared : PhaseAdvice.prepare snapshot incumbent
      (report.forecast snapshot.id (some acquired)) = .ok comparison)
    (projection : comparison.projection = some projected)
    (changed : (PhaseAdvice.Advice.compared comparison ⟨_, prepared⟩ reply.toOption).result.1 ≠ incumbent) :
    ∃ plan, reply = .ok plan ∧ projected.validate plan = .ok () := by
  have same : comparison.incumbent = incumbent := by
    unfold PhaseAdvice.prepare at prepared; split at prepared <;> cases prepared; rfl
  unfold PhaseAdvice.Advice.result at changed
  split at changed
  · exact absurd rfl changed
  change PhaseAdvice.finish comparison reply.toOption ≠ incumbent at changed
  cases reply with
  | error => exact absurd ((PhaseAdvice.finish_none _).trans same) changed
  | ok plan =>
    refine ⟨plan, rfl, ?_⟩
    cases valid : projected.validate plan with
    | ok => rfl
    | error reason =>
      exact absurd ((PhaseAdvice.finish_rejected _ _ _ reason projection valid).trans same) changed

/-- A change requires a valid projected answer between clock readings,
successful lineage verification and a hard plan for the same ordered work.
The caller supplies acquisition time. The guard bounds the readings only when the
report declares an expiry. -/
public theorem changed_trace
    (run : compareReport clock authority planner snapshot incumbent report acquired s = .ok advice t)
    (changed : advice.result.1 ≠ incumbent) :
    snapshot.validate incumbent = .ok () ∧
    advice.result.1.selected.map Snapshot.Selection.requestId =
      incumbent.selected.map Snapshot.Selection.requestId ∧
    snapshot.validate advice.result.1 = .ok () ∧
    report.forecastGuard.accepts snapshot.id acquired = true ∧
    ∃ comparison projected before plan after u v w,
      PhaseAdvice.prepare snapshot incumbent
        (report.forecast snapshot.id (some acquired)) = .ok comparison ∧
      comparison.projection = some projected ∧
      clock s = .ok before u ∧ acquired ≤ before ∧
      report.forecastGuard.accepts snapshot.id before = true ∧
      planner projected u = .ok (.ok plan) v ∧ projected.validate plan = .ok () ∧
      authority.verify v = .ok () w ∧ clock w = .ok after t ∧ before ≤ after ∧
      report.forecastGuard.accepts snapshot.id after = true ∧
      advice.result.1 = PhaseAdvice.finish comparison (some plan) := by
  have unavailable : advice ≠ .unavailable := by
    rintro rfl; exact changed PhaseAdvice.Advice.unavailable_plan
  generalize action : compareReport clock authority planner snapshot incumbent report acquired = io at run
  unfold compareReport at action; dsimp only at action
  split at action; · subst io; cases (EIO.pure_ok run).1; contradiction
  rename_i comparison prepared
  split at action; swap; · subst io; cases (EIO.pure_ok run).1; contradiction
  rename_i projected projection; subst io
  obtain ⟨before, u, first, rest⟩ := EIO.bind_ok run
  split at rest; swap; · cases (EIO.pure_ok rest).1; contradiction
  rename_i accepted
  obtain ⟨reply, v, planned, rest⟩ := EIO.bind_ok rest
  obtain ⟨_, w, verified, rest⟩ := EIO.bind_ok rest
  obtain ⟨after, _, last, rest⟩ := EIO.bind_ok rest
  split at rest; swap; · cases (EIO.pure_ok rest).1; contradiction
  rename_i confirmed
  obtain ⟨rfl, rfl⟩ := EIO.pure_ok rest
  obtain ⟨plan, rfl, validates⟩ := changed_compared prepared projection changed
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accepted confirmed
  have valid : snapshot.validate incumbent = .ok () := by
    unfold PhaseAdvice.prepare at prepared; split at prepared <;> [contradiction; assumption]
  have applicable : report.forecastGuard.accepts snapshot.id acquired = true := by
    by_contra bad
    have rejected : report.forecastGuard.acceptsAt? snapshot.id (some acquired) = false := by
      simpa only [ForecastGuard.acceptsAt?, Option.isSome_some, Bool.or_true, Bool.true_and,
        Option.getD_some] using Bool.eq_false_iff.mpr bad
    obtain ⟨_, checked, missing, _⟩ := report.prepare_rejected _ _ _ valid rejected
    rw [prepared] at checked; cases checked; rw [projection] at missing; contradiction
  refine ⟨valid, (PhaseAdvice.Advice.result_refines _ valid).1,
    (PhaseAdvice.Advice.result_refines _ valid).2, applicable, comparison, projected,
    before, plan, after, u, v, w, prepared, projection, first, accepted.1, accepted.2,
    planned, validates, verified, last, confirmed.1, confirmed.2, ?_⟩
  unfold PhaseAdvice.Advice.result at changed ⊢
  split <;> [split at changed <;> contradiction; rfl]

variable {mode : RecordingForecast.Coverage} {onRefusal : RecordingForecast.Refusal → BaseIO Unit}
  {feed : RecordingForecast.Report}

/-- Refusing a projection runs only the reporting continuation. -/
public theorem coverage_refused {cause : RecordingForecast.Refusal}
    (refused : feed.checkCoverage mode = .error cause) :
    compareCovered mode onRefusal clock authority planner snapshot incumbent feed acquired =
      (do onRefusal cause; return .unavailable) := by
  simp only [compareCovered, refused]

/-- Even one failed recording selection precludes both comparison modes.
The observer sees the loss of all common dimensions. -/
public theorem coverage_missing {projectedAt : Nat} {config : RecordingForecast.Config}
    {history : Array Hydra.Usage.PhaseRecording.Recording} {offer : RecordingForecast.Offer}
    {reason : String}
    (member : offer ∈ config.offers)
    (missing : offer.selection.select history config.cutMs = .error reason)
    (projected : RecordingForecast.project config history projectedAt = .ok feed) :
    compareCovered mode onRefusal clock authority planner snapshot incumbent feed acquired =
      (do onRefusal .noCommon; return .unavailable) := by
  apply coverage_refused
  simp [RecordingForecast.Report.checkCoverage,
    (RecordingForecast.project_missing member missing projected).1]

/-- An actual placement change requires the coverage chosen by the caller
and comes from the ordinary checked comparison on this same report. -/
public theorem coverage_of_change
    (run : compareCovered mode onRefusal clock authority planner snapshot incumbent feed acquired s =
      .ok advice t)
    (changed : advice.result.1 ≠ incumbent) :
    feed.report.resources ≠ #[] ∧
    (mode = .complete → feed.report.resources.map (·.name) = feed.required) ∧
    compareReport clock authority planner snapshot incumbent feed.report acquired s = .ok advice t := by
  cases check : feed.checkCoverage mode with
  | error =>
    exfalso; apply Triple.of_ok run; rw [coverage_refused check]
    set_option experimental.vcgen true in vcgen
    subst_vars; exact changed PhaseAdvice.Advice.unavailable_plan
  | ok =>
    obtain ⟨available, complete⟩ := (feed.checkCoverage_iff mode).mp check
    exact ⟨available, complete, by simpa only [compareCovered, check] using run⟩

end Hydra.Controller.Planning.Measured

namespace Hydra.Controller.Planning.RecordingFile

open Hydra.Scheduler Hydra.Completion Lean Hydra.WP Std.WP

variable {offers : Offers UInt64 UInt64 String} {incumbent : Snapshot.Plan}
  {advice : PhaseAdvice.Advice offers.snapshot incumbent} {clock : IO Nat}
  {file : System.FilePath} {lineage : Option LedgerLineage} {pool : String}
  {planner : Snapshot → IO (Except String Snapshot.Plan)} {s t : World}

private theorem caught {α : Type} {action : IO (Except α α)} {a b : α} {r : Except α α} {u : World}
    (ok : (tryCatch action fun _ => pure (.error b)) s = .ok r t)
    (done : (EarlyReturn.runK r (fun x => pure x) (fun x => pure x) : IO α) t = .ok a u)
    (ne : a ≠ b) :
    ∃ result, action s = .ok result u ∧ EarlyReturn.runK result id id = a := by
  apply Triple.of_ok ok
  set_option experimental.vcgen true in vcgen <;> subst_vars
  · rename_i r _ hx; cases r <;> obtain ⟨h1, rfl⟩ := EIO.pure_ok done <;> exact ⟨_, hx, h1⟩
  · exact absurd (EIO.pure_ok done).1.symm ne

/-- Which reader produced this report from the parsed manifest and when
the caller acquired it. Baseline acquisition uses the report cut. -/
public def Generated (clock : IO Nat) (raw : Json) (feed : RecordingForecast.Report)
    (acquired : Nat) (s t : World) : Prop :=
  ∃ obj, raw.getObj? = .ok obj ∧
    if obj.contains "baseline" then
      Baseline.generate clock raw s = .ok feed t ∧ acquired = feed.cutMs
    else
      ∃ config u, fromJson? raw = .ok config ∧
        RecordingForecast.generate config s = .ok feed u ∧ clock u = .ok acquired t

/-- A changed placement reads one manifest after verification. Its
listed calls match the capture and the expiry parses. The selected reader
supplies the actual feed used by the checked comparison. -/
public theorem changed_manifest
    (run : refine clock file lineage pool planner offers incumbent s = .ok advice t)
    (changed : advice.result.1 ≠ incumbent) :
    ∃ authority text raw mode calls u v feed acquired w,
      lineage = some authority ∧ authority.verify s = .ok () u ∧
      IO.FS.readFile file u = .ok text v ∧ Json.parse text = .ok raw ∧
      RecordingForecast.Coverage.parse raw = .ok mode ∧
      raw.getObjValAs? (Array Expected) "offers" = .ok calls ∧
      (raw.getObjValAs? String "domain").toOption = some authority.domain ∧
      (raw.getObjValAs? String "ledger").toOption = some authority.identity ∧
      (raw.getObjValAs? String "pool").toOption = some pool ∧
      (raw.getObjValAs? String "snapshotId").toOption = some offers.snapshot.id ∧
      (raw.getObjValAs? Nat "validUntilMs").isOk = true ∧ matchesCalls offers calls = true ∧
      Generated clock raw feed acquired v w ∧
      feed.report.resources ≠ #[] ∧
      (mode = some .complete → feed.report.resources.map (·.name) = feed.required) ∧
      Measured.compareReport clock authority planner offers.snapshot incumbent feed.report
        acquired w = .ok advice t := by
  have unavailable : advice ≠ .unavailable := fun h => changed (h ▸ PhaseAdvice.Advice.unavailable_plan)
  generalize action : refine clock file lineage pool planner offers incumbent = io at run
  unfold refine at action; dsimp only at action
  split at action
  · subst io; cases (EIO.pure_ok run).1; exact absurd (by simp [PhaseAdvice.Advice.result]) changed
  split at action; swap; · subst io; cases (EIO.pure_ok run).1; contradiction
  rename_i authority; subst io
  obtain ⟨_, _, attempted, finished⟩ := EIO.bind_ok run
  obtain ⟨result, body, done⟩ := caught attempted finished unavailable
  have ret_unavail {w : World} (h : (pure (.error .unavailable) : IO (Except _ _)) w = .ok result t) : False := by
    cases (EIO.pure_ok h).1; exact absurd done.symm unavailable
  obtain ⟨_, u, verified, body⟩ := EIO.bind_ok body; obtain ⟨text, v, read, body⟩ := EIO.bind_ok body
  obtain ⟨raw, _, json, body⟩ := EIO.bind_ok body; obtain ⟨parse, rfl⟩ := IO.ofExcept_ok json
  cases coverage : RecordingForecast.Coverage.parse raw <;> rw [coverage] at body <;> dsimp only at body
  · obtain ⟨_, _, _, body⟩ := EIO.bind_ok body; exact (ret_unavail body).elim
  rename_i mode
  obtain ⟨_, _, same, body⟩ := EIO.bind_ok body; obtain ⟨rfl, rfl⟩ := EIO.pure_ok same
  cases listed : raw.getObjValAs? (Array Expected) "offers" <;> rw [listed] at body <;> dsimp only at body
  · exact (ret_unavail body).elim
  rename_i calls
  split at body; swap; · exact (ret_unavail body).elim
  rename_i accepted
  obtain ⟨obj, _, objOk, body⟩ := EIO.bind_ok body; obtain ⟨object, rfl⟩ := IO.ofExcept_ok objOk
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at accepted
  obtain ⟨domain, ledger, scope, snapshot, expiry, bound⟩ := accepted
  have ⟨feed, acquired, w, gen, endBody⟩ : ∃ (feed : RecordingForecast.Report) (acquired : Nat) (w : World),
      Generated clock raw feed acquired v w ∧
      (do let __x ← pure (feed, acquired)
          let r ← Measured.compareCovered (mode.getD .common)
            (if mode.isSome then reportRefusal else fun _ => pure ()) clock authority planner
            offers.snapshot incumbent __x.1 __x.2
          ExceptT.run (pure r)) w = .ok result t := by
    split at body
    · rename_i baseline; obtain ⟨feed, w, generated, body⟩ := EIO.bind_ok body
      exact ⟨feed, feed.cutMs, w, ⟨obj, object, by rw [ite_eq_left baseline]; exact ⟨generated, rfl⟩⟩, body⟩
    · rename_i fixed
      obtain ⟨config, _, decode, body⟩ := EIO.bind_ok body; obtain ⟨decoded, rfl⟩ := IO.ofExcept_ok decode
      obtain ⟨feed, atFeed, generated, body⟩ := EIO.bind_ok body; obtain ⟨acquired, w, timed, body⟩ := EIO.bind_ok body
      exact ⟨feed, acquired, w, ⟨obj, object, by rw [ite_eq_right fixed]; exact ⟨config, atFeed, decoded, generated, timed⟩⟩, body⟩
  obtain ⟨_, _, pair, endBody⟩ := EIO.bind_ok endBody; obtain ⟨rfl, rfl⟩ := EIO.pure_ok pair
  obtain ⟨_, _, compared, endBody⟩ := EIO.bind_ok endBody; obtain ⟨hEq, rfl⟩ := EIO.pure_ok endBody
  cases hEq; cases done
  obtain ⟨available, complete, report⟩ := Measured.coverage_of_change compared changed
  exact ⟨authority, text, raw, mode, calls, u, v, feed, acquired, w, rfl, verified, read, parse,
    coverage, listed, domain, ledger, scope, snapshot, expiry, bound, gen, available, fun h => complete (by rw [h]; rfl), report⟩

/-- One successful text read and JSON decode per listed file, in order.
Even a repeated path is read again. The contents can change between reads. -/
public inductive Reads {α : Type} [FromJson α] :
    List System.FilePath → World → List α → World → Prop where
  /-- No remaining paths or records, with the state unchanged. -/
  | nil (s : World) : Reads [] s [] s
  /-- Decode the file contents and continue from the state after the read. -/
  | cons {path paths text} {x : α} {xs} {s u t : World}
      (read : IO.FS.readFile path s = .ok text u)
      (decode : (Json.parse text >>= fromJson?) = .ok x)
      (rest : Reads paths u xs t) : Reads (path :: paths) s (x :: xs) t

private def load {α β : Type} [FromJson β] (path : α → System.FilePath) (x : α) : IO β := do
  IO.ofExcept (Json.parse (← IO.FS.readFile (path x)) >>= fromJson?)

private theorem scan {α β : Type} [FromJson β] {path : α → System.FilePath}
    {input : Array α} {acc out : Array β} {i : Nat} {s t : World}
    (read : Array.mapM.map (load path) input i acc s = .ok out t) :
    ∃ rows, out.toList = acc.toList ++ rows ∧ Reads ((input.toList.drop i).map path) s rows t := by
  rw [Array.mapM.map] at read
  split at read
  · rename_i lt
    obtain ⟨x, u, one, rest⟩ := EIO.bind_ok read; unfold load at one
    obtain ⟨text, v, got, decoded⟩ := EIO.bind_ok one; obtain ⟨ok, rfl⟩ := IO.ofExcept_ok decoded
    obtain ⟨rows, eq, loaded⟩ := scan rest
    rw [List.drop_eq_getElem_cons (show i < input.toList.length by simpa using lt)]
    exact ⟨x :: rows, by simpa using eq, by simpa using Reads.cons got ok loaded⟩
  · rename_i done
    obtain ⟨rfl, rfl⟩ := EIO.pure_ok read
    rw [List.drop_eq_nil_of_le (by simpa using Nat.le_of_not_gt done)]
    exact ⟨[], by simp, .nil _⟩
termination_by input.size - i

private theorem files {α β : Type} [FromJson β] {path : α → System.FilePath}
    {input : Array α} {out : Array β} (read : input.mapM (load path) s = .ok out t) :
    Reads (input.toList.map path) s out.toList t := by
  unfold Array.mapM at read; obtain ⟨rows, eq, got⟩ := scan read; simpa [eq] using got

open Usage.PhaseRecording

/-- Every offer in this comparison has a unique citation and succeeds
against that exact record at the comparison's age cut. -/
public def Selected (offers : Array RecordingForecast.Offer) (rows : Array Recording) (cut : Nat) : Prop :=
  ∀ o ∈ offers, ∃ r, rows.filter (·.profile.citation == o.selection.profile) = #[r] ∧
    o.selection.check r cut = .ok ()

private theorem projected {config : RecordingForecast.Config} {rows : Array Recording}
    {now : Nat} {feed : RecordingForecast.Report}
    (project : RecordingForecast.project config rows now = .ok feed)
    (used : feed.report.resources ≠ #[]) :
    feed.cutMs = config.cutMs ∧ Selected config.offers rows config.cutMs := by
  constructor
  · unfold RecordingForecast.project at project
    obtain ⟨_, _, loop⟩ := RecordingForecast.bind_ok project
    obtain ⟨_, _, finish⟩ := RecordingForecast.bind_ok loop
    obtain ⟨_, _, final⟩ := RecordingForecast.bind_ok finish
    dsimp only at final; split at final
    · cases final; rfl
    · obtain ⟨_, _, ret⟩ := RecordingForecast.bind_ok final; cases ret; rfl
  · intro o mem
    cases chosen : o.selection.select rows config.cutMs with
    | error => exact (used (RecordingForecast.project_missing mem chosen project).1).elim
    | ok r => exact ⟨r, select_ok_iff.mp chosen⟩

/-- The paths, policies and offers come from the deployed manifest decoder. -/
public def Metered (raw : Json) (paths : Array System.FilePath)
    (policies : Array Baseline.FilePolicy) (items : Array RecordingForecast.Offer) : Prop :=
  ∃ manifest : Baseline.Manifest, fromJson? raw = .ok manifest ∧ manifest.recordings = paths ∧
    manifest.baseline.bindings = policies ∧ manifest.offers = items

private theorem unchanged {α β : Type} {xs : Array α} {init out : β}
    {step : α → β → IO (ForInStep β)} (done : forIn xs init step s = .ok out t)
    (each : ∀ a b u v next, step a b u = .ok next v → u = v) : s = t := by
  change Array.forIn'.loop xs (fun a _ => step a) xs.size (Nat.le_refl _) init s = _ at done
  suffices ∀ n (le : n ≤ xs.size) (acc : β),
      Array.forIn'.loop xs (fun a _ => step a) n le acc s = .ok out t → s = t from this _ _ init done
  clear done init; intro n le init done
  induction n generalizing init with
  | zero => exact (EIO.pure_ok done).2
  | succ i ih =>
    rw [Array.forIn'.loop] at done
    obtain ⟨next, u, call, more⟩ := EIO.bind_ok done
    cases each _ _ _ _ _ call
    cases next with
    | done => exact (EIO.pure_ok more).2
    | yield => exact ih _ _ more

private theorem Reads.length_eq {α} [FromJson α] {paths} {xs : List α} (r : Reads paths s xs t) :
    paths.length = xs.length := by
  induction r <;> simp_all

private theorem uncons {α} (xs : Subarray α) (h : xs.toList ≠ []) :
    ∃ x rest, Std.Stream.next? xs = some (x, rest) ∧ xs.toList = x :: rest.toList := by
  have size := List.length_pos_iff.mpr h
  rw [Subarray.length_toList, Subarray.size_eq] at size
  have pos : xs.start < xs.stop := by omega
  have stop : xs.stop ≤ xs.array.size := xs.stop_le_array_size
  simp only [Std.Stream.next?, dite_eq_left pos]
  refine ⟨_, _, rfl, ?_⟩
  rw [Subarray.toList_eq_drop_take, Subarray.toList_eq_drop_take, List.drop_eq_getElem_cons (by simp; omega)]
  simp only [List.getElem_take, Array.getElem_toList]; rfl

private abbrev Acc := Array HeldLoad.Binding × Array HeldLoad.Sample × Subarray Baseline.Pair

private def observation (p : Baseline.Pair) : HeldLoad.Sample :=
  ⟨p.meter, p.first, p.last⟩

private theorem consume {ps : List Baseline.FilePolicy} {init out : Acc}
    {step : Baseline.FilePolicy → Acc → IO (ForInStep Acc)} {cut : Nat}
    (same : ps.length = init.2.2.toList.length)
    (done : forIn ps init step s = .ok out t)
    (each : ∀ p a x rest u v next, Std.Stream.next? a.2.2 = some (x, rest) →
      step p a u = .ok next v → u = v ∧ ∃ b,
        Baseline.bindAt cut p.toPolicy x = some b ∧
        next = .yield (a.1.push b, a.2.1.push (observation x), rest)) :
    s = t ∧ ∃ bs,
      List.Forall₂ (fun px b => Baseline.bindAt cut px.1.toPolicy px.2 = some b)
        (ps.zip init.2.2.toList) bs ∧ out.1.toList = init.1.toList ++ bs ∧
      out.2.1.toList = init.2.1.toList ++ init.2.2.toList.map observation := by
  induction ps generalizing init with
  | nil => rw [List.forIn_nil] at done; obtain ⟨rfl, rfl⟩ := EIO.pure_ok done
           exact ⟨rfl, [], .nil, by simp, by simp [List.length_eq_zero_iff.mp same.symm]⟩
  | cons p ps ih =>
    obtain ⟨x, rest, front, eq⟩ := uncons init.2.2 (by intro e; simp [e] at same)
    rw [eq] at same ⊢; rw [List.forIn_cons] at done
    obtain ⟨next, v, call, more⟩ := EIO.bind_ok done
    obtain ⟨rfl, b, bound, rfl⟩ := each p init x rest _ _ _ front call
    obtain ⟨rfl, bs, mapped, ordered, sampled⟩ := ih (init := (_, _, rest)) (Nat.succ.inj same) more
    exact ⟨rfl, b :: bs, .cons bound mapped, by simpa using ordered, by simpa using sampled⟩

/-- The authority fields and budget order of the decoded baseline. -/
public def MeteredPlan (raw : Json) (load : HeldLoad.Config) : Prop :=
    ∃ m : Baseline.Manifest, fromJson? raw = .ok m ∧
      load.history = m.history ∧ load.plan.snapshotId = m.snapshotId ∧
      load.plan.validUntilMs = m.validUntilMs ∧ load.slotUsec = m.baseline.slotUsec ∧
      load.slots = m.baseline.slots ∧ load.budgets = m.baseline.budgets ∧ load.offers = m.offers

/-- The normalized projection uses the decoded budgets, the exact ordered
policy and sample pairs and a common decision cut. Binding checks the
reported times. Their physical calibration is a provider obligation. -/
public structure MeteredGrid (raw : Json) (paths : Array System.FilePath)
    (policies : Array Baseline.FilePolicy) (pairs : Array Baseline.Pair) (cut : Nat)
    (cfg : RecordingForecast.Config) : Prop where
  /-- Policy and history paths and the original offers. -/
  configured : Metered raw paths policies cfg.offers
  /-- No truncation when pairing the two sequences. -/
  count : policies.size = pairs.size
  /-- All bindings passed at the same cut and every sample uses its original endpoints. -/
  derived : ∃ load : HeldLoad.Config, ∃ samples : Array HeldLoad.Sample,
    load.plan.cutMs = cut ∧ load.plan.originMs = cut ∧
    List.Forall₂ (fun px b => Baseline.bindAt cut px.1.toPolicy px.2 = some b)
      (policies.toList.zip pairs.toList) load.plan.bindings.toList ∧
    samples.toList = pairs.toList.map (fun p => ⟨p.meter, p.first, p.last⟩) ∧
    cfg = ⟨load.history, HeldLoad.grid load samples, #[], cut, load.offers,
      some load.plan.snapshotId, some load.plan.validUntilMs⟩ ∧
    MeteredPlan raw load

/-- Recover the exact history and normalized grid from the metered file
reader. The cut taken after the last pair is the projection time. -/
public theorem metered_grid {raw : Json} {feed : RecordingForecast.Report}
    (done : Baseline.generate clock raw s = .ok feed t)
    (used : feed.report.resources ≠ #[]) :
    ∃ (paths : Array System.FilePath) (policies : Array Baseline.FilePolicy)
        (cfg : RecordingForecast.Config) (rows : Array Recording)
        (pairs : Array Baseline.Pair) (y z : World),
      MeteredGrid raw paths policies pairs feed.cutMs cfg ∧
      Reads paths.toList s rows.toList y ∧
      Reads (policies.toList.map (·.sample)) y pairs.toList z ∧
      clock z = .ok feed.cutMs t ∧
      RecordingForecast.project cfg rows feed.cutMs = .ok feed ∧
      Selected cfg.offers rows feed.cutMs := by
  unfold Baseline.generate at done
  obtain ⟨fields, _, initial, done⟩ := EIO.bind_ok done; obtain ⟨_, rfl⟩ := IO.ofExcept_ok initial
  dsimp +zetaHave only at done; split at done; · exact (EIO.throw_bind_ok_absurd done).elim
  cases hBase : fields.get? "baseline" with
  | none => rw [hBase] at done; exact (EIO.throw_ok_absurd done).elim
  | some baseline =>
    rw [hBase] at done
    obtain ⟨_, _, step, done⟩ := EIO.bind_ok done; obtain ⟨_, rfl⟩ := IO.ofExcept_ok step
    split at done; · exact (EIO.throw_bind_ok_absurd done).elim
    obtain ⟨_, _, budgets, done⟩ := EIO.bind_ok done; obtain ⟨_, rfl⟩ := IO.ofExcept_ok budgets
    obtain ⟨_, _, loop, done⟩ := EIO.bind_ok done
    cases unchanged loop fun _ _ _ _ _ step => by
      obtain ⟨_, _, valid, checked⟩ := EIO.bind_ok step; obtain ⟨_, rfl⟩ := IO.ofExcept_ok valid
      split at checked <;> [exact (EIO.throw_bind_ok_absurd checked).elim; exact (EIO.pure_ok checked).2]
    obtain ⟨manifest, _, decode, done⟩ := EIO.bind_ok done; obtain ⟨decoded, rfl⟩ := IO.ofExcept_ok decode
    obtain ⟨rows, y, got, done⟩ := EIO.bind_ok done; obtain ⟨pairs, z, meters, done⟩ := EIO.bind_ok done
    obtain ⟨cut, w, read, done⟩ := EIO.bind_ok done; obtain ⟨state, _, applied, final⟩ := EIO.bind_ok done
    have loaded := files (path := Baseline.FilePolicy.sample) meters
    have count : manifest.baseline.bindings.size = pairs.size := by simpa using loaded.length_eq
    rw [← Array.forIn_toList] at applied
    have stream : (Std.ToStream.toStream pairs : Subarray Baseline.Pair).toList = pairs.toList := by
      simp [Std.ToStream.toStream, Std.Rii.Sliceable.mkSlice, Subarray.toList_eq_drop_take]
    obtain ⟨rfl, bs, bound, order, observed⟩ := consume (cut := cut) (by simp [stream, count]) applied
      fun policy _ pair _ _ _ _ front step => by
        rw [front] at step; dsimp only at step
        cases h : Baseline.bindAt cut policy.toPolicy pair <;> rw [h] at step
        · exact (EIO.throw_bind_ok_absurd step).elim
        · obtain ⟨rfl, rfl⟩ := EIO.pure_ok step; exact ⟨rfl, _, rfl, rfl⟩
    obtain ⟨out, rfl⟩ := IO.ofExcept_ok final; unfold HeldLoad.project at out
    obtain ⟨same, valid⟩ := projected out used; change feed.cutMs = cut at same; rw [same]
    exact ⟨_, _, _, rows, pairs, y, z, ⟨⟨manifest, decoded, rfl, rfl, rfl⟩, count,
      ⟨⟨manifest.history, ⟨manifest.snapshotId, cut, cut, manifest.validUntilMs, state.1⟩,
        manifest.baseline.slotUsec, manifest.baseline.slots, manifest.baseline.budgets, manifest.offers⟩,
        state.2.1, rfl, rfl, by simpa [order, stream] using bound,
        by simp [stream] at observed; exact observed, rfl, manifest, decoded, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
      by unfold RecordingForecast.readHistory at got; simpa using files (path := id) got,
      loaded, read, out, valid⟩

/-- With a metered baseline the last history read precedes the first
meter read. Only after both sequences does the reader call the decision
clock. With a fixed grid the manifest sets the cut and the caller reads its
clock after projection. The files can change between reads. -/
public theorem Generated.reads {raw : Json} {feed : RecordingForecast.Report} {acquired : Nat}
    (generated : Generated clock raw feed acquired s t)
    (used : feed.report.resources ≠ #[]) :
    ∃ obj, raw.getObj? = .ok obj ∧
      if obj.contains "baseline" then
        ∃ (paths : Array System.FilePath) (policies : Array Baseline.FilePolicy)
            (items : Array RecordingForecast.Offer) (rows : Array Recording)
            (pairs : Array Baseline.Pair) (y z : World),
          Metered raw paths policies items ∧
          Reads paths.toList s rows.toList y ∧
          Reads (policies.toList.map (·.sample)) y pairs.toList z ∧
          clock z = .ok acquired t ∧ acquired = feed.cutMs ∧ Selected items rows acquired
      else
        ∃ (config : RecordingForecast.Config) (rows : Array Recording)
            (y : World) (now : Std.Time.Timestamp) (z : World),
          fromJson? raw = .ok config ∧ Reads config.recordings.toList s rows.toList y ∧
          Std.Time.Timestamp.now y = .ok now z ∧
          RecordingForecast.project config rows now.toMillisecondsSinceUnixEpoch.val.toNat = .ok feed ∧
          clock z = .ok acquired t ∧ feed.cutMs = config.cutMs ∧ Selected config.offers rows config.cutMs := by
  obtain ⟨obj, source, call⟩ := generated; refine ⟨obj, source, ?_⟩
  split at call <;> rename_i route
  · rw [ite_eq_left route]; obtain ⟨done, rfl⟩ := call
    obtain ⟨paths, policies, cfg, rows, pairs, y, z, grid, records, meters, timed, _, valid⟩ := metered_grid done used
    exact ⟨paths, policies, cfg.offers, rows, pairs, y, z, grid.configured, records, meters, timed, rfl, valid⟩
  · rw [ite_eq_right route]; obtain ⟨config, z, decode, done, timed⟩ := call
    apply Triple.of_ok done; unfold RecordingForecast.generate; set_option experimental.vcgen true in vcgen; subst_vars
    exact ⟨config, _, _, _, _, decode, by unfold RecordingForecast.readHistory at *; simpa using files (path := id) ‹_›,
      ‹_›, ‹_›, timed, projected ‹_› used⟩

end Hydra.Controller.Planning.RecordingFile
