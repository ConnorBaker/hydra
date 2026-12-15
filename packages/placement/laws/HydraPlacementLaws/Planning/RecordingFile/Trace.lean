module

public import HydraPlanning.Planning.RecordingFile
public import HydraPlacementLaws.Planning.Measured.Trace
public import HydraPlanning.Planning.Baseline.File
public import Lean.Data.Json
import all HydraForecast.PhaseAdvice
import all HydraPlanning.Planning.RecordingFile
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Recover the manifest, its checked bindings and the generated report from
a placement change. Parsing the supplied scope and expiry does not
authenticate a history or establish that its clock is accurate. -/

namespace Hydra.Controller.Planning.RecordingFile

open Hydra.Scheduler Hydra.Completion Lean

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {offers : Offers UInt64 UInt64 String} {incumbent : Snapshot.Plan}
  {advice : PhaseAdvice.Advice offers.snapshot incumbent} {clock : IO Nat}
  {file : System.FilePath} {lineage : Option LedgerLineage} {pool : String}
  {planner : Snapshot → IO (Except String Snapshot.Plan)} {s t : Token}

private theorem caught {α : Type} {action : IO (Except α α)} {a b : α} {r : Except α α} {u : Token}
    (ok : (tryCatch action fun _ => pure (.error b)) s = .ok r t)
    (done : (EarlyReturn.runK r (fun x => pure x) (fun x => pure x) : IO α) t = .ok a u)
    (ne : a ≠ b) :
    ∃ result, action s = .ok result u ∧ EarlyReturn.runK result id id = a := by
  change EST.tryCatch action (fun _ => pure (.error b)) s = _ at ok
  unfold EST.tryCatch at ok
  cases h : action s <;> rw [h] at ok
  · cases ok
    cases r <;> cases done <;> exact ⟨_, rfl, rfl⟩
  · cases ok
    cases done
    contradiction

private theorem parsed {α : Type} {x : Except String α} {a : α}
    (ok : IO.ofExcept x s = .ok a t) : x = .ok a ∧ s = t := by
  cases x <;> cases ok
  exact ⟨rfl, rfl⟩

/-- Which reader produced this report from the parsed manifest and when
the caller acquired it. Baseline acquisition uses the report cut. -/
public def Generated (clock : IO Nat) (raw : Json) (feed : RecordingForecast.Report)
    (acquired : Nat) (s t : Token) : Prop :=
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
  have unavailable : advice ≠ .unavailable := by
    rintro rfl
    exact changed PhaseAdvice.Advice.unavailable_plan
  generalize action : refine clock file lineage pool planner offers incumbent = io at run
  unfold refine at action
  dsimp only at action
  split at action
  · subst io; cases run; exfalso; exact changed (by simp [PhaseAdvice.Advice.result])
  split at action
  swap
  · subst io; cases run; contradiction
  rename_i authority
  subst io
  obtain ⟨_, _, attempted, finished⟩ := EST.bind_ok.mp run
  obtain ⟨result, body, done⟩ := caught attempted finished unavailable
  obtain ⟨_, u, verified, body⟩ := EST.bind_ok.mp body
  obtain ⟨text, v, read, body⟩ := EST.bind_ok.mp body
  obtain ⟨raw, _, json, body⟩ := EST.bind_ok.mp body
  obtain ⟨parse, rfl⟩ := parsed json
  cases coverage : RecordingForecast.Coverage.parse raw <;> rw [coverage] at body <;> dsimp only at body
  · obtain ⟨_, _, _, body⟩ := EST.bind_ok.mp body
    cases body; exact absurd done.symm unavailable
  rename_i mode
  obtain ⟨_, _, same, body⟩ := EST.bind_ok.mp body
  cases same
  cases listed : raw.getObjValAs? (Array Expected) "offers" <;> rw [listed] at body <;> dsimp only at body
  · cases body; exact absurd done.symm unavailable
  rename_i calls
  split at body
  swap
  · cases body; exact absurd done.symm unavailable
  rename_i accepted
  obtain ⟨obj, _, objOk, body⟩ := EST.bind_ok.mp body
  obtain ⟨object, rfl⟩ := parsed objOk
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at accepted
  obtain ⟨domain, ledger, scope, snapshot, expiry, bound⟩ := accepted
  refine ⟨authority, text, raw, mode, calls, u, v, ?_⟩
  split at body
  · rename_i baseline
    obtain ⟨feed, w, generated, body⟩ := EST.bind_ok.mp body
    obtain ⟨_, _, pair, body⟩ := EST.bind_ok.mp body
    cases pair
    obtain ⟨_, _, compared, body⟩ := EST.bind_ok.mp body
    cases body
    cases done
    obtain ⟨available, complete, report⟩ := Measured.coverage_of_change compared changed
    exact ⟨feed, feed.cutMs, w, rfl, verified, read, parse, coverage, listed,
      domain, ledger, scope, snapshot, expiry, bound,
      ⟨obj, object, by rw [ite_eq_left baseline]; exact ⟨generated, rfl⟩⟩,
      available, fun h => complete (by rw [h]; rfl), report⟩
  · rename_i fixed
    obtain ⟨config, _, decode, body⟩ := EST.bind_ok.mp body
    obtain ⟨decoded, rfl⟩ := parsed decode
    obtain ⟨feed, atFeed, generated, body⟩ := EST.bind_ok.mp body
    obtain ⟨acquired, w, timed, body⟩ := EST.bind_ok.mp body
    obtain ⟨_, _, pair, body⟩ := EST.bind_ok.mp body
    cases pair
    obtain ⟨_, _, compared, body⟩ := EST.bind_ok.mp body
    cases body
    cases done
    obtain ⟨available, complete, report⟩ := Measured.coverage_of_change compared changed
    exact ⟨feed, acquired, w, rfl, verified, read, parse, coverage, listed,
      domain, ledger, scope, snapshot, expiry, bound,
      ⟨obj, object, by rw [ite_eq_right fixed]; exact ⟨config, atFeed, decoded, generated, timed⟩⟩,
      available, fun h => complete (by rw [h]; rfl), report⟩

end Hydra.Controller.Planning.RecordingFile
