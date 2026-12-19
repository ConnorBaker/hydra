module

public import HydraWeb.Jobsets.RouteLoad
public import HydraJobsetApi.Service
public import HydraPlanning.Planning.Baseline.Json
public import HydraElasticity.WarmPool.Pressure
public import HydraElasticityFiles.WarmPool.Pressure
public import HydraQueue.NamedRealizationConsumer.Route
import HydraFoundationProof.WP
public import Std.Time
import all HydraWeb.Jobsets.RouteLoad
import all HydraQueue.NamedRealizationConsumer.Route

namespace Hydra.Web.Jobsets.RouteLoad

open Lean Hydra.Jobset Hydra.Controller Hydra.Controller.Planning Hydra.Controller.WarmPool

/-- Successful validation fixes the activation and ordered endpoints. -/
public theorem Manifest.bound {manifest : Manifest} {routes : Array NamedRealizationConsumer.Route}
    {history scope : String} (valid : manifest.validate routes history scope = .ok ()) :
    manifest.history = history ∧ manifest.scope = scope ∧
    manifest.sources.map (address ·.route) = routes.map address := by
  unfold validate at valid
  split at valid
  · rename_i h
    simpa [and_assoc] using h
  · cases valid

/-- Both the age of the start and the lag of the end consume the configured
window. A later observation cut must satisfy the same tests afresh. -/
public theorem recent_iff (cut : Nat) (policy : Baseline.Policy) (pair : Baseline.Pair)
    (last elapsed cpu rate : Nat) (gauge : Option LoadMemory) :
    classify cut policy pair = .recent last elapsed cpu rate gauge ↔
      pair.meter = policy.expected ∧ Pressure.identified pair.meter = true ∧
      pair.first.incarnation = pair.meter.incarnation ∧ pair.last.incarnation = pair.meter.incarnation ∧
      pair.first.clockUsec < pair.last.clockUsec ∧ pair.lastAtMs ≤ cut ∧
      (∃ b, Baseline.bindAt cut policy pair = some b ∧
        b.cutUsec ≤ pair.first.clockUsec + b.maxAgeUsec ∧
        b.cutUsec + 0 ≤ pair.last.clockUsec + b.persistUsec) ∧
      Pressure.rate pair = some rate ∧ pair.lastAtMs = last ∧
      pair.last.clockUsec - pair.first.clockUsec = elapsed ∧
      (∃ a b, pair.first.cpuUsec = some a ∧ pair.last.cpuUsec = some b ∧ a ≤ b ∧ b - a = cpu) ∧
      memory pair = gauge := by
  by_cases ordered : pair.first.clockUsec < pair.last.clockUsec
  · rw [Baseline.bindAt_window_iff cut 0 policy pair ordered]
    cases h : pair.first.cpuUsec <;> cases k : pair.last.cpuUsec <;> cases r : Pressure.rate pair <;>
      simp [classify, h, k, r, ordered] <;> grind only
  · simp [classify, ordered]

/-- An expired sample still identifies a valid nonfuture interval. -/
public theorem stale_iff (cut : Nat) (policy : Baseline.Policy) (pair : Baseline.Pair) (last : Nat) :
    classify cut policy pair = .stale last ↔
      pair.meter = policy.expected ∧ Pressure.identified pair.meter = true ∧
      pair.first.incarnation = pair.meter.incarnation ∧ pair.last.incarnation = pair.meter.incarnation ∧
      pair.first.clockUsec < pair.last.clockUsec ∧ pair.lastAtMs ≤ cut ∧ pair.lastAtMs = last ∧
      (∃ a b, pair.first.cpuUsec = some a ∧ pair.last.cpuUsec = some b ∧ a ≤ b) ∧
      Pressure.rate pair ≠ none ∧
      (policy.maxAgeUsec < pair.last.clockUsec - pair.first.clockUsec + (cut - pair.lastAtMs) * 1000 ∨
       policy.persistUsec < (cut - pair.lastAtMs) * 1000) := by
  cases h : pair.first.cpuUsec <;> cases k : pair.last.cpuUsec <;> cases r : Pressure.rate pair <;>
    simp [classify, h, k, r] <;> grind only

public theorem project_claimants (sources : Array Source) (samples : Array (Option Baseline.Pair))
    (cut : Option Nat) :
    (project sources samples cut).map (·.claimant) = sources.map (·.route.claimant) := by
  ext i <;> simp [project, row]

/-- The table retains every route. A reported cut follows both the
source reads and a successful check of the protected assignment. -/
public theorem observe_exact {sources : Array Source} {read : Reader} {verify : IO Unit}
    {clock : IO (Option Nat)} {s t : ST.Internal.Void IO.RealWorld} {rows : Array RouteLoad}
    (ok : observe sources read verify clock s = .ok rows t) :
    rows.map (·.claimant) = sources.map (·.route.claimant) ∧
    ∃ samples a cut, sources.mapM (sample read) s = .ok samples a ∧
      rows = project sources samples cut ∧
      (∀ ms, cut = some ms → ∃ b, verify a = .ok () b ∧ clock b = .ok (some ms) t) := by
  unfold observe at ok
  have step {α β : Type} {x : IO α} {f : α → IO β} {b : β} {u v : ST.Internal.Void IO.RealWorld}
      (hx : (x >>= f) u = .ok b v) : ∃ a w, x u = .ok a w ∧ f a w = .ok b v := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok hx; vcgen; subst_vars; exact ⟨_, _, ‹_›, ‹_›⟩
  obtain ⟨samples, a, readings, ok⟩ := step ok
  obtain ⟨cut, u, stamp, ok⟩ := step ok
  have hok : project sources samples cut = rows ∧ u = t := by
    open Hydra.WP Std.WP in set_option experimental.vcgen true in apply Triple.of_ok ok; vcgen <;> subst_vars <;> rfl
  obtain ⟨rfl, hu⟩ := hok
  subst u
  refine ⟨project_claimants .., samples, a, cut, readings, rfl, ?_⟩
  rintro ms rfl
  let action : IO (Option Nat) := do verify; clock
  change (tryCatch action (fun _ => pure none)) a = .ok (some ms) t at stamp
  have hact : action a = .ok (some ms) t := by
    open Hydra.WP Std.WP in
    have pure_ok_iff {α : Type} (a b : α) (u v : ST.Internal.Void IO.RealWorld) :
        (pure a : IO α) u = .ok b v ↔ a = b ∧ u = v := by
      constructor
      · intro h; set_option experimental.vcgen true in apply Triple.of_ok h; vcgen <;> subst_vars <;> rfl
      · rintro ⟨rfl, rfl⟩; set_option experimental.vcgen true in exact Triple.ok_of (by vcgen)
    apply Triple.of_ok stamp
    refine Triple.intro fun s' hs => ?_
    have hwp := (Spec.tryCatch_EIO action (fun _ => pure none)
      (fun r w => r = some ms → w = t → action a = .ok (some ms) t) (fun _ _ => True)).le_wp s'
    rw [EIO.wp_apply_eq] at hwp
    apply hwp
    cases h : action s' with
    | ok r u => rintro rfl rfl; rw [← hs]; exact h
    | error e u =>
      dsimp only
      rw [EIO.wp_apply_eq, (pure_ok_iff (none : Option Nat) none u u).mpr ⟨rfl, rfl⟩]
      intro hbad; cases hbad
  obtain ⟨⟨⟩, b, valid, time⟩ := step hact
  exact ⟨b, valid, time⟩

end Hydra.Web.Jobsets.RouteLoad
