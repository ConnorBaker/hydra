module

public import Hydra.Web.Jobsets.ReadDetail
public import Hydra.Web.Jobsets.GatewayObservation
import Hydra.EST
import all Hydra.Web.Jobsets.GatewayObservation
import all Hydra.Web.Jobsets.ReadDetail
import all Hydra.Web.Jobsets.Durable
import all Init.System.IO

namespace Hydra.Web.Jobsets.DurableService

open Hydra.Controller.JobsetRunRegistry (Run)
local notation "Token" => ST.Internal.Void IO.RealWorld

variable {service : DurableService} {scope : Scope} {run : Run ByteArray ByteArray}
  {s t u : Token} {reader : (r : DurableReceipt) → IO (Displayed r)}

/-- A missing detail cannot be a successful read of a configured scope. -/
public theorem absent {jobs p n} (miss : service.readDetail jobs reader p n s = .ok none t) :
    jobs.find? (fun j => (j.project, j.name) == (p, n)) = none := by
  unfold readDetail at miss
  cases found : jobs.find? (fun j => (j.project, j.name) == (p, n)) with
  | none => rfl
  | some j =>
    rw [found] at miss
    obtain ⟨_, _, _, rest⟩ := Hydra.EST.bind_ok.mp miss
    obtain ⟨_, _, _, done⟩ := Hydra.EST.bind_ok.mp rest
    cases done

/-- A present detail uses the exact run returned by the scoped latest read.
Re-reading the same encoded row preserves its source across reconfiguration. -/
public theorem detail_origin {registry jobs trigger p n detail}
    (uses : service.Uses registry)
    (raw : registry.latest (scopeBytes (p,n)) s = .ok (some (trigger, run)) u)
    (shown : service.readDetail jobs reader p n s = .ok (some detail) t) :
    ∃ shownRun, detail.latest = some shownRun ∧
      shownRun.id = run.attempt.invocation.toNat ∧
      ∀ token original, trigger = String.toUTF8 token → Decodes (p,n) token run original →
        shownRun.source = original.binding.source := by
  cases uses
  unfold readDetail at shown
  cases found : jobs.find? (fun j => (j.project,j.name) == (p,n)) <;> rw [found] at shown
  · cases shown
  obtain ⟨latestRun, v, observed, rendered⟩ := Hydra.EST.bind_ok.mp shown
  unfold latest at observed
  unfold scopeBytes at raw
  obtain ⟨_, _, hit, observed⟩ := Hydra.EST.bind_ok.mp observed
  rw [raw] at hit
  cases hit
  simp only [Option.mapM] at observed
  obtain ⟨receipt, _, decoded, done⟩ := Hydra.EST.bind_ok.mp observed
  cases done
  simp only [Option.mapM] at rendered
  obtain ⟨_, _, render, final⟩ := Hydra.EST.bind_ok.mp rendered
  cases final
  obtain ⟨_, _, display, step⟩ := Hydra.EST.bind_ok.mp render
  obtain ⟨r, _, _, read⟩ := Hydra.EST.bind_ok.mp display
  cases read
  cases step
  simp only [readReceipt] at decoded
  cases same : String.fromUTF8? trigger with
  | none => rw [same] at decoded; cases decoded
  | some tok =>
    rw [same] at decoded
    have dec := (receipt_ok decoded).2
    refine ⟨r.val, rfl, r.property.1.trans (congrArg (fun a => a.invocation.toNat) dec.attempt), ?_⟩
    intro token original eq old
    subst trigger
    simp [String.fromUTF8?] at same
    obtain ⟨_, rfl⟩ := same
    have eq := (dec.2 u).symm.trans (old.2 u)
    cases eq
    exact r.property.2

end Hydra.Web.Jobsets.DurableService
