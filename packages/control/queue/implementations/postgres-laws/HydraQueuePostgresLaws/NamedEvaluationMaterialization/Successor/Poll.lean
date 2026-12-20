module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
public import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
public import HydraQueueLaws.NamedEvaluationMaterialization.Successor.Visit
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.ManagedWarm
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Discovery
public import HydraQueuePostgresLaws.NamedEvaluationMaterialization.Successor.Selection

namespace Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor

open Hydra.Evaluator RemoteEvaluationWork

open Std.Do Hydra.WP

set_option experimental.vcgen true

/-- A positive grouped selection uses exactly the supplied call, with
a fresh comparison and the installed group checks at the original intent. -/
public theorem selectedGroup {l render} {id : JournalAuthority.Id} {route : Protected ε id}
    {d : Discovery} {s t : World} (ok : selectGroup l render route d s = .ok true t) :
    d.active ∧ Selection.AcceptedGroup l render d.intent route ⟨d.receipt.successor, 1⟩ s t := by
  apply Triple.of_ok ok
  unfold selectGroup
  vcgen
  · assumption
  · exact Selection.acceptedGroup (by grind)

/-- The outcome records exactly one branch after discovery. In particular,
a failed repair cannot select an ordinary or fresh dispatch fallback. -/
public def Routed (c : Roster.Config) (render : Render) (original : JournalAuthority.Id)
    {id : JournalAuthority.Id} (route : Protected ε id) (token : ByteArray)
    (result : Poll) (s t : World) : Prop :=
  ∃ repair, c.successor = some (id, repair) ∧ route.claimant = c.placement.claimant ∧
    match result with
    | .ordinary => discover c.link c.scope c.placement original id token s = .ok none t
    | other => ∃ d a b,
        discover c.link c.scope c.placement original id token s = .ok (some d) a ∧
        match other with
        | .repaired => repair = true ∧ ticket c.link repair d.receipt a = .ok true b ∧
            ∃ item, Selection.repair c.link render d.intent id route.claimant b = .ok item t
        | .inactive => ticket c.link repair d.receipt a = .ok false b ∧ d.active = false ∧ b = t
        | .visited v => ticket c.link repair d.receipt a = .ok false b ∧ d.active = true ∧
            visitScheduled c.link c.scope c.placement original route d.request b = .ok v t
        | .ordinary => False

/-- Successful polling witnesses the exact policy, discovery and action. -/
public theorem routed {c render original} {id : JournalAuthority.Id}
    {route : Protected ε id} {token result s t}
    (ok : poll c render original route token s = .ok result t) :
    Routed c render original route token result s t := by
  unfold poll at ok
  cases enabled : c.successor with
  | none =>
    simp only [enabled] at ok
    exact False.elim (EIO.throw_ok_absurd ok)
  | some pair =>
    rcases pair with ⟨target, repair⟩
    simp only [enabled] at ok
    by_cases hguard : target = id ∧ route.claimant = c.placement.claimant
    · simp only [hguard] at ok
      rcases hguard with ⟨rfl, hclaim⟩
      have hres := NamedEvaluationMaterialization.Successor.pollM_ok ok
      cases result with
      | ordinary => exact ⟨repair, enabled, hclaim, hres⟩
      | repaired =>
        obtain ⟨d, a, b, hdisc, htick, hrep⟩ := hres
        obtain ⟨item, hitem⟩ := EIO.discard_ok hrep
        have htrue : repair = true := by
          cases repair
          · apply False.elim
            apply Triple.of_ok htick
            unfold ticket
            vcgen
          · rfl
        rw [← hclaim] at hitem
        exact ⟨repair, enabled, hclaim, d, a, b, hdisc, htrue, htick, item, hitem⟩
      | inactive =>
        obtain ⟨d, a, hdisc, htick, hact⟩ := hres
        exact ⟨repair, enabled, hclaim, d, a, t, hdisc, htick, hact, rfl⟩
      | visited v =>
        obtain ⟨d, a, b, hdisc, htick, hact, hvis⟩ := hres
        exact ⟨repair, enabled, hclaim, d, a, b, hdisc, htick, hact, hvis⟩
    · simp only [hguard, ↓reduceIte] at ok
      exact False.elim (EIO.throw_bind_ok_absurd ok)

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
