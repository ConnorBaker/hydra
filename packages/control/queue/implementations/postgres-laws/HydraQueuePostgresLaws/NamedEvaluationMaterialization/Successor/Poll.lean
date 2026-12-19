module

public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
public import HydraQueuePostgres.NamedEvaluationMaterialization.Roster
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Discovery
public import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import all HydraQueuePostgres.NamedEvaluationMaterialization.ManagedWarm
import HydraFoundationProof.WP
import all HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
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

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A positive grouped selection uses exactly the supplied call, with
a fresh comparison and the installed group checks at the original intent. -/
public theorem selectedGroup {l render} {id : JournalAuthority.Id} {route : Protected ε id}
    {d : Discovery} {s t : Token} (ok : selectGroup l render route d s = .ok true t) :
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
    (result : Poll) (s t : Token) : Prop :=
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
  apply Triple.of_ok ok
  unfold poll NamedEvaluationMaterialization.Successor.pollM
  cases enabled : c.successor
  · vcgen
  rename_i pair
  rcases pair with ⟨target, repair⟩
  vcgen
  all_goals
    subst_vars
    obtain ⟨rfl, hclaim⟩ := (by assumption : target = id ∧ route.claimant = c.placement.claimant)
  · refine ⟨repair, enabled, hclaim, _, _, _, by assumption, ?_, by assumption, _, by assumption⟩
    cases repair
    · apply False.elim
      apply Triple.of_ok (by assumption : ticket c.link false _ _ = .ok true _)
      unfold ticket
      vcgen
    · rfl
  · refine ⟨repair, enabled, hclaim, _, _, _, by assumption, by grind, by grind, rfl⟩
  · obtain ⟨d, a, b, hdisc, hvis, htick, hact⟩ : ∃ d a b,
        discover c.link c.scope c.placement original _ token s = .ok (some d) a ∧
        visitScheduled c.link c.scope c.placement original route d.request b = .ok _ _ ∧
        ticket c.link repair d.receipt a = .ok false b ∧
        d.active = true :=
      ⟨_, _, _, by assumption, by assumption, by grind, by grind⟩
    exact ⟨repair, enabled, hclaim, d, a, b, hdisc, htick, hact, hvis⟩
  · refine ⟨repair, enabled, hclaim, ?_⟩
    obtain ⟨opt, hopt, hnone⟩ :
        ∃ opt, discover c.link c.scope c.placement original _ token s = .ok opt _ ∧
          ∀ d, opt = some d → False :=
      ⟨_, by assumption, by assumption⟩
    cases opt
    · exact hopt
    · exact False.elim (hnone _ rfl)

end Hydra.Controller.NamedEvaluationMaterialization.Postgres.Successor
