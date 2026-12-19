module

public import HydraEvaluationLaws.Execution.ShardReportIdentity
public import HydraRegistryLaws.Execution.RealizationRegistration
import all HydraEvaluationLaws.Execution.ShardReportIdentity
import all HydraRegistryLaws.Execution.RealizationRegistration

namespace Hydra.Evaluation.ShardReportIdentity

open Hydra.Realization.Registration (Intent)

variable {Parent Name Producer Fact : Type*}

/-- Construct a realization intent using the canonical citation. All selected
names for one job are attributed to this same positive report. -/
public def Report.intent {Selection : Type*} (canonical : Report Parent Name Producer Fact)
    (selection : Selection) : Intent Parent Name Selection (Report Parent Name Producer Fact) :=
  ⟨⟨canonical.parent, canonical.name, selection⟩, canonical.ordinal, canonical⟩

namespace State

/-- A compatible replacement reuses the original realization key by submitting
the canonical evidence to the existing registration interface. Passing the
replacement's physical citation as the selected intent would conflict. -/
public theorem compatible_reuses_registration {Selection : Type*}
    [DecidableEq Parent] [DecidableEq Name] [DecidableEq Producer] [DecidableEq Fact] [DecidableEq Selection]
    (state : State Parent Name Producer Fact)
    (registry : Hydra.Realization.Registration.State Parent Name Selection (Report Parent Name Producer Fact))
    (upper : Nat) (report canonical : Report Parent Name Producer Fact) (selection : Selection)
    (key : Hydra.Completion.Key)
    (fresh : state.receipts report.address = none)
    (known : state.canonical report.logicalKey = some canonical)
    (agrees : canonical.fact = report.fact)
    (valid : state.Valid)
    (different : canonical ≠ report)
    (registered : registry.bindings (canonical.intent selection).origin =
      some ⟨canonical.ordinal, canonical, key⟩) :
    (state.admit report true).1 = .accepted canonical ∧
      registry.ensure upper (canonical.intent selection) = (.registered key, registry) ∧
      registry.ensure upper (report.intent selection) = (.conflict, registry) := by
  refine ⟨(state.admit_compatible report canonical fresh known agrees).1,
    registry.ensure_replay upper (canonical.intent selection) key registered, ?_⟩
  have sameOrigin := (valid.1 _ _ known).1
  have sameIntentOrigin : (canonical.intent selection).origin = (report.intent selection).origin := by
    have sameParent := congrArg Prod.fst sameOrigin
    have sameName := congrArg Prod.snd sameOrigin
    change canonical.parent = report.parent at sameParent
    change canonical.name = report.name at sameName
    simp [Report.intent, sameParent, sameName]
  apply registry.ensure_conflict upper (report.intent selection) ⟨canonical.ordinal, canonical, key⟩
  · rwa [← sameIntentOrigin]
  · exact fun same => different same.2

end State

end Hydra.Evaluation.ShardReportIdentity
