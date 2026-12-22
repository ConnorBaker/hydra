module

public import HydraEvaluationApi.Prelaunch.Model
public import HydraAuthority.AuthorityPromotion
public import HydraEvaluationApi.Journal
import all HydraAuthority.AuthorityPromotion
import HydraSemantics.FencedCell
import all HydraEvaluationApi.Prelaunch.Model

namespace Hydra.Evaluation.Prelaunch

open Hydra.Evaluator.Journal

variable {Source Outcome : Type} {Id : Type*} [DecidableEq Source]
local notation "Binding" => Option (Winner Source Outcome)

public theorem begin_extends (before : Binding) (source : Source) :
    Extends before (begin before source).2 := by
  rintro winner rfl; cases winner <;> rfl

/-- Creation is the only ordinary begin that can authorize a launch. -/
public theorem begin_created_iff (before : Binding) (source : Source) :
    (begin before source).1 = .created ↔ before = none := by
  rcases before with _ | ⟨_ | _⟩ <;> simp [begin] <;> split <;> simp

private theorem prelaunch_extends [DecidableEq Outcome] (before : Binding) (source : Source) (outcome : Outcome) :
    Extends before (prelaunch before source outcome).2 := by
  rintro winner rfl; cases winner <;> rfl

/-- Both successful responses attest the exact stopped binding. An
ordinary producer cannot justify either response. -/
public theorem prelaunch_won_iff [DecidableEq Outcome] (before : Binding) (source : Source) (outcome : Outcome) :
    ((prelaunch before source outcome).1 = .created ∨
      (prelaunch before source outcome).1 = .replayed) ↔
      (prelaunch before source outcome).2 = some (.stopped source outcome) := by
  rcases before with _ | ⟨_ | ⟨_, _⟩⟩ <;> simp [prelaunch] <;> split <;> simp_all [eq_comm]

variable [DecidableEq Outcome] [DecidableEq Id]

local notation "Command" => Id × Winner Source Outcome

/-- A lost reply, retries, commands on other attempts and conflicts can all
occur in the suffix. They preserve every previously bound winner. -/
private theorem replay_extends (attempt : Id) {earlier later : List Command}
    (extendsLog : earlier <+: later) : Extends (replay attempt earlier) (replay attempt later) := by
  obtain ⟨suffix, rfl⟩ := extendsLog
  intro winner bound
  rw [replay, List.foldl_append]
  apply List.foldlRecOn (motive := fun b => b = some winner) suffix (applyCommand attempt) bound
  intro before retained command _
  unfold applyCommand; split
  · split
    · exact begin_extends _ _ winner retained
    · exact prelaunch_extends _ _ _ winner retained
  · exact retained

private theorem stop_survives (attempt : Id) (source : Source) (outcome : Outcome)
    {past log : List Command} (included : past ++ [(attempt, .stopped source outcome)] <+: log)
    (won : (prelaunch (replay attempt past) source outcome).1 = .created ∨
      (prelaunch (replay attempt past) source outcome).1 = .replayed) :
    replay attempt log = some (.stopped source outcome) :=
  replay_extends attempt included _ (by simpa [replay, List.foldl_append, applyCommand] using (prelaunch_won_iff _ _ _).mp won)

private theorem begin_survives (attempt : Id) (source : Source) {past log : List Command}
    (included : past ++ [(attempt, .producer source)] <+: log)
    (won : (begin (replay attempt past) source).1 = .created) :
    replay attempt log = some (.producer source) := by
  apply replay_extends attempt included
  have empty := (begin_created_iff _ _).mp won
  unfold replay at empty ⊢
  simp [List.foldl_append, applyCommand, empty, begin]

/-- In one committed order a successful prelaunch excludes every launch
permission for this attempt, including an earlier permission whose use
could have been delayed. The bindings need not request the same source. -/
public theorem never_both (attempt : Id) (source delayed : Source) (outcome : Outcome)
    {beforeStop beforeBegin log : List Command}
    (stopIn : beforeStop ++ [(attempt, .stopped source outcome)] <+: log)
    (beginIn : beforeBegin ++ [(attempt, .producer delayed)] <+: log)
    (won : (prelaunch (replay attempt beforeStop) source outcome).1 = .created ∨
      (prelaunch (replay attempt beforeStop) source outcome).1 = .replayed) :
    (begin (replay attempt beforeBegin) delayed).1 ≠ .created := by
  intro created
  cases (stop_survives attempt source outcome stopIn won).symm.trans
    (begin_survives attempt delayed beginIn created)

open AuthorityPromotion
open Hydra.Semantics.FencedCell (Cell)

/-- Every authoritative snapshot after any sequence of appends, protections
and promotions retains the stopped binding. Exact retry recovers it. A
delayed ordinary begin cannot acquire permission for any source. -/
public theorem protected_stop_blocks_launch (attempt : Id) (source : Source) (outcome : Outcome)
    {before after : State Command} {past snapshot : List Command} {epoch : Nat}
    (protectedStop : past ++ [(attempt, .stopped source outcome)] <+: before.protectedLog)
    (won : (prelaunch (replay attempt past) source outcome).1 = .created ∨
      (prelaunch (replay attempt past) source outcome).1 = .replayed)
    (history : Relation.ReflTransGen State.Step before after)
    (served : after.CanServe epoch snapshot) :
    replay attempt snapshot = some (.stopped source outcome) ∧
      (prelaunch (replay attempt snapshot) source outcome).1 = .replayed ∧
      ∀ delayed, (begin (replay attempt snapshot) delayed).1 ≠ .created := by
  rw [stop_survives attempt source outcome (protectedStop.trans (State.served_prefix_of_steps history served)) won]
  simp [prelaunch, begin_created_iff]

end Hydra.Evaluation.Prelaunch
