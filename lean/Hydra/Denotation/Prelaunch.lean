module

public import Hydra.Denotation.AuthorityPromotion
public import Hydra.Evaluator.Journal
import all Hydra.Denotation.AuthorityPromotion
import all Hydra.Denotation.Fencing

/-!
# One producer or an unused-attempt seal

Replay the commands competing for first use of each attempt. A created
ordinary binding confers launch permission. An exact retry only observes
the binding. Success of a prelaunch operation records a zero-report terminal
and a distinct origin in the same decision. An ordinary producer may later
publish an indistinguishable terminal without changing that origin.

Protect the winning command before relying on its result, even when its
reply is lost. Adapters must enforce a single order, fence replaced writers,
and issue launch permission only for ordinary creation. This model does not
establish that a producer which already acquired permission is quiescent.
-/

namespace Hydra.Evaluation.Prelaunch

open Hydra.Evaluator.Journal

/-- The immutable observation established by the first binding operation. -/
public inductive Winner (Source Outcome : Type) where
  /-- An ordinary begin acquired the right to launch, even if it never did. -/
  | producer (source : Source)
  /-- The unused attempt was bound and sealed atomically before any begin. -/
  | stopped (source : Source) (outcome : Outcome)
  deriving DecidableEq

variable {Source Outcome : Type} {Id : Type*}

local notation "Binding" => Option (Winner Source Outcome)

/-- A replacement can fill an unused attempt but must preserve any existing
winner, including its original source and the origin of the terminal. -/
@[expose] public def Extends (before after : Binding) : Prop :=
  ∀ winner, before = some winner → after = some winner

/-- A page exposes a producer's ordinary terminal or the zero-report marker
installed by prelaunch. The page alone does not identify the winner. -/
@[expose] public def terminal (winner : Winner Source Outcome)
    (ordinary : Option (Terminal Outcome)) : Option (Terminal Outcome) :=
  match winner with
  | .producer _ => ordinary
  | .stopped _ outcome => some ⟨0, outcome⟩

variable [DecidableEq Source]

/-- Ordinary begin creates launch permission only for an unused attempt. -/
@[expose] public def begin (before : Binding) (source : Source) : BeginResult × Binding :=
  match before with
  | none => (.created, some (.producer source))
  | some (.producer original) | some (.stopped original _) =>
    (if source = original then .replayed else .conflict, before)

public theorem begin_extends (before : Binding) (source : Source) :
    Extends before (begin before source).2 := by
  rintro winner rfl
  cases winner <;> rfl

/-- Creation is the only ordinary begin that can authorize a launch. -/
public theorem begin_created_iff (before : Binding) (source : Source) :
    (begin before source).1 = .created ↔ before = none := by
  rcases before with _ | ⟨_ | _⟩ <;> simp [begin] <;> split <;> simp

variable [DecidableEq Outcome]

/-- Binding, installing the zero-report seal and recording prelaunch
provenance have a single linearization point. -/
@[expose] public def prelaunch (before : Binding) (source : Source) (outcome : Outcome) :
    PrelaunchResult × Binding :=
  match before with
  | none => (.created, some (.stopped source outcome))
  | some (.producer original) => (if source = original then .occupied else .conflict, before)
  | some (.stopped original result) =>
    (if source = original ∧ outcome = result then .replayed else .conflict, before)

public theorem prelaunch_extends (before : Binding) (source : Source) (outcome : Outcome) :
    Extends before (prelaunch before source outcome).2 := by
  rintro winner rfl
  cases winner <;> rfl

/-- Both successful responses attest the exact stopped binding. An
ordinary producer cannot justify either response. -/
public theorem prelaunch_won_iff (before : Binding) (source : Source) (outcome : Outcome) :
    ((prelaunch before source outcome).1 = .created ∨
      (prelaunch before source outcome).1 = .replayed) ↔
      (prelaunch before source outcome).2 = some (.stopped source outcome) := by
  rcases before with _ | ⟨original | ⟨original, result⟩⟩
  · simp [prelaunch]
  · simp [prelaunch]
    split <;> simp
  · simp [prelaunch]
    split <;> simp_all [eq_comm]

/-- Ordinary and prelaunch decisions with identical terminal projections
still give different answers to an exact prelaunch retry. -/
public theorem same_terminal_different_origin (source : Source) (outcome : Outcome) :
    terminal (.producer source) (some ⟨0, outcome⟩) = terminal (.stopped source outcome) none ∧
      (prelaunch (begin none source).2 source outcome).1 = .occupied ∧
      (prelaunch (prelaunch none source outcome).2 source outcome).1 = .replayed ∧
      (begin (prelaunch none source outcome).2 source).1 = .replayed := by
  simp [terminal, begin, prelaunch]

variable [DecidableEq Id]

local notation "Command" => Id × Winner Source Outcome

/-- A command proposes the indicated winner for this attempt. Replay
computes the committed binding using the same two authority operations. -/
private def applyCommand (attempt : Id) (before : Binding) (command : Command) : Binding :=
  if command.1 = attempt then
    match command.2 with
    | .producer source => (begin before source).2
    | .stopped source outcome => (prelaunch before source outcome).2
  else before

/-- Recover one attempt's decision from the ordered authority journal. -/
public def replay (attempt : Id) (log : List Command) : Binding :=
  log.foldl (applyCommand attempt) none

/-- A lost reply, retries, commands on other attempts and conflicts can all
occur in the suffix. They preserve every previously bound winner. -/
public theorem replay_extends (attempt : Id) {earlier later : List Command}
    (extendsLog : earlier <+: later) : Extends (replay attempt earlier) (replay attempt later) := by
  obtain ⟨suffix, rfl⟩ := extendsLog
  intro winner bound
  rw [replay, List.foldl_append]
  apply List.foldlRecOn (motive := fun b => b = some winner) suffix (applyCommand attempt) bound
  intro before retained command _
  unfold applyCommand
  split
  · split
    · exact begin_extends _ _ winner retained
    · exact prelaunch_extends _ _ _ winner retained
  · exact retained

private theorem stop_survives (attempt : Id) (source : Source) (outcome : Outcome)
    {past log : List Command}
    (included : past ++ [(attempt, .stopped source outcome)] <+: log)
    (won : (prelaunch (replay attempt past) source outcome).1 = .created ∨
      (prelaunch (replay attempt past) source outcome).1 = .replayed) :
    replay attempt log = some (.stopped source outcome) := by
  apply replay_extends attempt included
  simpa [replay, List.foldl_append, applyCommand] using (prelaunch_won_iff _ _ _).mp won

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
  have bound := stop_survives attempt source outcome
    (protectedStop.trans (State.served_prefix_of_steps history served)) won
  rw [bound]
  simp [prelaunch, begin_created_iff]

/-- A protected ordinary creation keeps the attempt occupied across writer
changes, even if the creator crashed before launching or lost its reply. -/
public theorem protected_begin_blocks_stop (attempt : Id) (source : Source)
    {before after : State Command} {past snapshot : List Command} {epoch : Nat}
    (protectedBegin : past ++ [(attempt, .producer source)] <+: before.protectedLog)
    (won : (begin (replay attempt past) source).1 = .created)
    (history : Relation.ReflTransGen State.Step before after)
    (served : after.CanServe epoch snapshot) :
    replay attempt snapshot = some (.producer source) ∧
      (begin (replay attempt snapshot) source).1 = .replayed ∧
      ∀ outcome, (prelaunch (replay attempt snapshot) source outcome).1 = .occupied := by
  have bound := begin_survives attempt source
    (protectedBegin.trans (State.served_prefix_of_steps history served)) won
  rw [bound]
  simp [begin, prelaunch]

/-- A read or refusal that writes nothing leaves the delayed begin free
to acquire permission. Binding another attempt does not close this gap. -/
public theorem empty_read_permits_begin (source : Source) (outcome : Outcome) :
    let log : List (Bool × Winner Source Outcome) := [(true, .stopped source outcome)]
    replay false log = none ∧
      (begin (replay false log) source).1 = .created ∧
      replay false (log ++ [(false, .producer source)]) = some (.producer source) := by
  simp [replay, applyCommand, begin]

/-- The old writer can show a prelaunch win without protecting it.
Even a promotion that fences that writer can then grant the delayed begin. -/
public theorem unprotected_stop_can_disappear (attempt : Id) (source : Source) (outcome : Outcome) :
    let stopped : List Command := [(attempt, .stopped source outcome)]
    let producer : List Command := [(attempt, .producer source)]
    let initial : State Command := ⟨⟨0, []⟩, [], List.prefix_rfl⟩
    let before := initial.append 0 stopped
    let candidate : Fencing.State (List Command) := ⟨1, []⟩
    before.CanServe 0 stopped ∧
      replay attempt stopped = some (.stopped source outcome) ∧
      ∃ allowed : before.CanPromote candidate,
        let after := before.promote candidate allowed
        after.append 0 stopped = after ∧
        (begin (replay attempt after.writer.observation) source).1 = .created ∧
        (after.append 1 producer).CanServe 1 producer ∧
        replay attempt producer = some (.producer source) := by
  intro stopped producer initial before candidate
  have allowed : before.CanPromote candidate := ⟨Nat.zero_lt_succ _, List.prefix_rfl⟩
  exact ⟨⟨rfl, List.nil_prefix, List.prefix_rfl⟩, by simp [stopped, replay, applyCommand, prelaunch],
    allowed, (State.old_epoch_fenced allowed .refl stopped []).1, rfl,
    ⟨rfl, List.nil_prefix, List.prefix_rfl⟩, by simp [producer, replay, applyCommand, begin]⟩

/-- Protect a newly created stop, promote, and serve an extended journal
containing the delayed ordinary begin. Retrying the stop recovers its
original decision despite the missing first reply. -/
public theorem protected_retry_after_promotion (attempt : Id) (source : Source) (outcome : Outcome) :
    let stopped : List Command := [(attempt, .stopped source outcome)]
    let initial : State Command := ⟨⟨0, stopped⟩, [], List.nil_prefix⟩
    let later := stopped ++ [(attempt, .producer source)]
    let candidate : Fencing.State (List Command) := ⟨1, later⟩
    ∃ after : State Command, Relation.ReflTransGen State.Step initial after ∧
      after.writer = candidate ∧ after.CanServe 1 later ∧
      replay attempt later = some (.stopped source outcome) ∧
      (prelaunch (replay attempt later) source outcome).1 = .replayed ∧
      ∀ delayed, (begin (replay attempt later) delayed).1 ≠ .created := by
  intro stopped initial later candidate
  have applied : initial.CanServe 0 stopped := ⟨rfl, List.nil_prefix, List.prefix_rfl⟩
  let covered := initial.protect 0 stopped applied
  have allowed : covered.CanPromote candidate := ⟨Nat.zero_lt_succ _, List.prefix_append _ _⟩
  let after := covered.promote candidate allowed
  have promotion : Relation.ReflTransGen State.Step covered after :=
    .single (.promote _ _ allowed)
  have served : after.CanServe 1 later := ⟨rfl, List.prefix_append _ _, List.prefix_rfl⟩
  exact ⟨after, (Relation.ReflTransGen.single (.protect _ _ _ applied)).trans promotion, rfl, served,
    protected_stop_blocks_launch attempt source outcome (past := []) List.prefix_rfl
      (.inl rfl) promotion served⟩

end Hydra.Evaluation.Prelaunch
