module

public import HydraSystemLaws.Queue.DurableQueue.HeldService
import all HydraSystemLaws.Queue.DurableQueue.HeldService

/-! A coordinator may disappear after observing the cursor but before
its comparison takes effect. Separate that last possible advance from
subsequent work attributable to surviving readers of this cursor. -/

namespace Hydra.Controller.HeldService

open Hydra.Completion DurableQueue.HeldRound

local notation "Ledger" => GrantRecovery.State UInt64 UInt64 String
local notation "Steps" => Relation.ReflTransGen GrantRecovery.State.Step

/-- Count serial comparisons on a shared held cursor from the fault cut
through a protected readback. Identify each actual writer by the actor,
observed revision and joined round that made the comparison. A failed
actor has no observation beyond the fault revision. Every opportunity
after one potentially outstanding advance then has an eligible survivor
submission, even if the winning comparison lost its reply. -/
public theorem survivor_submission {Actor K : Type} [LinearOrder K] {role : Role} {pin : LedgerLineage}
    (target : Grant role pin) (round : Nat → Round role pin)
    (pages : Nat → Array (Grant role pin))
    (ledger : Nat → Ledger) (held : Nat → Set (Key × Authorized.Assignment))
    (anchor : Key × UInt64 → K) (unique : Function.Injective anchor)
    (eligible : Nat → Prop) (marker : Nat → Option String)
    (survivors : Set Actor) (observed : Actor → Nat → Round role pin → Prop)
    (fault hi : Nat) (c : Nat → Comparison) (last : Nat)
    (serial : Comparison.Serial c last)
    (start : fault ≤ (c 0).observed) (readback : (c last).after ≤ hi)
    (stopped : ∀ actor j r, observed actor j r → actor ∉ survivors → j ≤ fault)
    (stored : (ledger fault).records (target.call.key, target.call.operation) =
      some ⟨target.call.request, .granted target.assignment⟩)
    (order : ∀ j, fault ≤ j → j < hi → Steps (ledger j) (ledger (j+1)))
    (writers : ∀ j, fault ≤ j → j < hi →
      (∃ actor, observed actor j (round j)) ∧
      (round j).Compared (pages j) (marker j) (marker (j+1)) ∧
      ∀ g ∈ pages j, (ledger j).records (g.call.key, g.call.operation) =
        some ⟨g.call.request, .granted g.assignment⟩ ∧ (g.call.key, g.assignment) ∈ held j)
    (cut : Nat → Nat) (count : Nat)
    (ordered : Monotone cut) (later : fault < cut 0)
    (room : cut (count+1) ≤ fault + last + 1)
    (windows : ∀ i ≤ count, Opportunity target pages anchor eligible (cut i) (cut (i+1))) :
    (ledger hi).grant target.call.key target.call.operation target.call.request =
      (.recorded (.granted target.assignment), ledger hi) ∧
    ∃ revision : Fin (count+1) → Nat, StrictMono revision ∧
      ∀ i, let j := revision i
        cut i.val ≤ j ∧ j < cut (i.val+1) ∧ j < hi ∧ eligible j ∧
        (∃ actor ∈ survivors, observed actor j (round j)) ∧
        ((round j).Submits (pages j) target ∨ (round j).Interrupted (pages j) target) ∧
        (target.call.key, target.assignment) ∈ held j := by
  have span := serial.covered
  have bound : cut (count+1) ≤ hi := by omega
  have path (j) (left : fault ≤ j) (right : j ≤ hi) : Steps (ledger fault) (ledger j) := by
    induction j, left using Nat.le_induction with
    | base => exact .refl
    | succ j left ih => exact (ih (by omega)).trans (order j left right)
  have final := GrantRecovery.State.records_survive_steps (path hi (by omega) le_rfl) stored
  refine ⟨GrantRecovery.State.replay _ _ _ _ _ final, ?_⟩
  have get (i : Fin (count+1)) : ∃ j, cut i.val ≤ j ∧ j < cut (i.val+1) ∧ j < hi ∧
      eligible j ∧ (∃ actor ∈ survivors, observed actor j (round j)) ∧
      ((round j).Submits (pages j) target ∨ (round j).Interrupted (pages j) target) ∧
      (target.call.key, target.assignment) ∈ held j := by
    have left := later.trans_le (ordered (Nat.zero_le i.val))
    have right := (ordered i.isLt).trans bound
    have first := GrantRecovery.State.records_survive_steps
      (path _ left.le ((ordered (Nat.le_succ _)).trans right)) stored
    obtain ⟨j, lo, high, ready, sent, charged, _⟩ :=
      readback_submission target round pages ledger held anchor unique eligible _ _ marker first
        (fun j a b => order j (left.le.trans a) (b.trans_le right))
        (fun j a b => (writers j (left.le.trans a) (b.trans_le right)).2)
        (windows i.val (Nat.le_of_lt_succ i.isLt))
    obtain ⟨actor, seen⟩ := (writers j (left.le.trans lo) (high.trans_le right)).1
    have survives : actor ∈ survivors := by
      by_contra gone
      exact (left.trans_le lo).not_ge (stopped actor j _ seen gone)
    exact ⟨j, lo, high, high.trans_le right, ready, ⟨actor, survives, seen⟩, sent, charged⟩
  choose revision h using get
  refine ⟨revision, ?_, h⟩
  intro i k lt
  exact (h i).2.1.trans_le ((ordered lt).trans (h k).1)

/-- Actor zero is lost. Reader two loses the same comparison whether
zero's outstanding update or survivor one's update wins. Every actor
observed revision eight and both histories end at nine. The winner
bits describe effects, independently of delivery to those writers. -/
public theorem Comparison.lost_reader :
    let race := fun (winner actor : Fin 3) =>
      if actor = winner then (⟨8, 8, true⟩ : Comparison) else ⟨8, 9, false⟩
    (∀ actor, (race 0 actor).Valid ∧ (race 1 actor).Valid ∧
      (race 0 actor).observed = 8 ∧ (race 1 actor).observed = 8 ∧
      (race 0 actor).after = 9 ∧ (race 1 actor).after = 9) ∧
    race 0 2 = race 1 2 ∧ (race 0 2).won = false ∧ Serial (fun _ => race 0 2) 0 ∧
    (¬ ∃ actor ≠ 0, (race 0 actor).won = true) ∧
    (∃ actor ≠ 0, (race 1 actor).won = true) := by
  intro race
  refine ⟨?_, rfl, rfl, ⟨fun _ _ => Nat.lt_succ_self 8, by simp⟩, ?_, ⟨1, by decide, rfl⟩⟩
  · intro actor
    simp only [race]
    split_ifs <;> simp [Valid, after]
  · rintro ⟨actor, alive, won⟩
    simp [race, alive] at won

end Hydra.Controller.HeldService
