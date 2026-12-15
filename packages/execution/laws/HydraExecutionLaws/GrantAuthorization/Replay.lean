module

public import HydraAuthority.AuthorityHandoff
public import HydraAuthority.CompletionJournal
public import Mathlib.Order.Filter.AtTopBot.Basic
import all HydraAuthority.AuthorityHandoff
import all HydraAuthority.AuthorityPromotion
import all HydraAuthority.CompletionJournal
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.AuthorizedCompletion

/-! Check which exact grant replays survive every admitted handoff.
An available route and delivery of a reply are separate observations. -/

namespace Hydra.AuthorityHandoff

open Completion GrantRecovery Filter

variable {Operation Claimant Descriptor : Type*}
  [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]

local notation "Writer" => Hydra.AuthorityHandoff.State (Journal.Command Operation Claimant Descriptor)
local notation "Log" => Journal Operation Claimant Descriptor

variable (key : Key) (operation : Operation) (request : Request Claimant Descriptor)
  (receipt : Receipt)

/-- At a fenced cut the protected journal contains this comparison exactly
when replay at every later authorized snapshot yields the receipt without
changing the recovered state. The minimal successor is a possible history. -/
public theorem protected_replay_iff (before : Writer) (closed : before.admission = .fenced) :
    (Journal.recover before.authority.protectedLog).lookupGrantReceipt key operation request =
      some (.recorded receipt) ↔
    ∀ (after : Writer) (epoch : Nat) (snapshot : Log),
      Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step before after →
      after.CanAuthorize epoch snapshot →
      snapshot.recover.grant key operation request = (.recorded receipt, snapshot.recover) := by
  constructor
  · intro saved after epoch snapshot steps auth
    obtain ⟨suffix, rfl⟩ := AuthorityPromotion.State.served_prefix_of_steps
      (Hydra.AuthorityHandoff.State.refines steps) auth.2
    exact GrantRecovery.State.lookupGrantReceipt_agrees_with_replay _ _ _ _
      (GrantRecovery.State.lookupGrantReceipt_survives_steps
        (Journal.steps_of_append _ suffix) key operation request saved)
  · intro all
    let snapshot : Log := before.authority.protectedLog
    let epoch := before.authority.writer.epoch + 1
    let after := before.publish ⟨epoch, snapshot⟩ ⟨Nat.lt_succ_self _, List.prefix_rfl⟩
    have same := all after epoch snapshot (.single (.publish _ closed _ _))
      ⟨⟨(by decide : Admission.serving ≠ .fenced), rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩
    cases found : snapshot.recover.lookupGrantReceipt key operation request with
    | none =>
      have absent := (GrantRecovery.State.lookupGrantReceipt_eq_none_iff ..).mp found
      have stored := GrantRecovery.State.fresh_grant_record _ _ _ request absent
      rw [same] at stored
      exact absurd stored (by simp [absent])
    | some result =>
      have actual := GrantRecovery.State.lookupGrantReceipt_agrees_with_replay _ _ _ _ found
      rw [same] at actual
      exact congrArg some (Prod.mk.inj actual).1.symm

/-- Recurring joint opportunities suffice even when epochs change between
attempts. This describes the comparison at the authorized cut. Transport
and eventual delivery of its reply are separate premises. -/
public theorem recurring_replay (run : Nat → Writer) (cut : Nat)
    (history : ∀ i, Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step (run i) (run (i + 1)))
    (closed : (run cut).admission = .fenced)
    (saved : (Journal.recover (run cut).authority.protectedLog).lookupGrantReceipt key operation request =
      some (.recorded receipt))
    (attempt : Nat → Nat → Log → Prop)
    (joint : ∃ᶠ i in atTop, ∃ epoch snapshot, attempt i epoch snapshot ∧
      (run i).CanAuthorize epoch snapshot) :
    ∃ᶠ i in atTop, ∃ epoch snapshot, attempt i epoch snapshot ∧
      (run i).CanAuthorize epoch snapshot ∧ (run cut).authority.writer.epoch < epoch ∧
      snapshot.recover.grant key operation request = (.recorded receipt, snapshot.recover) := by
  refine (joint.and_eventually (eventually_ge_atTop cut)).mono ?_
  rintro i ⟨⟨epoch, snapshot, tried, served⟩, later⟩
  have steps : Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step (run cut) (run i) := by
    exact Nat.rel_of_forall_rel_succ_of_le
      (Relation.ReflTransGen Hydra.AuthorityHandoff.State.Step) history later
  have le := (AuthorityPromotion.State.preserves_of_steps
    (Hydra.AuthorityHandoff.State.refines steps)).1
  have advanced : (run cut).authority.writer.epoch < epoch := by
    refine Nat.lt_of_le_of_ne (le.trans_eq served.1.2.symm) ?_
    intro same
    exact Hydra.AuthorityHandoff.State.cached_route_fenced closed steps (same.symm ▸ served.1)
  exact ⟨epoch, snapshot, tried, served, advanced,
    (protected_replay_iff key operation request receipt _ closed).mp saved _ _ _ steps served⟩

/-- A successor can repeat the same successful comparison from a shorter
protected prefix. It returns the same assignment but creates a new record. -/
public theorem same_reply_fresh_comparison :
    let key : Key := ⟨0, 0⟩
    let request : Request Unit Unit := ⟨(), none, ()⟩
    let cut : Journal Unit Unit Unit := [.reserve key]
    let full : Journal Unit Unit Unit := cut ++ [.grant key () request]
    let before : Hydra.AuthorityHandoff.State (Journal.Command Unit Unit Unit) :=
      ⟨⟨⟨1, full⟩, cut, List.prefix_append _ _⟩, .fenced⟩
    let after : Hydra.AuthorityHandoff.State (Journal.Command Unit Unit Unit) :=
      ⟨⟨⟨2, cut⟩, cut, List.prefix_rfl⟩, .serving⟩
    before.Step after ∧ after.CanAuthorize 2 cut ∧
      full.recover.lookupGrantReceipt key () request = some (.recorded (.granted 0)) ∧
      cut.recover.lookupGrantReceipt key () request = none ∧
      (cut.recover.grant key () request).1 = .recorded (.granted 0) ∧
      (cut.recover.grant key () request).2 ≠ cut.recover := by
  intro key request cut full before after
  refine ⟨.publish before rfl ⟨2, cut⟩ ⟨by decide, List.prefix_rfl⟩,
    ⟨⟨by decide, rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩,
    rfl, rfl, rfl, ?_⟩
  intro same
  have impossible : some (.recorded (.granted 0) : Result) = none :=
    congrArg (fun state => state.lookupGrantReceipt key () request) same
  cases impossible

end Hydra.AuthorityHandoff
