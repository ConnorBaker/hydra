module

public import HydraAuthorityLaws.Execution.GrantAuthorization.Release
public import HydraAuthorityLaws.AuthorityHandoff
import all HydraAuthorityLaws.AuthorityHandoff
import all HydraAuthorityLaws.Execution.GrantAuthorization
import all HydraAuthorityLaws.Execution.GrantAuthorization.Release
public import HydraAuthorityLaws.Execution.GrantRecovery
import all HydraCompletionApi.GrantRecovery
import all HydraCompletionApi.ReservedGrant

/-! Interpret a protected handoff log as grant and release operations
from one initial state. Connect the first fresh grant to a later one
through a full pool, an explicitly supplied release and exact retries. -/

namespace Hydra.GrantAuthorization

open Completion ReservedGrant

variable {Allocation Context Operation Claimant Claim Work : Type*}
  [DecidableEq Allocation] [DecidableEq Operation] [DecidableEq Claimant]
  [DecidableEq Claim] [DecidableEq Work]

local notation "S" => State Allocation Context Operation Claimant Claim Work
local notation "Call" => GrantProposal.Call Operation Claimant (Placement Allocation Claim Work)

variable (slots : Nat)
  (authorized eligible :
    Reservation.State Allocation Context → Reservation.Proposal Allocation (Key × Claimant × Claim) → Prop)
  [DecidableRel authorized] [DecidableRel eligible]

local notation "limit" => (fun (_ : Context) (_ : Unit) => slots)
local notation "charge" => (fun (_ : Context) (_ : Allocation) (_ : Unit) => 1 : Context → Allocation → Unit → Nat)
local notation "Action" => Event Call Allocation
local notation "Writer" => AuthorityHandoff.State Action
local notation "applyEvent" => step limit charge authorized eligible

private theorem records_advance (s : S) (other : Call) :
    Relation.ReflTransGen GrantRecovery.State.Step s.completion
      (applyEvent s (.grant other)).completion := by
  have granted := Relation.ReflTransGen.single
    (GrantRecovery.State.Step.grant s.completion other.key other.operation other.request)
  simp only [step, State.reserveGrant]
  split
  · exact .refl
  · split
    · split <;> exact granted
    · exact .refl

/-- A later authorized snapshot includes the protected grant. Under
independent intervening operations its charge is still present. A release
at this point frees a slot, and exact replay leaves it free. A fresh
one-slot probe then installs its dispatch and fills the pool. Even then,
replaying the old operation leaves the new state intact. -/
public theorem grant_after_handoff (initial : S) (old fresh : Call)
    (first second : Authorized.Assignment) (released : Allocation)
    (before after : Writer) (epoch : Nat) (prior snapshot : List Action)
    (closed : before.admission = .fenced)
    (protectedGrant : before.authority.protectedLog = prior ++ [.grant old])
    (history : Relation.ReflTransGen AuthorityHandoff.State.Step before after)
    (serve : after.CanAuthorize epoch snapshot)
    (issued : let base := prior.foldl applyEvent initial
      base.completion.records (old.key, old.operation) = none ∧
      (base.reserveGrant limit charge authorized eligible old.key old.operation old.request).1 =
        .grant (.recorded (.granted first)))
    (one : old.request.descriptor.allocations = [released])
    (safe : ∀ suffix, snapshot = before.authority.protectedLog ++ suffix →
      ∀ event ∈ suffix, Independent old event)
    (probe : ReleaseProbe slots authorized eligible (snapshot.foldl applyEvent initial)
      released fresh second) :
    let current := snapshot.foldl applyEvent initial
    let free := applyEvent current (.release {released})
    let installed := free.reserveGrant limit charge authorized eligible fresh.key fresh.operation fresh.request
    let retry := fun s : S => s.reserveGrant limit charge authorized eligible old.key old.operation old.request
    ¬after.CanUse before.authority.writer.epoch ∧ before.authority.protectedLog <+: snapshot ∧
    Live (prior.foldl applyEvent initial).reservation.context old first current ∧
    released ∈ current.reservation.held ∧
    retry current = (.grant (.recorded (.granted first)), current) ∧
    free.reservation.held.card + 1 = slots ∧
    retry free = (.grant (.recorded (.granted first)), free) ∧
    installed.1 = .grant (.recorded (.granted second)) ∧
    installed.2.completion.pendingDispatch fresh.key =
      some ⟨fresh.operation, fresh.request.claimant, second, fresh.request.descriptor⟩ ∧
    installed.2.reservation.held.card = slots ∧ released ∉ installed.2.reservation.held ∧
    retry installed.2 = (.grant (.recorded (.granted first)), installed.2) := by
  intro current free installed retry
  have covered := AuthorityPromotion.State.served_prefix_of_steps
    (AuthorityHandoff.State.refines history) serve.2
  obtain ⟨suffix, eq⟩ := covered
  have kept := live_through_history limit charge authorized eligible
    (prior.foldl applyEvent initial) old first suffix issued.1 issued.2 (safe suffix eq.symm)
  have live : Live (prior.foldl applyEvent initial).reservation.context old first current := by
    simpa only [current, ← eq, protectedGrant, List.foldl_append, List.foldl_cons, List.foldl_nil] using kept
  have held : released ∈ current.reservation.held := live.2.2.2 (by simp [one])
  have freed : free.reservation.held = current.reservation.held.erase released :=
    Finset.sdiff_singleton_eq_erase _ _
  have count : free.reservation.held.card + 1 = slots := by
    have pos := Finset.card_pos.mpr ⟨released, held⟩
    rw [freed, Finset.card_erase_of_mem held, ← probe.full]
    exact Nat.sub_add_cancel pos
  have granted : installed.1 = .grant (.recorded (.granted second)) := by
    have result := afterRelease_eq _ _ _ _ _ _ _ probe
    rw [ite_eq_left held] at result
    exact result
  have installedState := free.fresh_grant_installs limit charge authorized eligible
    fresh.key fresh.operation fresh.request second probe.fresh granted
  have record := GrantRecovery.State.records_survive_steps
    (records_advance slots authorized eligible free fresh) (op := (old.key, old.operation)) live.1
  refine ⟨AuthorityHandoff.State.cached_route_fenced closed history, ⟨suffix, eq⟩, live, held,
    current.replay _ _ _ _ _ _ _ _ live.1, count, free.replay _ _ _ _ _ _ _ _ live.1,
    granted, installedState.2, ?_, ?_, installed.2.replay _ _ _ _ _ _ _ _ record⟩
  · obtain ⟨a, ha, unused⟩ := probe.additional
    have absent : a ∉ free.reservation.held := by
      rw [freed]
      exact Finset.notMem_mono (Finset.erase_subset _ _) unused
    unfold installed
    rw [installedState.1]
    simpa [ha, Finset.card_insert_of_notMem absent] using count
  · obtain ⟨a, ha, unused⟩ := probe.additional
    have ne : released ≠ a := fun h => unused (h ▸ held)
    unfold installed
    rw [installedState.1]
    simp [freed, ha, ne]

/-- A writer has applied a release but protected only the preceding grant.
A legal close and publication retain the receipt and pending dispatch
while losing the release. A different request would have succeeded at
the applied state but now encounters a full pool. -/
public theorem unprotected_release :
    let old : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) :=
      ⟨⟨0, 0⟩, false, ⟨false, none, ⟨(), [false], false⟩⟩⟩
    let fresh : GrantProposal.Call Bool Bool (Placement Bool Unit Bool) :=
      ⟨⟨1, 0⟩, true, ⟨true, none, ⟨(), [true], true⟩⟩⟩
    let initial : State Bool Unit Bool Bool Unit Bool :=
      ⟨⟨∅, ()⟩, (GrantRecovery.State.empty.reserve old.key).reserve fresh.key⟩
    let capacity (_ _ : Unit) := (1 : Nat)
    let cost (_ : Unit) (_ : Bool) (_ : Unit) := (1 : Nat)
    let allow (_ : Reservation.State Bool Unit)
        (_ : Reservation.Proposal Bool (Key × Bool × Unit)) := True
    let run := step capacity cost allow allow (Operation := Bool) (Work := Bool)
    let ask := fun s : State Bool Unit Bool Bool Unit Bool =>
      (s.reserveGrant capacity cost allow allow fresh.key fresh.operation fresh.request).1
    ∃ earlier closed later : AuthorityHandoff.State
        (Event (GrantProposal.Call Bool Bool (Placement Bool Unit Bool)) Bool),
      AuthorityHandoff.State.Step earlier closed ∧ AuthorityHandoff.State.Step closed later ∧
      earlier.admission = .draining ∧ closed.admission = .fenced ∧ later.admission = .serving ∧
      earlier.authority.writer.observation = [.grant old, .release {false}] ∧
      earlier.authority.protectedLog = [.grant old] ∧
      later.authority.writer.observation = [.grant old] ∧ later.CanAuthorize 2 [.grant old] ∧
      let applied := earlier.authority.writer.observation.foldl run initial
      let recovered := later.authority.writer.observation.foldl run initial
      applied.completion = recovered.completion ∧
      recovered.completion.records (old.key, old.operation) = some ⟨old.request, .granted 0⟩ ∧
      applied.reservation.held = ∅ ∧ recovered.reservation.held = {false} ∧
      ask applied = .grant (.recorded (.granted 0)) ∧ ask recovered = .reservationRefused := by
  intro old fresh initial capacity cost allow run ask
  let earlier : AuthorityHandoff.State
      (Event (GrantProposal.Call Bool Bool (Placement Bool Unit Bool)) Bool) :=
    ⟨⟨⟨1, [.grant old, .release {false}]⟩, [.grant old], ⟨[.release {false}], rfl⟩⟩, .draining⟩
  let closed := earlier.close [.grant old] ⟨rfl, List.prefix_rfl, earlier.authority.covers⟩
  let later := closed.publish ⟨2, [.grant old]⟩ ⟨by decide, List.prefix_rfl⟩
  exact ⟨earlier, closed, later, .close _ rfl _ _, .publish _ rfl _ _, rfl, rfl, rfl,
    rfl, rfl, rfl,
    ⟨⟨by decide, rfl⟩, rfl, List.prefix_rfl, List.prefix_rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Hydra.GrantAuthorization
