module

public import HydraAuthority.AuthorityPromotion
public import HydraSemantics.FencedCell
import all HydraAuthority.AuthorityPromotion
import Mathlib.Data.List.Induction

/-!
# Withdrawal and handoff of a journal authority

A client can retain a route after the authority withdraws it. Until the
committing resource closes that epoch, the client can still append or
authorize a reply. Closing protects a final applied prefix and excludes
both actions. A reply authorized earlier can still arrive during handoff.
The successor can serve only when its applied history extends the final
protected prefix and the new route is published.
-/

namespace Hydra.AuthorityHandoff

open Hydra.Semantics.FencedCell (Cell)

/-- Admission of new routes and operations arriving on previously issued routes. -/
public inductive Admission where
  /-- Issue routes and admit operations for the current epoch. -/
  | serving
  /-- Withhold new routes while cached routes can still admit operations. -/
  | draining
  /-- Neither a new route nor a cached route conveys admission. -/
  | fenced
  deriving DecidableEq

/-- One authority's journal and the availability of its route. -/
public structure State (Entry : Type*) where
  /-- The journal and its protected observation prefix. -/
  authority : AuthorityPromotion.State Entry
  /-- Where admission stands during a handoff. -/
  admission : Admission

namespace State

variable {Entry : Type*}

/-- The epoch available to a caller acquiring a route now. -/
public def route (state : State Entry) : Option Nat :=
  if state.admission = .serving then some state.authority.writer.epoch else none

/-- Admission rechecked at the committing resource for a previously routed
client. Fresh routing and admission of cached routes have distinct conditions. -/
public def CanUse (state : State Entry) (epoch : Nat) : Prop :=
  state.admission ≠ .fenced ∧ epoch = state.authority.writer.epoch

/-- An externally deliverable reply comes from an admitted applied snapshot. -/
public def CanAuthorize (state : State Entry) (epoch : Nat) (snapshot : List Entry) : Prop :=
  state.CanUse epoch ∧ state.authority.CanServe epoch snapshot

/-- Authorize delivery by protecting the observation while its epoch is admitted. -/
public def authorize (state : State Entry) (epoch : Nat) (snapshot : List Entry)
    (allowed : state.CanAuthorize epoch snapshot) : State Entry :=
  { state with authority := state.authority.protect epoch snapshot allowed.2 }

/-- Close the writer's admission and protect the final applied cut together.
The cut also covers earlier protected replies still in flight. -/
public def close (state : State Entry) (cut : List Entry)
    (allowed : state.authority.CanServe state.authority.writer.epoch cut) : State Entry :=
  ⟨state.authority.protect state.authority.writer.epoch cut allowed, .fenced⟩

/-- Open the new authority at the route publication point. -/
public def publish (state : State Entry) (candidate : Cell (List Entry))
    (allowed : state.authority.CanPromote candidate) : State Entry :=
  ⟨state.authority.promote candidate allowed, .serving⟩

/-- Histories of admission and journal effects. Candidate activation can be
private while the candidate has no authority to serve external operations. -/
public inductive Step : State Entry → State Entry → Prop where
  /-- Stop issuing routes before fencing existing clients. -/
  | withdraw (state : State Entry) (openRoute : state.admission = .serving) :
      Step state { state with admission := .draining }
  /-- Commit an append under the epoch checked at the effect. -/
  | append (state : State Entry) (epoch : Nat) (batch : List Entry) (allowed : state.CanUse epoch) :
      Step state { state with authority := state.authority.append epoch batch }
  /-- Protect an observation before releasing its reply. -/
  | authorize (state : State Entry) (epoch : Nat) (snapshot : List Entry)
      (allowed : state.CanAuthorize epoch snapshot) :
      Step state (state.authorize epoch snapshot allowed)
  /-- Close existing clients' admission at a cut that protects their replies. -/
  | close (state : State Entry) (draining : state.admission = .draining) (cut : List Entry)
      (allowed : state.authority.CanServe state.authority.writer.epoch cut) :
      Step state (state.close cut allowed)
  /-- Publish a newer, covering authority after old admission is closed. -/
  | publish (state : State Entry) (closed : state.admission = .fenced)
      (candidate : Cell (List Entry)) (allowed : state.authority.CanPromote candidate) :
      Step state (state.publish candidate allowed)

private theorem Step.refines {before after : State Entry} (step : Step before after) :
    Relation.ReflTransGen AuthorityPromotion.State.Step before.authority after.authority := by
  cases step with
  | withdraw => exact .refl
  | append epoch batch _ => exact .single (.append _ epoch batch)
  | authorize epoch snapshot allowed => exact .single (.protect _ epoch snapshot allowed.2)
  | close _ cut allowed => exact .single (.protect _ _ cut allowed)
  | publish _ candidate allowed => exact .single (.promote _ candidate allowed)

private theorem append_epoch (before : State Entry) (epoch : Nat) (batch : List Entry)
    (allowed : before.CanUse epoch) :
    (before.authority.append epoch batch).writer.epoch = before.authority.writer.epoch := by
  simp [AuthorityPromotion.State.append, Cell.publish, allowed.2]

/-- The epoch changes only in a publication from a fenced state. A
candidate does not acquire authority during private preparation. -/
public theorem Step.epoch_change_requires_publish {before after : State Entry} (step : Step before after)
    (changed : after.authority.writer.epoch ≠ before.authority.writer.epoch) :
    before.admission = .fenced ∧ after.route = some after.authority.writer.epoch := by
  cases step with
  | withdraw => exact (changed rfl).elim
  | append epoch batch allowed => exact (changed (append_epoch before epoch batch allowed)).elim
  | authorize => exact (changed rfl).elim
  | close => exact (changed rfl).elim
  | publish closed => exact ⟨closed, rfl⟩

/-- Forgetting routing admission gives an allowed history of the existing
journal authority. Withdrawal alone leaves that authority unchanged. -/
public theorem refines {before after : State Entry} (history : Relation.ReflTransGen Step before after) :
    Relation.ReflTransGen AuthorityPromotion.State.Step before.authority after.authority := by
  exact history.trans_induction_on (fun _ => .refl) (fun step => step.refines) (fun _ _ first last => first.trans last)

private theorem Step.prior_admission {before after : State Entry} (step : Step before after)
    {epoch : Nat} (old : epoch ≤ before.authority.writer.epoch) (admitted : after.CanUse epoch) :
    before.CanUse epoch := by
  cases step with
  | withdraw openRoute => simpa [CanUse, openRoute] using admitted.2
  | append epoch' batch allowed =>
    exact ⟨admitted.1, admitted.2.trans (append_epoch before epoch' batch allowed)⟩
  | authorize => exact admitted
  | close => exact False.elim (admitted.1 rfl)
  | publish _ candidate allowed =>
    exact (Nat.not_lt_of_ge old (admitted.2.symm ▸ allowed.1)).elim

/-- An epoch that was fenced cannot again commit or authorize replies in any
later handoff state, even though clients may keep its route. -/
public theorem cached_route_fenced {before after : State Entry} (closed : before.admission = .fenced)
    (history : Relation.ReflTransGen Step before after) :
    ¬ after.CanUse before.authority.writer.epoch := by
  induction history with
  | refl => exact fun admitted => admitted.1 closed
  | tail preceding step ih =>
    have older := (AuthorityPromotion.State.preserves_of_steps (refines preceding)).1
    exact fun admitted => ih (step.prior_admission older admitted)

/-- If each entry up to the served snapshot projects to zero or more
legal transitions, so does the interval between any two of its prefixes. -/
public theorem steps_of_prefix {Model : Type*} {R : Model → Model → Prop}
    {view : List Entry → Model} {xs ys snapshot : List Entry}
    (valid : ∀ l e, l ++ [e] <+: snapshot → Relation.ReflTransGen R (view l) (view (l ++ [e])))
    (earlier : xs <+: ys) (later : ys <+: snapshot) :
    Relation.ReflTransGen R (view xs) (view ys) := by
  obtain ⟨rest, rfl⟩ := earlier
  induction rest using List.reverseRecOn with
  | nil => simp; exact .refl
  | append_singleton rest e ih =>
    rw [← List.append_assoc] at later ⊢
    exact (ih ((List.prefix_append _ _).trans later)).trans (valid _ e later)

/-- A reply authorized before handoff can arrive later. Every later
authoritative snapshot extends the observation authorized by that reply. -/
public theorem authorized_reply_survives {before after : State Entry} {epoch : Nat}
    {snapshot : List Entry} (allowed : before.CanAuthorize epoch snapshot)
    (history : Relation.ReflTransGen Step (before.authorize epoch snapshot allowed) after)
    {laterEpoch : Nat} {laterSnapshot : List Entry}
    (later : after.CanAuthorize laterEpoch laterSnapshot) : snapshot <+: laterSnapshot :=
  AuthorityPromotion.State.served_prefix_of_steps (refines history) later.2

/-- Withdrawal alone cannot fence a cached route. The current epoch can
authorize the protected snapshot both before and after withdrawal. -/
public theorem withdrawal_leaves_cached_route (before : State Entry)
    (openRoute : before.admission = .serving) :
    ∃ after, Step before after ∧ after.route = none ∧
      after.CanAuthorize before.authority.writer.epoch before.authority.protectedLog := by
  refine ⟨{ before with admission := .draining }, .withdraw before openRoute, rfl, ?_⟩
  exact ⟨⟨Admission.noConfusion, rfl⟩, rfl, List.prefix_rfl, before.authority.covers⟩

end State
end Hydra.AuthorityHandoff
