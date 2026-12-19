module

public import HydraAdmission.SharedSubscribers
public import HydraAdmissionLaws.SharedSubscribers
public import HydraAdmissionSQLite.SubscriberController
public import HydraAdmissionSQLiteLaws.Runtime.Subscribers
import all HydraAdmissionSQLite.SubscriberController
import all HydraAdmissionSQLite.Subscribers
import HydraCompletionSQLite.History
import HydraSqlApi.Batch
public import HydraSessions.AuthorityCall.Projection
import all HydraSessions.AuthorityCall
import HydraFoundationProof.WP
import all HydraAdmissionSQLite.SharedRealization
import all HydraAdmission.SharedRealization

/-! Proofs for the typed controller over the direct evidenced SQLite pool. -/

namespace Hydra.Controller.SharedSubscribers

open Completion SharedRealization
open Hydra.WP Std.WP

section
set_option experimental.vcgen true

private theorem bind_ok {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {b : β} {s t : World} :
    (x >>= f) s = .ok b t ↔ ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, u, hx, hf⟩
    rw [EIO.bind_of_ok _ hx, hf]

private theorem bind_error {ε α β : Type} {x : EIO ε α} {f : α → EIO ε β} {e : ε} {s t : World} :
    (x >>= f) s = .error e t ↔ x s = .error e t ∨ ∃ a u, x s = .ok a u ∧ f a u = .error e t := by
  constructor
  · intro h
    apply Triple.of_error h
    vcgen <;> grind
  · rintro (hx | ⟨a, u, hx, hf⟩)
    · rw [EIO.bind_of_error _ hx]
    · rw [EIO.bind_of_ok _ hx, hf]

private theorem pure_apply {ε α : Type} (x : α) (s : World) :
    (pure x : EIO ε α) s = .ok x s := by
  apply Triple.ok_of
  vcgen

private theorem throw_apply {ε α : Type} (e : ε) (s : World) :
    (throw e : EIO ε α) s = .error e s := by
  apply Triple.error_of
  vcgen

private theorem discard_ok {ε α : Type} {x : EIO ε α} {s t : World} :
    (Functor.discard x) s = .ok () t ↔ ∃ a, x s = .ok a t := by
  constructor
  · intro h
    apply Triple.of_ok h
    vcgen
    grind
  · rintro ⟨a, hx⟩
    apply Triple.ok_of
    vcgen <;> grind

end

variable {Credential Receipt Evidence : Type}

namespace Service

variable (controller : Service Credential Receipt Evidence)

local notation "World" => ST.Internal.Void IO.RealWorld

/-- The exact read and guarded write behind a successful held withdrawal.
The write retains issuance and all receipts. Interpreting the query at
commit requires the pinned database and its transaction semantics. -/
public def HeldEdit (attempt : Attempt) (key : Key) (owner : String)
    (old : List (Key × String)) (s t : World) : Prop :=
  let group := controller.group
  ∃ state u,
    group.roster.members = controller.scope.members ∧
    group.roster.execution = controller.scope.call ∧
    group.pool.store.lineage.map (·.identity) = some attempt.history ∧
    group.read s = .ok state u ∧ state.issued ∧
    old = (state.ledger group.roster).reasons state.receipts ∧
    (remove group state key owner).paid = state.paid ∧
    (remove group state key owner).issued ∧
    group.query (heldEdit group attempt state (remove group state key owner)) u = .ok "applied" t

private theorem removed (group : Group) (state : Snapshot) (key : Key) (owner : String) :
    (remove group state key owner).ledger group.roster =
      (state.ledger group.roster).withdraw key owner := by
  simp only [remove, Snapshot.ledger, List.map_map]
  unfold SharedAdmission.Ledger.withdraw
  split <;> simp [Function.comp_def, idOf]

/-- Authentication against the configuration of this trusted service. -/
public def Authenticated (requested : Scope) (credential : Credential) (key : Key)
    (owner : String) : Prop :=
  requested = controller.scope ∧
    controller.policy.authenticate ⟨requested, credential, .withdraw key⟩ = some owner

/-- The caller owns this subscriber generation for this scope. Its
successful conditional edit removes exactly its reasons. A lost reply
does not give this implication in reverse. -/
public theorem withdrawHeld_success {requested : Scope} {credential : Credential} {key : Key}
    {attempt : Attempt} {remaining : List (Key × String)} {s t : World}
    (ok : controller.withdrawHeld requested credential key attempt s = .ok (some remaining) t) :
    attempt = requested.attempt ∧
    ∃ owner old, controller.Authenticated requested credential key owner ∧
      (∃ member ∈ requested.members, member.key = key ∧ member.owner = owner) ∧
      controller.HeldEdit attempt key owner old s t ∧
      remaining = old.filter fun r => decide (r.1 ≠ key) := by
  unfold withdrawHeld at ok
  cases authorized : authorizeHeld controller.policy controller.scope requested credential key attempt with
  | none => rw [authorized] at ok; dsimp only at ok; rw [pure_apply] at ok; cases ok
  | some owner =>
  dsimp only at ok
  rw [authorized] at ok
  dsimp only at ok
  split at ok
  swap; · rw [pure_apply] at ok; cases ok
  rename_i matchesScope
  obtain ⟨state, u, read, rest⟩ := bind_ok.mp ok
  split at rest
  swap; · rw [pure_apply] at rest; cases rest
  rename_i issued
  obtain ⟨reply, _, applied, rest⟩ := bind_ok.mp rest
  split at rest
  swap; · rw [pure_apply] at rest; cases rest
  rw [pure_apply] at rest
  cases rest
  subst reply
  obtain ⟨bound, same, auth, member⟩ := (authorizeHeld_iff ..).mp authorized
  refine ⟨by rw [same]; exact bound, owner,
    (state.ledger controller.group.roster).reasons state.receipts, ⟨same, auth⟩, by rw [same]; exact member, ?_, ?_⟩
  · exact ⟨state, u, matchesScope.1, matchesScope.2.1, matchesScope.2.2, read, issued,
      rfl, rfl, issued, applied⟩
  · rw [removed]
    exact (held_reasons _ _ authorized (state.ledger controller.group.roster) state.receipts matchesScope.1).2

open Hydra.Protocol

/-- A conditional call records the scope, credential, subscriber and exact
attempt together. A miss carries no assertion about current demand. -/
public structure HeldRequest (Credential : Type) where
  /-- Complete scope retained by the caller. -/
  scope : Scope
  /-- Credential for this withdrawal. -/
  credential : Credential
  /-- Subscriber request and generation. -/
  key : Key
  /-- Exact execution observed by the caller. -/
  attempt : Attempt

/-- A positive answer requires the authenticated matching edit, while
a refusal or a stale comparison may return no observation. -/
public def HeldAnswer (q : HeldRequest Credential) (reply : Option (List (Key × String))) : Prop :=
  match reply with
  | none => True
  | some remaining =>
    let ⟨requested, credential, key, attempt⟩ := q
    attempt = requested.attempt ∧
    ∃ owner old, controller.Authenticated requested credential key owner ∧
      (∃ member ∈ requested.members, member.key = key ∧ member.owner = owner) ∧
      (∃ s t, controller.HeldEdit attempt key owner old s t) ∧
      remaining = old.filter fun r => decide (r.1 ≠ key)

/-- Project the completed conditional exchange to the caller of this
service. Exceptions, including lost acknowledgements, have no such reply. -/
public theorem withdrawHeld_projected (q : HeldRequest Credential)
    (old : AuthorityCall.Value (HeldRequest Credential) (Option (List (Key × String))))
    {reply : Option (List (Key × String))} {s t : World}
    (ok : controller.withdrawHeld q.scope q.credential q.key q.attempt s = .ok reply t) :
    AuthorityCall.Projected controller.HeldAnswer q old [.request q, .response reply] := by
  apply AuthorityCall.projected_iff.mpr
  refine ⟨reply, RequestReply.response_trace ?_⟩
  cases reply with
  | none => trivial
  | some remaining =>
    obtain ⟨bound, owner, reasons, auth, member, edit, result⟩ := controller.withdrawHeld_success ok
    exact ⟨bound, owner, reasons, auth, member, ⟨s, t, edit⟩, result⟩


/-- The logical state of one closed roster at a subscriber edit. -/
public structure Cut where
  /-- Full execution, members and withdrawn generations. -/
  ledger : SharedAdmission.Ledger String String UInt64 UInt64 String
  /-- Independent receipts in journal order. -/
  paid : List (Key × String)
  /-- A lease may have escaped once this bit is set. -/
  issued : Bool

private def cut (group : Group) (state : Snapshot) : Cut :=
  ⟨state.ledger group.roster, state.receipts, state.issued⟩

/-- Successful compare and update of the entire subscriber snapshot.
Interpreting this as one commit needs faithful pinned SQLite transactions. -/
public def Applied (group : Group) (before after : Cut) : Prop :=
  ∃ old new s u t, group.read s = .ok old u ∧
    group.query (group.update old new) u = .ok "applied" t ∧
    before = cut group old ∧ after = cut group new

private theorem edit_success {group : Group} {change : Snapshot → Snapshot × α}
    {reply : α} {s t : World} (ok : group.edit change s = .ok reply t) :
    ∃ old, Applied group (cut group old) (cut group (change old).1) ∧ (change old).2 = reply := by
  obtain ⟨⟨reply, source⟩, _, _, final⟩ := bind_ok.mp ok
  rw [pure_apply] at final
  cases final
  obtain ⟨x, y, step⟩ := source
  obtain ⟨old, u, read, write⟩ := bind_ok.mp step
  obtain ⟨answer, _, applied, done⟩ := bind_ok.mp write
  split at done
  · rename_i yes
    rw [pure_apply] at done
    cases done
    exact ⟨old, ⟨_, _, _, _, _, read, by rw [applied, eq_of_beq yes], rfl, rfl⟩, rfl⟩
  · split at done <;> dsimp only at done <;>
      (try rw [pure_apply] at done) <;>
      (try rw [EIO.bind_of_error _ (throw_apply _ _)] at done) <;>
      cases done

/-- The installed controller refers to the members of its authenticated scope. -/
public def Aligned : Prop :=
  controller.group.roster.members = controller.scope.members

/-- The service accepts commands for this policy, exact execution and roster
on the configured history. -/
public def Bound (policy : Policy Credential Receipt) (scope : Scope) : Prop :=
  controller.Aligned ∧ controller.scope = scope ∧ controller.policy = policy ∧
    controller.group.roster.execution = scope.call ∧
    controller.group.pool.store.lineage.map (·.identity) = some scope.history

/-- Admission pins the initial call, roster, policy and pool history.
The configured principal permits interruption of unused work for this
closed group's lifetime. Physical credentials and policy are trusted. -/
public theorem opened_authorized {sqlite database name slots policy executor scope credential s t}
    (ok : openControllerSQLite sqlite database name slots policy executor scope credential s =
      .ok (some controller) t) :
    controller.Bound policy scope ∧
    ∃ principal, policy.authenticate ⟨scope, credential, .register⟩ = some principal ∧
      policy.admit scope principal ∧ policy.interruptUnused scope := by
  unfold openControllerSQLite at ok
  cases h : authorize policy scope ⟨scope, credential, .register⟩ with
  | none => rw [h] at ok; dsimp only at ok; rw [pure_apply] at ok; cases ok
  | some _ =>
  rw [h] at ok
  dsimp only at ok
  obtain ⟨group, _, bound, done⟩ := bind_ok.mp ok
  rw [pure_apply] at done
  cases done
  unfold openGroupSQLite at bound
  let call : Submission := ⟨scope.call.key, 0, ⟨0, none, scope.call.request.descriptor⟩⟩
  cases registered : SharedAdmission.Ledger.register call (scope.members.map (·, scope.call)) with
  | none => erw [registered] at bound; dsimp only at bound; rw [throw_apply] at bound; cases bound
  | some roster =>
  erw [registered] at bound
  have terms : roster.members = scope.members ∧ roster.execution = scope.call := by
    unfold SharedAdmission.Ledger.register at registered
    dsimp only at registered
    split at registered <;> cases registered
    rename_i valid
    have nonempty : scope.members ≠ [] := by
      intro empty
      exact valid.2.1 (by simp [empty])
    obtain ⟨member, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    have admitted := List.all_eq_true.mp valid.2.2.2.2 (member, scope.call)
      (List.mem_map.mpr ⟨member, mem, rfl⟩)
    exact ⟨by simp [Function.comp_def], (of_decide_eq_true admitted).symm⟩
  dsimp only at bound
  repeat' obtain ⟨_, _, _, bound⟩ := bind_ok.mp bound
  rename_i pool _ _
  cases pin : pool.store.lineage with
  | none => rw [pin] at bound; dsimp only at bound; rw [throw_apply] at bound; cases bound
  | some _ =>
  rw [pin] at bound
  dsimp only at bound
  split at bound
  swap; · rw [EIO.bind_of_error _ (throw_apply _ _)] at bound; cases bound
  rename_i history
  obtain ⟨_, _, _, bound⟩ := bind_ok.mp bound
  split at bound
  swap; · rw [EIO.bind_of_error _ (throw_apply _ _)] at bound; cases bound
  rw [pure_apply] at bound; cases bound
  refine ⟨⟨terms.1, rfl, rfl, terms.2, ?_⟩, _, (register_iff ..).mp h⟩
  simp only [Option.all_some, beq_iff_eq] at history
  change pool.store.lineage.map _ = _
  rw [pin, history]
  rfl

/-- Opening an authenticated controller fixes the exact member order. -/
public theorem opened {sqlite database name slots policy executor scope credential s t}
    (ok : openControllerSQLite sqlite database name slots policy executor scope credential s =
      .ok (some controller) t) : controller.Aligned := by
  exact (controller.opened_authorized ok).1.1

/-- One edit of the installed closed roster. -/
public def Edit (before after : Cut) : Prop := Applied controller.group before after

/-- Remaining unpaid, unwithdrawn occurrences at this cut. -/
public def Cut.reasons (state : Cut) := state.ledger.reasons state.paid

/-- Ordinary authenticated withdrawal also works before issuance. The
accepted edit preserves the issue bit and every independent receipt. -/
public theorem withdraw_success {requested : Scope} {credential : Credential} {key : Key}
    {s t : World} (aligned : controller.Aligned)
    (ok : controller.request ⟨requested, credential, .withdraw key⟩ s = .ok true t) :
    ∃ owner before after, controller.Authenticated requested credential key owner ∧
      (∃ member ∈ requested.members, member.key = key ∧ member.owner = owner) ∧
      controller.Edit before after ∧ after.ledger = before.ledger.withdraw key owner ∧
      after.paid = before.paid ∧ after.issued = before.issued ∧
      after.reasons = before.reasons.filter fun r => decide (r.1 ≠ key) := by
  unfold request at ok
  obtain ⟨owner, authorized, applied⟩ := (submit_success_iff ..).mp ok
  obtain ⟨same, auth, member⟩ := (withdraw_iff ..).mp authorized
  change controller.group.withdraw key owner _ = _ at applied
  unfold Group.withdraw at applied
  obtain ⟨state, edit, _⟩ := edit_success applied
  refine ⟨owner, cut controller.group state, cut controller.group (remove controller.group state key owner),
    ⟨same, auth⟩, by rw [same]; exact member, edit, removed .., rfl, rfl, ?_⟩
  have held : authorizeHeld controller.policy controller.scope requested credential key
      controller.scope.attempt = some owner :=
    (authorizeHeld_iff ..).mpr ⟨rfl, same, auth, member⟩
  simp only [Cut.reasons, cut, removed]
  exact (held_reasons _ _ held (state.ledger controller.group.roster) state.receipts aligned).2

/-- A continuation of subscriber edits at one immutable execution. -/
public structure Cut.Extends (before after : Cut) : Prop where
  /-- Execution terms stay fixed. -/
  same : after.ledger.execution = before.ledger.execution
  /-- No late subscriber joins the group. -/
  fixed : after.ledger.members = before.ledger.members
  /-- No generation reopens demand. -/
  withdrawn : before.ledger.withdrawn ⊆ after.ledger.withdrawn
  /-- Every verified receipt survives. -/
  paid : before.paid ⊆ after.paid
  /-- An issued lease remains issued. -/
  issued : before.issued → after.issued

/-- A successful issuance witnesses one particular accepted update, its
live occurrence and the lease for that group's execution. -/
public def Issued (pending : Group.Pending) (before : Cut)
    (lease : Lease (Evidenced.Decision ByteArray) (Evidenced.Observation ByteArray)) : Prop :=
  Applied pending.group before {before with issued := true} ∧
    before.issued = false ∧ (∃ reason, reason ∈ before.reasons) ∧
    lease.key = before.ledger.execution.key ∧ lease.dispatch = pending.group.dispatch ∧
    ∃ s u, pending.group.claimed s = .ok true u

/-- The pending handle cannot return a lease on a failed comparison. -/
public theorem issue_success {pending : Group.Pending} {lease} {s t : World}
    (ok : pending.issue s = .ok (some lease) t) :
    ∃ before, Issued pending before lease := by
  unfold Group.Pending.issue at ok
  obtain ⟨reclaimed, u, observed, rest⟩ := bind_ok.mp ok
  cases reclaimed with
  | none => simp only [] at rest; rw [pure_apply] at rest; cases rest
  | some candidate =>
  dsimp only at rest
  obtain ⟨issued, _, edited, done⟩ := bind_ok.mp rest
  cases issued
  · simp only [Bool.false_eq_true, ↓reduceIte] at done
    obtain ⟨_, _, _, impossible⟩ := bind_ok.mp done
    rw [pure_apply] at impossible
    cases impossible
  simp only [↓reduceIte] at done
  rw [pure_apply] at done
  cases done
  have leaseFields :
      lease.key = pending.group.roster.execution.key ∧
      lease.dispatch = pending.group.dispatch := by
    unfold Pool.reclaimClaimed at observed
    obtain ⟨same, _, _, rest'⟩ := bind_ok.mp observed
    split at rest'
    · obtain ⟨claim, _, _, rest''⟩ := bind_ok.mp rest'
      cases claim with
      | claimed =>
        simp only at rest''
        rw [pure_apply] at rest''
        cases rest''
        exact ⟨rfl, rfl⟩
      | _ =>
        simp only at rest''
        rw [pure_apply] at rest''
        cases rest''
    · rw [pure_apply] at rest'; cases rest'
  have claimedOk : pending.group.claimed s = .ok true u := by
    unfold Group.claimed
    exact (EIO.bind_of_ok _ observed).trans (pure_apply _ u)
  obtain ⟨old, applied, issued⟩ := edit_success edited
  split at issued <;> cases issued
  rename_i check
  rw [ite_eq_left check] at applied
  obtain ⟨fresh, live⟩ := (Group.mayIssue_iff ..).mp check
  exact ⟨cut pending.group old, applied, fresh, live, leaseFields.1, leaseFields.2, _, _, claimedOk⟩

/-- No serialized issue cut can follow the disappearance of the last reason.
This excludes even a handle prepared before the final subscriber edit. -/
public theorem Issued.not_after_empty {pending : Group.Pending} {lease} {before empty : Cut}
    (issued : Issued pending before lease) (later : empty.Extends before)
    (gone : empty.reasons = []) : False :=
  Group.empty_prevents_issue _ _ _ _ _ later.fixed later.withdrawn later.paid gone
    ((Group.mayIssue_iff ..).mpr ⟨issued.2.1, issued.2.2.1⟩)

/-- A read of this group's journal before the unused-claim check. -/
public def ReadCut (group : Group) (before : Cut) (s u : World) : Prop :=
  ∃ state, group.read s = .ok state u ∧ before = cut group state

/-- Once issuance has won, even an empty roster cannot use the
unused-claim path. No effect follows this read in cancelUnused. -/
public theorem cancelUnused_issued {group : Group} {before : Cut} {s u : World}
    (read : ReadCut group before s u) (issued : before.issued) :
    group.cancelUnused s = .ok false u := by
  obtain ⟨state, seen, rfl⟩ := read
  change state.issued = true at issued
  unfold Group.cancelUnused
  refine bind_ok.mpr ⟨_, _, seen, ?_⟩
  simp only [issued, Bool.true_or, ite_true]
  exact pure_apply false u

/-- The resolver passed the commit or replay check. The release may be
a retry. A successful cancellation alone cannot imply a fresh release. -/
public def Settled (group : Group) (decision : Evidenced.Decision ByteArray) (changed : Bool)
    (s t : World) : Prop :=
  let d := group.dispatch
  let key := group.roster.execution.key
  ∃ v result,
    group.pool.store.resolve key d.claimant d.assignment decision s = .ok result v ∧
    (result == .committed || result == .alreadyCommitted) = true ∧
    group.pool.store.release key d.assignment v = .ok changed t

private theorem settled {group : Group} {decision : Evidenced.Decision ByteArray} {s t : World}
    (ok : group.pool.complete group.roster.execution.key group.dispatch decision s = .ok true t) :
    ∃ changed, Settled group decision changed s t := by
  unfold Pool.complete at ok
  obtain ⟨result, u, resolve, done⟩ := bind_ok.mp ok
  split at done
  · rename_i yes
    obtain ⟨_, _, release, last⟩ := bind_ok.mp done
    obtain ⟨changed, released⟩ := discard_ok.mp release
    rw [pure_apply] at last
    cases last
    exact ⟨changed, _, _, resolve, yes, released⟩
  · rw [pure_apply] at done; cases done

private theorem recovered {group : Group} {s t : World}
    {inspect : GrantRecovery.Dispatch UInt64 UInt64 String → IO (Option (Evidenced.Decision ByteArray))}
    (ok : group.pool.recoverCompleted group.roster.execution.key group.roster.execution.request.descriptor
      inspect s = .ok true t) :
    ∃ dispatch decision u v, inspect dispatch u = .ok (some decision) v ∧
      group.pool.complete group.roster.execution.key dispatch decision v = .ok true t := by
  unfold Pool.recoverCompleted at ok
  obtain ⟨grant, _, _, more⟩ := bind_ok.mp ok
  rcases grant with _ | ⟨⟨(_|_)⟩|_|_⟩
  · dsimp only at more; rw [pure_apply] at more; cases more
  · dsimp only at more
    obtain ⟨permission, _, _, more⟩ := bind_ok.mp more
    rcases permission with _ | _ | _ | _ | _
    · dsimp only at more; rw [pure_apply] at more; cases more
    · dsimp only at more; rw [pure_apply] at more; cases more
    · dsimp only at more
      obtain ⟨reply, _, inspected, done⟩ := bind_ok.mp more
      cases reply with
      | none => dsimp only at done; rw [pure_apply] at done; cases done
      | some _ => exact ⟨_, _, _, _, inspected, done⟩
    · dsimp only at more; rw [pure_apply] at more; cases more
    · dsimp only at more
      obtain ⟨reply, _, inspected, done⟩ := bind_ok.mp more
      cases reply with
      | none => dsimp only at done; rw [pure_apply] at done; cases done
      | some _ => exact ⟨_, _, _, _, inspected, done⟩
  · dsimp only at more; rw [pure_apply] at more; cases more
  · dsimp only at more; rw [throw_apply] at more; cases more
  · dsimp only at more; rw [throw_apply] at more; cases more

private theorem recovered_unused {group : Group} {s t : World}
    (ok : group.pool.recoverCompleted group.roster.execution.key group.roster.execution.request.descriptor
      (fun observed => pure (if observed == group.dispatch then some .cancelled else none))
      s = .ok true t) :
    ∃ v changed, Settled group .cancelled changed v t := by
  obtain ⟨dispatch, _, _, _, inspected, done⟩ := recovered ok
  rw [pure_apply] at inspected
  split at inspected <;> cases inspected
  rename_i exactDispatch
  rw [eq_of_beq exactDispatch] at done
  exact ⟨_, settled done⟩

/-- A guarded issue compares a live, unissued snapshot against the exact
held grant and installs the offer without invoking the executor. -/
public def Offered (s t : World) : Prop :=
  let group := controller.group
  ∃ pending u state v, group.prepare s = .ok (some pending) u ∧ group.read u = .ok state v ∧
    state.issued = false ∧ (∃ r, r ∈ (state.ledger group.roster).reasons state.receipts) ∧
    group.query (heldEdit group controller.scope.attempt state
      {state with issued := true, handoff? := some .offered}) v = .ok "applied" t

public theorem offer_success {s t} (ok : controller.offer s = .ok true t) :
    controller.Offered s t := by
  unfold offer at ok
  obtain ⟨pending, u, prepared, rest⟩ := bind_ok.mp ok
  cases pending with
  | none => dsimp only at rest; rw [pure_apply] at rest; cases rest
  | some _ =>
  dsimp only at rest
  obtain ⟨state, v, read, rest⟩ := bind_ok.mp rest
  split at rest
  · rename_i allowed
    obtain ⟨reply, _, applied, done⟩ := bind_ok.mp rest
    rw [pure_apply] at done
    obtain ⟨yes, rfl⟩ := EST.Out.ok.inj done
    obtain ⟨fresh, live⟩ := (Group.mayIssue_iff ..).mp allowed
    exact ⟨_, u, state, v, prepared, read, fresh, live, by rw [applied, eq_of_beq yes]⟩
  · rw [pure_apply] at rest; cases rest

/-- The same history-pinned comparison used by held withdrawals accepts
the offered state and writes only the chosen handoff. The exact query
checks the pending charge, winning grant, claim, terms and whole snapshot. -/
public def Chosen (attempt : Attempt) (winner : Handoff) (s t : World) : Prop :=
  let group := controller.group
  attempt = controller.scope.attempt ∧
  ∃ state u, group.read s = .ok state u ∧ state.issued ∧ state.handoff? = some .offered ∧
    ((winner = .begun ∧ (state.ledger group.roster).reasons state.receipts ≠ []) ∨
      (winner = .prevented ∧
      (state.ledger group.roster).reasons state.receipts = [] ∧
      controller.policy.preventOffered controller.scope)) ∧
    group.query (heldEdit group attempt state {state with handoff? := some winner}) u =
      .ok "applied" t

private theorem compete_success {attempt winner s t}
    (ok : controller.compete attempt winner s = .ok true t) :
    controller.Chosen attempt winner s t := by
  unfold compete at ok
  split at ok
  · rename_i exactAttempt
    obtain ⟨state, u, read, rest⟩ := bind_ok.mp ok
    split at rest
    · rename_i issued
      cases prior : state.handoff? with
      | none => rw [prior] at rest; dsimp only at rest; rw [pure_apply] at rest; cases rest
      | some original =>
      rw [prior] at rest
      dsimp only at rest
      split at rest
      · rename_i chosen
        obtain ⟨reply, _, applied, done⟩ := bind_ok.mp rest
        rw [pure_apply] at done
        obtain ⟨yes, rfl⟩ := EST.Out.ok.inj done
        obtain ⟨rfl, allowed⟩ := (Handoff.choose_iff ..).mp chosen
        exact ⟨exactAttempt, state, u, read, issued, prior, by simpa using allowed,
          by rw [applied, eq_of_beq yes]⟩
      · rw [pure_apply] at rest; cases rest
    · rw [pure_apply] at rest; cases rest
  · rw [pure_apply] at ok; cases ok

/-- A successful prevention is the guarded write alone. It cannot
acknowledge an existing producer or release the reservation. -/
public theorem prevent_success {attempt s t}
    (ok : controller.prevent attempt s = .ok true t) :
    controller.Chosen attempt .prevented s t :=
  controller.compete_success ok

/-- A supervisor can rely on a positive answer only for this attempt's
guarded edit. A negative answer grants no authority to start or settle. -/
public theorem prevent_projected (attempt : Attempt) (old : AuthorityCall.Value Attempt Bool)
    {reply : Bool} {s t : World}
    (ok : controller.prevent attempt s = .ok reply t) :
    AuthorityCall.Projected (fun a b => b = true → ∃ u v, controller.Chosen a .prevented u v)
      attempt old [.request attempt, .response reply] := by
  apply AuthorityCall.projected_iff.mpr
  refine ⟨reply, RequestReply.response_trace ?_⟩
  rintro rfl
  exact ⟨s, t, controller.prevent_success ok⟩

/-- The executor ran only after the creating edit. -/
public def Started (attempt : Attempt) (s t : World) : Prop :=
  ∃ u, controller.Chosen attempt .begun s u ∧ controller.executor.start attempt u = .ok () t

/-- A failure can lose the edit reply itself, or the executor can fail
after winning the handoff. Neither case authorizes a second producer. -/
public def StartError (attempt : Attempt) (s t : World) (e : IO.Error) : Prop :=
  controller.compete attempt .begun s = .error e t ∨
    ∃ u, controller.Chosen attempt .begun s u ∧ controller.executor.start attempt u = .error e t

public theorem beginOffered_error {attempt s t e}
    (failed : controller.beginOffered attempt s = .error e t) :
    controller.StartError attempt s t e := by
  unfold beginOffered at failed
  rcases bind_error.mp failed with edit | ⟨won, u, edit, rest⟩
  · exact .inl edit
  cases won with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at rest; rw [pure_apply] at rest; cases rest
  | true =>
  simp only [↓reduceIte] at rest
  rcases bind_error.mp rest with err | ⟨_, _, _, impossible⟩
  · exact .inr ⟨u, controller.compete_success edit, err⟩
  rw [pure_apply] at impossible
  cases impossible

/-- A positive producer reply requires both the exact creating edit and
the matching executor call, in that order. -/
public theorem beginOffered_success {attempt s t}
    (ok : controller.beginOffered attempt s = .ok true t) :
    controller.Started attempt s t := by
  unfold beginOffered at ok
  obtain ⟨won, u, edit, rest⟩ := bind_ok.mp ok
  cases won with
  | false => simp only [Bool.false_eq_true, ↓reduceIte] at rest; rw [pure_apply] at rest; cases rest
  | true =>
  simp only [↓reduceIte] at rest
  obtain ⟨_, _, started, done⟩ := bind_ok.mp rest
  rw [pure_apply] at done
  cases done
  exact ⟨u, controller.compete_success edit, started⟩

/-- Durable prevention before resolution, followed by the exact release. -/
public def PreventedSettlement (s t : World) : Prop :=
  ∃ state u v changed,
    controller.group.read s = .ok state u ∧ state.issued ∧ state.handoff? = some .prevented ∧
    (state.ledger controller.group.roster).reasons state.receipts = [] ∧
    Settled controller.group .cancelled changed v t

/-- Reconciliation for prevented work consumes durable never-start
evidence for this issued attempt and accepts cancellation before release.
The last release can be a replay. -/
public theorem recoverPrevented_success {s t}
    (ok : controller.recoverPrevented s = .ok true t) :
    controller.PreventedSettlement s t := by
  unfold recoverPrevented at ok
  obtain ⟨state, u, read, rest⟩ := bind_ok.mp ok
  split at rest
  · rename_i checked
    obtain ⟨v, changed, done⟩ := recovered_unused (group := controller.group) rest
    exact ⟨state, u, v, changed, read, checked.1, checked.2.1, checked.2.2, done⟩
  · rw [pure_apply] at rest; cases rest

/-- A successful unused cancellation starts from unissued work with
no live demand and calls the resolver before the exact slot release. -/
public theorem cancelUnused_success {group : Group} {s t : World}
    (ok : group.cancelUnused s = .ok true t) :
    ∃ before u v changed, ReadCut group before s u ∧ before.issued = false ∧
      before.reasons = [] ∧ Settled group .cancelled changed v t := by
  unfold Group.cancelUnused at ok
  obtain ⟨state, u, read, rest⟩ := bind_ok.mp ok
  split at rest
  · rw [pure_apply] at rest; cases rest
  · rename_i guard
    simp at guard
    obtain ⟨v, change, result⟩ : ∃ v changed, Settled group .cancelled changed v t := by
      obtain ⟨_, _, _, after⟩ := bind_ok.mp rest
      split at after
      · obtain ⟨_, _, _, complete⟩ := bind_ok.mp after
        exact recovered_unused complete
      · exact recovered_unused after
    exact ⟨cut group state, u, v, change, ⟨_, read, rfl⟩, guard.1, guard.2, result⟩

/-- If issuance and owner withdrawal both succeed and that edit leaves
no live reason, their order on a protected history is forced. Every
subsequent observation there prevents the unused cancellation path. -/
public theorem last_withdrawal {requested : Scope} {credential : Credential} {key : Key}
    {pending : Group.Pending} {lease} {s t p q : World} (aligned : controller.Aligned)
    (withdrawn : controller.request ⟨requested, credential, .withdraw key⟩ s = .ok true t)
    (issued : pending.issue p = .ok (some lease) q) :
    ∃ owner before after launch, controller.Authenticated requested credential key owner ∧
      (∃ member ∈ requested.members, member.key = key ∧ member.owner = owner) ∧
      controller.Edit before after ∧ Issued pending launch lease ∧
      after.paid = before.paid ∧ after.reasons = before.reasons.filter (fun r => decide (r.1 ≠ key)) ∧
      (after.reasons = [] →
        (after.Extends launch ∨ Cut.Extends {launch with issued := true} before) →
        after.issued ∧ ∀ group later u v, after.Extends later → ReadCut group later u v →
          group.cancelUnused u = .ok false v) := by
  obtain ⟨owner, before, after, auth, member, edit, _, paid, preserved, reasons⟩ :=
    controller.withdraw_success aligned withdrawn
  obtain ⟨launch, started⟩ := issue_success issued
  refine ⟨owner, before, after, launch, auth, member, edit, started, paid, reasons, ?_⟩
  intro gone ordered
  have earlier := ordered.resolve_left fun later => started.not_after_empty later gone
  have won : after.issued = true := preserved.trans (earlier.issued rfl)
  exact ⟨won, fun _ _ _ _ later read => cancelUnused_issued read (later.issued won)⟩

/-- The configured executor observed the exact issued attempt. Its
quiescence and result predicates accepted the same piece of evidence. -/
public def Inspected (attempt : Attempt) (evidence : Evidence) (decision : Evidenced.Decision ByteArray)
    (u v : World) : Prop :=
  attempt = ⟨controller.scope.history, controller.group.roster.execution.key, controller.group.dispatch⟩ ∧
    controller.executor.inspect attempt u = .ok (some evidence) v ∧
    controller.executor.quiescent attempt evidence ∧
    controller.executor.accept attempt evidence = some decision

/-- Evidence for one successful reconciliation, including the release
reply, which may report no change. -/
public def Reconciled (s t : World) : Prop :=
    ∃ before x attempt evidence decision u v changed,
      ReadCut controller.group before s x ∧ before.issued ∧
      controller.Inspected attempt evidence decision u v ∧
      Settled controller.group decision changed v t

/-- Reconciliation cannot use the lack of demand as evidence of a stopped
executor. It must inspect the exact grant before settlement and release. -/
public theorem reconcile_success {s t : World} (ok : controller.reconcile s = .ok true t) :
    controller.Reconciled s t := by
  unfold reconcile Group.recoverCompleted at ok
  obtain ⟨state, x, read, rest⟩ := bind_ok.mp ok
  split at rest
  · rename_i checked
    have issued := (Bool.and_eq_true _ _).mp checked |>.1
    obtain ⟨dispatch, decision, u, v, inspected, done⟩ := recovered rest
    split at inspected
    · rename_i exactDispatch
      have same : dispatch = controller.group.dispatch := eq_of_beq exactDispatch
      subst dispatch
      obtain ⟨reply, _, observed, final⟩ := bind_ok.mp inspected
      rw [pure_apply] at final
      obtain ⟨checked, rfl⟩ := EST.Out.ok.inj final
      obtain ⟨evidence, rfl, stopped, accepted⟩ := (Executor.decision_iff ..).mp checked
      obtain ⟨changed, resolved⟩ := settled done
      exact ⟨cut controller.group state, x, _, evidence, decision, u, _, changed, ⟨_, read, rfl⟩,
        issued, ⟨rfl, observed, stopped, accepted⟩, resolved⟩
    · rw [pure_apply] at inspected; cases inspected
  · rw [pure_apply] at rest; cases rest

/-- Changes to a closed journal. A registration retry, refused issue or
duplicate receipt can leave the cut unchanged. Include committed changes
even when a caller never obtains a reply. -/
public inductive Cut.Step : Cut → Cut → Prop where
  /-- Both withdrawal paths use the same owner filter. -/
  | withdraw (before : Cut) (key : Key) (owner : String) :
      Step before {before with ledger := before.ledger.withdraw key owner}
  /-- A fresh receipt is prepended to the journal. -/
  | receipt (before : Cut) (key : Key) (token : String) :
      Step before {before with paid := (key, token) :: before.paid}
  /-- Only a live reason on the compared snapshot can authorize issuance. -/
  | issue (before : Cut) (allowed : Group.mayIssue before.ledger before.paid before.issued) :
      Step before {before with issued := true}

/-- The three equalities from ordinary withdrawal identify one owner edit. -/
public theorem withdrawal_step {before after : Cut} {key : Key} {owner : String}
    (ledger : after.ledger = before.ledger.withdraw key owner)
    (paid : after.paid = before.paid) (issued : after.issued = before.issued) :
    before.Step after := by
  cases after
  simp only at ledger paid issued
  subst_vars
  exact .withdraw before key owner

/-- A held withdrawal installs the same owner edit as ordinary withdrawal. -/
public theorem HeldEdit.step {controller : Service Credential Receipt Evidence}
    {attempt key owner old s t} (edit : controller.HeldEdit attempt key owner old s t) :
    ∃ before after : Cut, before.reasons = old ∧ before.issued ∧ before.Step after ∧
      after.ledger = before.ledger.withdraw key owner ∧ after.paid = before.paid ∧
      after.issued := by
  obtain ⟨state, _, _, _, _, _, issued, reasons, _, _, _⟩ := edit
  exact ⟨cut controller.group state, cut controller.group (remove controller.group state key owner),
    reasons.symm, issued, withdrawal_step (removed ..) rfl rfl, removed .., rfl, issued⟩

/-- The installed policy accepted one authenticated receipt for an exact
occurrence in this service's scope. -/
public def Verified (requested : Scope) (credential : Credential) (key : Key)
    (token : String) (receipt : Receipt) : Prop :=
  ∃ principal, requested = controller.scope ∧
    controller.policy.authenticate ⟨requested, credential, .acknowledge key token receipt⟩ =
      some principal ∧
    (∃ member ∈ controller.scope.members, member.key = key ∧ member.occurrence = token) ∧
    controller.policy.delivered controller.scope principal key token receipt

/-- A verified receipt leaves both issuance and the roster unchanged.
Replaying a receipt keeps the original list. -/
public theorem receipt_step {requested : Scope} {credential : Credential}
    {key : Key} {token : String} {receipt : Receipt} {s t : World}
    (ok : controller.request ⟨requested, credential, .acknowledge key token receipt⟩ s = .ok true t) :
    controller.Verified requested credential key token receipt ∧
    ∃ before after, controller.Edit before after ∧
      (before = after ∨ after = {before with paid := (key, token) :: before.paid}) ∧
      Relation.ReflTransGen Cut.Step before after := by
  unfold request at ok
  obtain ⟨principal, authorized, applied⟩ := (submit_success_iff ..).mp ok
  refine ⟨⟨principal, (acknowledge_iff ..).mp authorized⟩, ?_⟩
  obtain ⟨reply, _, recorded, done⟩ := bind_ok.mp applied
  cases reply
  · simp only [Bool.false_eq_true, ↓reduceIte] at done
    rw [throw_apply] at done; cases done
  simp only [↓reduceIte] at done
  rw [pure_apply] at done; cases done
  unfold Group.acknowledge at recorded
  obtain ⟨state, edit, result⟩ := edit_success recorded
  split at result <;> cases result
  rename_i yes
  rw [ite_eq_left yes] at edit
  by_cases known : (idOf key, token) ∈ state.paid
  · rw [List.insert_of_mem known] at edit
    exact ⟨_, _, edit, .inl rfl, .refl⟩
  · rw [List.insert_of_not_mem known] at edit
    exact ⟨_, _, edit, .inr rfl, .single (.receipt _ key token)⟩

/-- A returned lease uses the same issue guard as the journal step. -/
public theorem Issued.step {pending : Group.Pending} {before lease}
    (issued : Issued pending before lease) : Cut.Step before {before with issued := true} :=
  .issue before ((Group.mayIssue_iff ..).mpr ⟨issued.2.1, issued.2.2.1⟩)

/-- An empty, unissued journal stays empty and unissued under every
finite sequence of subscriber edits on its protected history. -/
public theorem Cut.unused_through {before after : Cut}
    (empty : before.reasons = []) (unused : before.issued = false)
    (history : Relation.ReflTransGen Cut.Step before after) :
    after.reasons = [] ∧ after.issued = false ∧ before.Extends after := by
  induction history with
  | refl => exact ⟨empty, unused, rfl, rfl, fun _ h => h, fun _ h => h, id⟩
  | tail _ edit ih =>
    obtain ⟨_, unissued, prior⟩ := ih
    have extend {next : Cut} (same : next.ledger.execution = before.ledger.execution)
        (fixed : next.ledger.members = before.ledger.members)
        (withdrawn : before.ledger.withdrawn ⊆ next.ledger.withdrawn)
        (paid : before.paid ⊆ next.paid) (bit : next.issued = false) :
        next.reasons = [] ∧ next.issued = false ∧ before.Extends next := by
      have denied := Group.empty_prevents_issue _ _ _ _ false fixed withdrawn paid empty
      rw [Group.mayIssue_iff] at denied
      refine ⟨?_, bit, same, fixed, withdrawn, paid, by simp [unused]⟩
      exact List.eq_nil_iff_forall_not_mem.mpr fun reason mem => denied ⟨rfl, reason, mem⟩
    cases edit with
    | withdraw key owner =>
      refine extend ?_ ?_ ?_ prior.paid unissued
      all_goals
        dsimp only [SharedAdmission.Ledger.withdraw]
        split <;> first | exact prior.same | exact prior.fixed | exact prior.withdrawn |
          exact List.subset_cons_of_subset _ prior.withdrawn
    | receipt key token =>
      exact extend prior.same prior.fixed prior.withdrawn
        (List.subset_cons_of_subset _ prior.paid) unissued
    | issue allowed =>
      exact False.elim (Group.empty_prevents_issue _ _ _ _ _ prior.fixed prior.withdrawn
        prior.paid empty allowed)

/-- Follow the successful cancellation from its journal read to the
resolver and release. Supply the serialized edits through the effect,
including commits whose replies were lost. -/
public theorem cancelUnused_effect {group : Group} {s t : World}
    (ok : group.cancelUnused s = .ok true t) :
    ∃ before u v changed, ReadCut group before s u ∧ Settled group .cancelled changed v t ∧
      ∀ atEffect, Relation.ReflTransGen Cut.Step before atEffect →
        atEffect.reasons = [] ∧ atEffect.issued = false ∧ before.Extends atEffect := by
  obtain ⟨before, u, v, changed, read, unused, empty, settled⟩ := cancelUnused_success ok
  exact ⟨before, u, v, changed, read, settled, fun _ => Cut.unused_through empty unused⟩

/-- Match the unused cancellation pass in the controller to the exact
attempt named at admission. The raw group interface by itself has no
credentials. -/
public def Cancelled (s t : World) : Prop :=
  controller.group.cancelUnused s = .ok true t

/-- The snapshot read by this controller at the start of unused cancellation. -/
public def Observed (before : Cut) (s u : World) : Prop :=
  ReadCut controller.group before s u

/-- A guarded producer's accepted snapshot contains a concrete reason.
On the closed history that reason was also present at every earlier cut,
including before any intervening payment or withdrawal. -/
public theorem Chosen.begin_live {controller : Service Credential Receipt Evidence}
    {attempt s t} (won : controller.Chosen attempt .begun s t) :
    ∃ before u reason, controller.Observed before s u ∧ before.issued ∧
      reason ∈ before.reasons ∧ ∀ earlier : Cut, earlier.Extends before → reason ∈ earlier.reasons := by
  obtain ⟨_, state, u, read, issued, _, decision, _⟩ := won
  rcases decision with ⟨_, live⟩ | ⟨impossible, _⟩
  · obtain ⟨reason, mem⟩ := List.exists_mem_of_ne_nil _ live
    refine ⟨cut controller.group state, u, reason, ⟨_, read, rfl⟩, issued, mem, ?_⟩
    intro earlier prior
    change reason ∈ (cut controller.group state).reasons at mem
    simp only [Cut.reasons, SharedAdmission.Ledger.reasons, List.mem_filter,
      decide_eq_true_eq, prior.fixed] at mem
    simp only [Cut.reasons, SharedAdmission.Ledger.reasons, List.mem_filter, decide_eq_true_eq]
    exact ⟨mem.1, fun h => mem.2.1 (prior.withdrawn h), fun h => mem.2.2 (prior.paid h)⟩
  · cases impossible

/-- The cancellation resolver and slot release use the same dispatch
and history as this admitted attempt. -/
public def ResolvedUnused (attempt : Attempt) (changed : Bool) (s t : World) : Prop :=
  controller.group.pool.store.lineage.map (·.identity) = some attempt.history ∧
    controller.group.roster.execution.key = attempt.key ∧
    controller.group.dispatch = attempt.dispatch ∧
    Settled controller.group .cancelled changed s t

/-- The admitted policy, fixed terms and cancellation effect refer to
one service. Under complete serialization of edits through the effect,
there was still no reason for this execution and no lease had escaped. -/
public theorem cancelled_authorized {sqlite database name slots policy executor scope credential}
    {a b s t : World}
    (opened : openControllerSQLite sqlite database name slots policy executor scope credential a =
      .ok (some controller) b)
    (cancelled : controller.Cancelled s t) :
    policy.interruptUnused scope ∧
    ∃ before u v changed, controller.Observed before s u ∧
      controller.ResolvedUnused scope.attempt changed v t ∧
      before.ledger.execution = scope.call ∧ before.ledger.members = scope.members ∧
      ∀ atEffect, Relation.ReflTransGen Cut.Step before atEffect →
        atEffect.reasons = [] ∧ atEffect.issued = false ∧ before.Extends atEffect := by
  obtain ⟨⟨aligned, same, _, call, pin⟩, _, _, _, permission⟩ :=
    controller.opened_authorized opened
  obtain ⟨before, u, v, changed, ⟨state, read, rfl⟩, settled, kept⟩ :=
    cancelUnused_effect (group := controller.group) cancelled
  refine ⟨permission, cut controller.group state, u, v, changed, ⟨state, read, rfl⟩,
    ⟨pin, congrArg (·.key) call, ?_, settled⟩, call, ?_, kept⟩
  · unfold Group.dispatch
    rw [call]
    rfl
  · exact (show controller.group.roster.members = controller.scope.members from aligned).trans
      (congrArg (·.members) same)

end Service

end Hydra.Controller.SharedSubscribers
