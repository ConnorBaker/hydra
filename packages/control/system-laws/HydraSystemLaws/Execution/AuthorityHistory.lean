module

public import HydraAuthorityLaws.Execution.ExecutionAuthority
public import HydraAuthorityLaws.Execution.ConcurrentGrants
public import HydraWorkerLaws.RemoteExecution

/-!
# Scoped authority history correspondence

Compose execution-authority safety, remote-execution launch accounting,
closed-route drain evidence, and writer-promotion grant explanations into
one history per shared scope.
-/

namespace Hydra.ExecutionAuthority.Correspondence

open Hydra
open Hydra.Completion
open Hydra.Agent.RemoteExecution (History)
open Hydra.ConcurrentGrants (Invocation)
open Hydra.InvocationHistory (Explains completion receipt_invoked)
open Relation (ReflTransGen)

/-- Along any finite transition sequence starting from a safe authority state,
the safety invariant holds at the endpoint, every finite set of outstanding
attempts fits within current capacity limits, and any step transitioning an
attempt into `active` requires pending phase and full `MayUse` checks
(current assignment, hold, authorization, eligibility, and usable inputs). -/
public theorem scoped_history_safe
    {Context Principal Worker Work Resource : Type*}
    (p : Policy Context Principal Worker Work Resource)
    {s t u v : State Context}
    (path : ReflTransGen (Step p) s t)
    (initial : Safe p s)
    (attempts : Finset Attempt)
    (live : ∀ a ∈ attempts, (t.phase a).outstanding)
    (startStep : Step p u v) (a : Attempt)
    (before : u.phase a ≠ .active) (after : v.phase a = .active) :
    Safe p t ∧
    Capacity.withinCapacity (p.limit t.reservation.context) p.charge attempts ∧
    (u.phase a = .pending ∧ MayUse p u a) :=
  ⟨safe_history p path initial,
   outstanding_capacity p path initial attempts live,
   start_guarded p startStep a before after⟩

/-- Releasing a live attempt's hold in a finite authority trace requires a
prior `confirmQuiescence` transition followed by a `settle` transition from
`.quiescent`. Combined with closed fenced route drain evidence covering the
execution boundary by `byCut`, the physical outstanding inventory is empty at
any later settlement cut `byCut ≤ effect`. -/
public theorem silent_worker_release_requires_quiet
    {Context Principal Worker Work Resource Route PWork : Type*}
    (p : Policy Context Principal Worker Work Resource)
    {s t : State Context} {xs : List (State Context)}
    (steps : List.IsChain (Step p) (s :: xs))
    (last : (s :: xs).getLast? = some t)
    (safe : Safe p s) (a : Attempt)
    (live : (s.phase a).live) (gone : a ∉ t.reservation.held)
    {h : History Route PWork} {byCut effect : Nat}
    (evidence : h.Drain byCut) (later : byCut ≤ effect) :
    (∃ pre u us mid v post,
      s :: xs = pre ++ u :: u.advance a .confirmQuiescence :: us ∧
      (u.phase a).live ∧
      u.advance a .confirmQuiescence :: us = mid ++ v :: v.advance a .settle :: post ∧
      v.phase a = .quiescent) ∧
    (h.actual effect).outstanding = ∅ :=
  ⟨release_after_start p steps last safe a live gone,
   h.quiet evidence effect later⟩

/-- Across a promoted writer step preserving the protected prefix, combining
a pre-promotion explained prefix with a post-promotion explained suffix yields
one complete `Explains` history for the served snapshot, and any exact grant
receipt observed in that recovered journal witnesses an actual `.grant`
invocation in the combined call history. -/
public theorem writer_recovery_preserves_explained_grants
    {Op Worker Work : Type*} [DecidableEq Op] [DecidableEq Worker] [DecidableEq Work]
    {before after : AuthorityPromotion.State (Journal.Command Op Worker Work)}
    {epoch : Nat} {snapshot : Journal Op Worker Work}
    {history later : List (Invocation (Journal.Command Op Worker Work) Journal.Reply)}
    (first : Explains completion .empty history before.protectedLog)
    (steps : ReflTransGen AuthorityPromotion.State.Step before after)
    (read : after.CanServe epoch snapshot)
    (second : Explains completion
      (before.protectedLog.foldl (fun s c => (completion s c).2) .empty)
      later (snapshot.drop before.protectedLog.length))
    (distinct : (history.map Invocation.start).Disjoint (later.map Invocation.start))
    (compatible : ∀ i ∈ history, ∀ j ∈ later, ∀ r ∈ j.reply, i.start ≤ r.1) :
    Explains completion .empty (history ++ later) snapshot ∧
    ∀ (key : Key) (op : Op) (req : GrantRecovery.Request Worker Work)
      (receipt : GrantRecovery.Receipt),
      snapshot.recover.lookupGrantReceipt key op req = some (.recorded receipt) →
      ∃ i ∈ history ++ later, i.call = .grant key op req :=
  let combined := first.served steps read second distinct compatible
  ⟨combined, fun _ _ _ _ seen => receipt_invoked combined seen⟩

/-- From a safe initial cut with empty outstanding inventory, a finite
remote-execution launch trace charges every distinct outstanding run or
permission within capacity, orders an enrolled `Issued` record before any new
physical start (consuming the right), and prevents any released attempt from
being re-granted into `held` in any later extension of the authority history. -/
public theorem distinct_attempts_within_capacity
    {Operation Claimant Descriptor : Type}
    {Context Principal Worker Work Resource Physical : Type*}
    (p : Policy Context Principal Worker Work Resource)
    (bind : Physical → Hydra.Agent.SupervisedExecution.Binding Operation Claimant Descriptor)
    (journal : Attempt → Option (Hydra.Agent.SupervisedExecution.Binding Operation Claimant Descriptor))
    (registered : Hydra.Agent.RemoteExecution.Launch.Cut Context Physical →
      Hydra.Agent.SupervisedExecution.Binding Operation Claimant Descriptor → Prop)
    {s t u : Hydra.Agent.RemoteExecution.Launch.Cut Context Physical}
    (path : ReflTransGen (Hydra.Agent.RemoteExecution.Launch.Move p bind journal registered) s t)
    (empty : s.actual.outstanding = ∅)
    (initial : Safe p s.ledger)
    (runs : Finset Physical)
    (included : (↑runs : Set Physical) ⊆ t.actual.outstanding)
    (move : Hydra.Agent.RemoteExecution.Launch.Move p bind journal registered t u)
    {r : Physical} (started : r ∈ u.actual.live) (first : r ∉ t.actual.live) :
    Set.MapsTo (Hydra.Agent.RemoteExecution.attempt ∘ bind) t.actual.outstanding
      (↑t.ledger.reservation.held) ∧
    Capacity.withinCapacity (p.limit t.ledger.reservation.context)
      (fun x => p.charge (Hydra.Agent.RemoteExecution.attempt (bind x))) runs ∧
    (∃ a b,
      ReflTransGen (Hydra.Agent.RemoteExecution.Launch.Move p bind journal registered) s a ∧
      Hydra.Agent.RemoteExecution.Launch.Move p bind journal registered a b ∧
      Hydra.Agent.RemoteExecution.Launch.Issued p bind journal registered a b r ∧
      ReflTransGen (Hydra.Agent.RemoteExecution.Launch.Move p bind journal registered) b t) ∧
    Guard p t.ledger (Hydra.Agent.RemoteExecution.attempt (bind r)) .start ∧
    r ∉ u.actual.permissions ∧
    ∀ (a : Attempt) (v w : State Context),
      (t.ledger.authority a.1).assignment = some a.2 →
      ReflTransGen (Step p) t.ledger v →
      a ∉ v.reservation.held →
      ReflTransGen (Step p) v w →
      a ∉ w.reservation.held := by
  have cap := Hydra.Agent.RemoteExecution.Launch.capacity path empty initial runs included
  have bef := Hydra.Agent.RemoteExecution.Launch.before_start path empty move started first
  exact ⟨cap.1, cap.2, bef.1, bef.2.1, bef.2.2,
    fun a _ _ issued before gone after => no_regrant p a issued before gone after⟩

end Hydra.ExecutionAuthority.Correspondence
