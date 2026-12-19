module

public import HydraWorkerLaws.ExecutionAuthority.Caches
public import HydraWorkerLaws.ExecutionAuthority.Retirement

/-! A managed Revoke can report pending even though another worker has
already consumed this permission. Track the retirement at the journal,
independently of which replies reached the controller. -/

namespace Hydra.Agent.ExecutionAuthority.Caches

open Hydra.Protocol.WorkerControl.Scoped (Origin)

local notation "Token" => ST.Internal.Void IO.RealWorld

variable {Output Decision ι : Type}
    {workers : ι → Worker UInt64 UInt64 String Output Decision}
    {events : ι → Event} {o : Origin}
    {worker : Worker UInt64 UInt64 String Output Decision}
    {s t : Token} {cut : Nat}

/-- The journal effect of this particular deferred Revoke is reflected at
the cut immediately before retirement in the Start permission history.
Matching ledger names and equal IO tokens cannot establish this premise. -/
public def Shared.ReflectsRetirement (history : Shared workers o events)
    (worker : Worker UInt64 UInt64 String Output Decision)
    (launches : Recovery.Journal UInt64 UInt64 String) (s t : Token) (cut : Nat) : Prop :=
  worker.ledgerIdentity = some o.1 → worker.DeferredRevoke o.2 s t →
  ∀ u v, launches.retire o.2.key o.2.dispatch u = .ok .claimed v →
    consumed (history.permission cut)

/-- Exact local actions while the cache remains stale. -/
@[expose] public def StaleReply (event : Event) : Prop :=
  event.action = .bind false .pending ∨
  event.action = .start .pending .unavailable ∨
  event.action = .observe .pending

private theorem stale_suffix (history : Shared workers o events)
    (used : consumed (history.permission cut)) {calls : List ι}
    (later : ∀ i ∈ calls, cut ≤ history.position i)
    (here : ∀ i ∈ calls, workers i = worker)
    (continuous : Continuous worker o .pending (calls.map events)) :
    ∀ i ∈ calls, StaleReply (events i) := by
  induction calls with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨ran, before, tail⟩ := continuous
    have first : StaleReply (events i) := by
      unfold StaleReply
      cases action : (events i).action with
      | observe p =>
        rw [action] at before
        exact .inr (.inr (by rw [show p = .pending from before]))
      | bind inserted p =>
        rw [action] at before
        cases inserted <;> cases p <;> first | exact .inl rfl | cases before
      | start p result =>
        rw [action] at before
        have eq : p = .pending := before
        subst p
        rw [← here i (by simp)] at ran
        have refused := history.stale_pending used (later i (by simp)) ran action
        exact .inr (.inl (by rw [refused]))
    have after : (events i).action.after = .pending := by
      rcases first with h | h | h <;> rw [h] <;> rfl
    rw [after] at tail
    intro j mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact first
    · exact ih (fun k h => later k (List.mem_cons_of_mem _ h))
        (fun k h => here k (List.mem_cons_of_mem _ h)) tail j mem

/-- The exact managed retirement found a claim. Every reflected fresh Start here
must have acquired its permission before the retirement cut, even
if its handoff or reply came later. On this cache a continuous suffix of
Bind, Start and Observe events at or after the cut has only stale replies.
No assertion about physical quiescence or the claim's executor follows. -/
public theorem Shared.after_pending_revoke (history : Shared workers o events)
    {launches journal boundary} (route : worker.RetirementRoute launches journal boundary)
    (pin : worker.ledgerIdentity = some o.1)
    (revoked : worker.revoke o.2 s = .ok (some .pending) t)
    (same : history.ReflectsRetirement worker launches s t cut) :
    worker.DeferredRevoke o.2 s t ∧
    (∃ u v, launches.retire o.2.key o.2.dispatch u = .ok .claimed v) ∧
    (∀ i p, (events i).Ran (workers i) o → (events i).action = .start p .started →
      history.position i < cut) ∧
    ∀ calls : List ι, (∀ i ∈ calls, cut ≤ history.position i) →
      (∀ i ∈ calls, workers i = worker) →
      Continuous worker o .pending (calls.map events) → ∀ i ∈ calls, StaleReply (events i) := by
  have deferred := Worker.revoke_pending revoked
  obtain ⟨u, v, retired⟩ := deferred.claimed route
  have used := same pin deferred u v retired
  refine ⟨deferred, ⟨u, v, retired⟩, ?_, fun _ => stale_suffix history used⟩
  intro i p ran fresh
  exact Nat.lt_of_not_ge fun later => history.excludes used later ran p fresh

end Hydra.Agent.ExecutionAuthority.Caches
