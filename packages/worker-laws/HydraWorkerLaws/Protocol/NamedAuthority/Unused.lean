module

public import HydraWorkerLaws.Protocol.NamedAuthority
public import HydraWorkerLaws.ExecutionAuthority.Caches
import all HydraWorkerLaws.ExecutionAuthority.Caches

/-! The launch evidence needed to settle without contacting a worker.
A journal explanation includes commits hidden by a cut. Each handler that
started a task must account for its own acquisition in that history.
The adapter must identify the exact grant and preserve the retirement
record after release, including across replacement of the worker. -/

namespace Hydra.Protocol.NamedAuthority.Unused

open Hydra.Agent.ExecutionAuthority Hydra.Agent.ExecutionAuthority.Caches
open Hydra.Agent.Recovery (Permission)
open Hydra.Agent.NamedAuthority
open Hydra.Agent.Control (DispatchHandle)
open Hydra.WorkerExecution (Phase StartResult)

variable {Output Decision ι : Type}
  {workers : ι → Worker UInt64 UInt64 String Output Decision}
  {events : ι → Event} {o : WorkerControl.Scoped.Origin} {n : Nat}

/-- Even a hidden acquisition would still be accounted for at retirement.
Only retention of consumption is needed in this direction. -/
public theorem excludes_earlier (history : Shared workers o events)
    (unused : history.permission n = .retiredUnused) {k : Nat} (earlier : k ≤ n) :
    ¬ consumed (history.permission k) := by
  intro used
  have retained : consumed (history.permission n) := by
    clear unused
    induction earlier with
    | refl => exact used
    | step _ ih => exact history.retains _ ih
  simp [unused, consumed] at retained

/-- The second retention law. A retirement of an unused permission
survives every subsequent effect, including the release of the hold. -/
public def RetainsUnused (permission : Nat → Permission) : Prop :=
  ∀ k, permission k = .retiredUnused → permission (k + 1) = .retiredUnused

/-- At a recorded launch row, unused retirement is equivalent to the
absence of a consumed permission anywhere in this history. An absent
row or an unrecorded grant cannot supply this evidence. -/
public theorem recorded_iff (history : Shared workers o events)
    (kept : RetainsUnused history.permission)
    (recorded : consumed (history.permission n) ∨ history.permission n = .retiredUnused) :
    history.permission n = .retiredUnused ↔ ∀ k, ¬ consumed (history.permission k) := by
  constructor
  · intro unused k
    rcases le_total k n with earlier | later
    · exact excludes_earlier history unused earlier
    · have retired : history.permission k = .retiredUnused := by
        induction later with
        | refl => exact unused
        | step _ ih => exact kept _ ih
      simp [retired, consumed]
  · intro never
    exact recorded.resolve_left (never n)

/-- A controller settling against this exact record rules out acquisition
even in an invocation whose handler or reply was lost. -/
public theorem settlement_excludes_claim (history : Shared workers o events)
    (kept : RetainsUnused history.permission)
    (unused : history.permission n = .retiredUnused) (k : Nat) :
    history.permission k ≠ .claimed ∧ history.permission k ≠ .retiredClaimed :=
  not_or.mp ((recorded_iff history kept (.inr unused)).mp unused k)

/-- A fresh launch by any of these handlers would exhibit a matching
acquisition. No order between that handler and retirement is assumed. -/
public theorem settlement_excludes_start (history : Shared workers o events)
    (kept : RetainsUnused history.permission)
    (unused : history.permission n = .retiredUnused)
    {i : ι} (ran : (events i).Ran (workers i) o) (p : Phase) :
    (events i).action ≠ .start p .started := by
  intro fresh
  obtain ⟨u, v, acquired, posted⟩ := Event.handoff ran fresh
  exact (settlement_excludes_claim history kept unused _).1
    (history.reflects i p u v fresh ran acquired posted).2

/-- Even if a cache still reads pending while capacity remains charged,
its completed Start cannot report either a fresh or an existing launch. -/
public theorem pending_unavailable (history : Shared workers o events)
    (kept : RetainsUnused history.permission)
    (unused : history.permission n = .retiredUnused)
    {i : ι} (ran : (events i).Ran (workers i) o) {reply : StartResult}
    (pending : (events i).action = .start .pending reply) :
    reply = .unavailable := by
  cases reply with
  | unavailable => rfl
  | started => exact (settlement_excludes_start history kept unused ran _ pending).elim
  | existing =>
    obtain ⟨_, _, result⟩ := ran
    rw [pending] at result
    exact (Worker.pending_not_existing result.2 _ result.1).elim

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Classify the launch record read by the named worker service for a release, including
a replay. Controller-local SQLite settlement needs its own correspondence.
The adapter must place this read on the protected history for
the configured origin. A consumed record still requires separate physical
evidence. The release Boolean cannot select the unused branch. -/
public theorem release_cases {route submitted : Route} {handle : DispatchHandle}
    {observe : IO (String × Option String)} {ledger : Completion.ReservedStore}
    {direct : Agent.Recovery.DirectJournal} {s t : Token} {released : Bool}
    (history : Shared workers (route.history, handle) events)
    (kept : RetainsUnused history.permission)
    (delivered : Delivered (serve route observe ledger direct) s t
      (submitted, .release handle) (.release released))
    (reflects : ∀ u v p, observe s = .ok (route.history, some route.scope) u →
      direct.journal.read handle.key handle.dispatch u = .ok p v →
      ∃ k, history.permission k = p) :
    submitted = route ∧ direct.scope = route.scope ∧ handle.dispatch.claimant = route.claimant ∧
    ∃ u v k, observe s = .ok (route.history, some route.scope) u ∧
      direct.journal.read handle.key handle.dispatch u = .ok (history.permission k) v ∧
      ledger.release handle.key handle.dispatch.assignment v = .ok released t ∧
      (consumed (history.permission k) ∨
        (history.permission k = .retiredUnused ∧ ∀ j, ¬ consumed (history.permission j))) := by
  obtain ⟨matched, scope, claimant, u, v, p, observed, read, allowed, release⟩ :=
    served_release delivered
  obtain ⟨k, rfl⟩ := reflects u v p observed read
  refine ⟨matched, scope, claimant, u, v, k, observed, read, release, ?_⟩
  rcases allowed with used | retired | unused
  · exact .inl (.inl used)
  · exact .inl (.inr retired)
  · exact .inr ⟨unused, (recorded_iff history kept (.inr unused)).mp unused⟩

/-- A journal retaining all consumption can still forget unused retirement.
Reading the original row and acquiring on a replacement history violates
the second law even if every subsequent read retains that acquisition. -/
public theorem split_history :
    ∃ p : Nat → Permission, (∀ k, consumed (p k) → consumed (p (k + 1))) ∧
      p 0 = .retiredUnused ∧ p 1 = .unrecorded ∧ p 2 = .claimed ∧ ¬ RetainsUnused p := by
  refine ⟨fun k => match k with
    | 0 => .retiredUnused
    | 1 => .unrecorded
    | _ => .claimed, ?_, rfl, rfl, rfl, fun kept => by cases kept 0 rfl⟩
  intro k
  match k with
  | 0 | 1 => simp [consumed]
  | _ + 2 => exact fun _ => .inl rfl

/-- Keeping every unused retirement cannot repair a forgotten claim.
A worker may still hold a fresh reply from before that retirement. -/
public theorem forgotten_claim :
    ∃ p : Nat → Permission, RetainsUnused p ∧
      p 0 = .unrecorded ∧ p 1 = .claimed ∧ p 2 = .retiredUnused ∧
      ¬ (∀ k, consumed (p k) → consumed (p (k + 1))) := by
  refine ⟨fun k => match k with
    | 0 => .unrecorded
    | 1 => .claimed
    | _ => .retiredUnused, ?_, rfl, rfl, rfl, ?_⟩
  · intro k
    match k with
    | 0 | 1 => simp
    | _ + 2 => exact fun _ => rfl
  · intro keeps
    have used := keeps 1 (.inl rfl)
    simp [consumed] at used

end Hydra.Protocol.NamedAuthority.Unused
