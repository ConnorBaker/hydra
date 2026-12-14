module

public import HydraDirectoryApi.ExecutorDirectory.Observation
public import HydraWorkerRecovery.ReservationIdentity
public import HydraWorkerRecovery.WorkerInstance
public import Mathlib.Logic.Relation
public import Std.Data.HashMap.Lemmas
import Std.Sync.Mutex

/-! Executor routes for one named reservation history and activation.
The directory supplies observations for admission. A route conveys no
capacity, launch permission, settlement evidence or authentication. -/

namespace Hydra.Controller.ExecutorDirectory

open Hydra.Agent (WorkerInstance)

/-- Pin each directory to one reservation history and worker activation. -/
public abbrev Identity := Hydra.Agent.ReservationIdentity

/-- The configured destination of an evaluator or realization call. -/
public structure Address where
  /-- Exact host name or address accepted by the caller’s transport. -/
  host : String
  /-- Service port in the range 1 through 65535. -/
  port : Nat
  deriving DecidableEq

/-- One provider can register both roles. The journal label belongs to
the evaluation descriptor. Neither role implies an independent budget. -/
public inductive Role where
  /-- An evaluator serving a particular journal for the claimant. -/
  | evaluation (claimant : UInt64) (authority : String)
  /-- A worker serving the claimant’s realization grants. -/
  | realization (claimant : UInt64)
  deriving DecidableEq, Hashable, Repr

/-- The serving lifetime is asserted by the provider. Draining withholds
new admission but keeps the last address for independent recovery checks. -/
public structure Entry (Route : Type) where
  /-- The provider’s identifier for this serving lifetime. -/
  worker : WorkerInstance
  /-- The destination to check against local policy. -/
  route : Route
  /-- Withhold admission while preserving the last advertised route. -/
  draining : Bool

/-- Every successful change consumes the observed revision. Registering
again replaces the route, even when the address has not changed. -/
public inductive Change (Route : Type) where
  /-- Advertise or replace a route and open it for admission. -/
  | register (worker : WorkerInstance) (route : Route)
  /-- Keep the route visible for recovery while withholding new work. -/
  | drain
  /-- Remove the route and retain the new comparison revision. -/
  | withdraw

/-- Retain revisions even for withdrawn roles. Revisions are local to a
single directory history and role. -/
public structure Snapshot (Route : Type) where
  private mk ::
  /-- The reservation history and activation shared by the roles. -/
  identity : Identity
  /-- The revision and optional route for every role previously changed. -/
  private entries : Std.HashMap Role (Nat × Option (Entry Route))

variable {Route : Type}

/-- Begin a fresh history. Never reuse outstanding comparisons after reset. -/
public def Snapshot.empty (id : Identity) : Snapshot Route := ⟨id, {}⟩

/-- The comparison token for a role that may currently be absent. -/
public def Snapshot.revision (s : Snapshot Route) (role : Role) : Nat :=
  (s.entries[role]?.getD (0, none)).1

/-- The last advertised route, including during drain. -/
public def Snapshot.lookup (s : Snapshot Route) (role : Role) : Option (Entry Route) :=
  (s.entries[role]?.getD (0, none)).2

/-- The effect of an accepted change on one role. -/
@[expose] public def Change.next (change : Change Route) (prior : Option (Entry Route)) :
    Option (Option (Entry Route)) :=
  match change with
  | .register worker route => some (some ⟨worker, route, false⟩)
  | .drain => prior.map fun e => some { e with draining := true }
  | .withdraw => prior.map fun _ => none

/-- Compare and change a single role. No entry means no drain or withdrawal. -/
public def Snapshot.apply (s : Snapshot Route) (role : Role) (expected : Nat)
    (change : Change Route) : Option (Snapshot Route) := do
  guard (s.revision role = expected)
  let next ← change.next (s.lookup role)
  return ⟨s.identity, s.entries.insert role (expected + 1, next)⟩

/-- A withdrawal also consumes its revision, preventing an old proposal
from matching on absence when a role leaves and rejoins. -/
public theorem Snapshot.apply_stale (s : Snapshot Route) (role : Role) (expected : Nat)
    (change : Change Route) (stale : s.revision role ≠ expected) :
    s.apply role expected change = none := by
  simp [apply, guard, stale]

variable {s t : Snapshot Route} {role : Role} {expected : Nat} {change : Change Route}

private theorem applied (step : s.apply role expected change = some t) :
    s.revision role = expected ∧ ∃ next, change.next (s.lookup role) = some next ∧
      t = ⟨s.identity, s.entries.insert role (expected + 1, next)⟩ := by
  by_cases h : s.revision role = expected
  · cases v : change.next (s.lookup role) <;> simp [Snapshot.apply, guard, h, v] at step ⊢
    exact step.symm
  · rw [s.apply_stale role expected change h] at step
    contradiction

/-- Only registration can create a missing route. -/
public theorem Snapshot.apply_some_iff (s : Snapshot Route) (role : Role) (expected : Nat)
    (change : Change Route) :
    (∃ t, s.apply role expected change = some t) ↔
      s.revision role = expected ∧
        (match change with | .register .. => True | _ => (s.lookup role).isSome = true) := by
  by_cases h : s.revision role = expected
  · cases change <;> cases v : s.lookup role <;> simp [apply, guard, h, Change.next, v]
  · simp [s.apply_stale role expected change h, h]

/-- Every successful comparison consumes exactly one revision. -/
public theorem Snapshot.revision_apply (step : s.apply role expected change = some t) :
    s.revision role = expected ∧ t.revision role = expected + 1 := by
  obtain ⟨h, _, _, rfl⟩ := applied step
  exact ⟨h, by simp [revision]⟩

/-- Only the requested role changes. The history and activation stay fixed. -/
public theorem Snapshot.lookup_apply (step : s.apply role expected change = some t) :
    t.identity = s.identity ∧ change.next (s.lookup role) = some (t.lookup role) ∧
      ∀ other, role ≠ other → t.lookup other = s.lookup other ∧ t.revision other = s.revision other := by
  obtain ⟨_, _, next, rfl⟩ := applied step
  refine ⟨rfl, by simp [lookup, ← next], ?_⟩
  intro other diff
  simp [lookup, revision, Std.HashMap.getElem?_insert, diff]

/-- Project a named snapshot to the observations available to a caller
of one role. Neither worker identity nor a route is required for absence. -/
@[expose] public def Snapshot.observation (s : Snapshot Route) (role : Role) :
    Observation Identity (Entry Route) :=
  ⟨s.identity, s.revision role, s.lookup role⟩

/-- Every serialized history of accepted changes satisfies the observation
law for each role separately. Changes to other roles can be interleaved. -/
public theorem Snapshot.advances
    (history : Relation.ReflTransGen (fun x y : Snapshot Route =>
      ∃ role revision change, x.apply role revision change = some y) s t) (role : Role) :
    (s.observation role).Advances (t.observation role) := by
  induction history with
  | refl => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | tail _ step ih =>
    obtain ⟨changed, _, _, accepted⟩ := step
    obtain ⟨origin, _, other⟩ := Snapshot.lookup_apply accepted
    refine ih.trans ⟨origin.symm, ?_⟩
    by_cases h : changed = role
    · subst changed
      obtain ⟨old, new⟩ := Snapshot.revision_apply accepted
      right
      simp only [observation, old, new, Nat.lt_succ_self]
    · exact .inl ⟨(other role h).2, (other role h).1⟩

/-- A scope or revision mismatch leaves the directory unchanged. -/
@[expose] public def Snapshot.update (s : Snapshot Route) (id : Identity) (role : Role)
    (expected : Nat) (change : Change Route) : Bool × Snapshot Route :=
  if s.identity = id then
    match s.apply role expected change with
    | some next => (true, next)
    | none => (false, s)
  else (false, s)

/-- Read or conditionally change a role within the identified history.
Conflicts return false. An IO error can leave the outcome unknown. -/
public structure Provider (Route : Type) where
  /-- Observe a consistent set of roles, routes and revisions. -/
  read : IO (Snapshot Route)
  /-- Apply the change only to the specified identity, role and revision. -/
  update : Identity → Role → Nat → Change Route → IO Bool

/-- An atomic provider for callers sharing one process. Outstanding
comparisons cannot be carried over to a different provider. -/
public def Provider.localMemory (initial : Snapshot Route) : IO (Provider Route) := do
  let state ← Std.Mutex.new initial
  return ⟨state.atomically get, fun id role expected change => state.atomically do
    modifyGet fun current => current.update id role expected change⟩

end Hydra.Controller.ExecutorDirectory
