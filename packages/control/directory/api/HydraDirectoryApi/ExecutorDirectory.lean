module

public import HydraDirectoryApi.ExecutorDirectory.Observation
public import HydraFoundationAlgebras.FencedCell
public import HydraWorkerRecovery.ReservationIdentity
public import HydraWorkerRecovery.WorkerInstance
public import Std.Data.ExtTreeMap

/-! Executor routes for one named reservation history and activation.
The directory supplies observations for admission. A route conveys no
capacity, launch permission, settlement evidence or authentication. -/

namespace Hydra.Controller.ExecutorDirectory

open Hydra.Agent (WorkerInstance)
open Hydra.Semantics.FencedCell (VersionedCell)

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

@[expose] public def Role.toProd : Role → UInt64 × Option String
  | .realization claimant => (claimant, none)
  | .evaluation claimant authority => (claimant, some authority)

public theorem Role.toProd_injective : Function.Injective Role.toProd
  | .realization _, .realization _, h => by cases h; rfl
  | .evaluation _ _, .evaluation _ _, h => by cases h; rfl
  | .realization _, .evaluation _ _, h => by cases h
  | .evaluation _ _, .realization _, h => by cases h

section RoleOrd
  attribute [local instance] lexOrd
  public instance : Ord Role := ⟨compareOn Role.toProd⟩
  public instance : Std.TransOrd Role :=
    inferInstanceAs (Std.TransCmp (compareOn Role.toProd))
  public instance : Std.LawfulEqOrd Role where
    eq_of_compare {a b} h :=
      Role.toProd_injective (Std.LawfulEqCmp.eq_of_compare (cmp := compare) (a := a.toProd) (b := b.toProd) h)
    compare_self {a} :=
      Std.ReflCmp.compare_self (cmp := compare) (a := a.toProd)
end RoleOrd

/-- The serving lifetime is asserted by the provider. Draining withholds
new admission but keeps the last address for independent recovery checks. -/
public structure Entry (Route : Type) where
  /-- The provider’s identifier for this serving lifetime. -/
  worker : WorkerInstance
  /-- The destination to check against local policy. -/
  route : Route
  /-- Withhold admission while preserving the last advertised route. -/
  draining : Bool
  deriving DecidableEq

/-- A positive revision paired with the last known entry (or `none` if withdrawn). -/
public structure PosVersioned (Route : Type) where
  /-- Strictly positive revision matching persistent storage invariants. -/
  revision : { r : Nat // 0 < r }
  /-- The last advertised route, including during drain, or `none` if withdrawn. -/
  entry : Option (Entry Route)
  deriving DecidableEq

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
single directory history and role. Backed by extensional `Std.ExtTreeMap`
with strictly positive revisions, so observational equality coincides with `=`. -/
public structure Snapshot (Route : Type) where
  /-- The reservation history and activation shared by the roles. -/
  identity : Identity
  /-- The positive revision and optional route for every role previously changed. -/
  entries : Std.ExtTreeMap Role (PosVersioned Route)
  deriving DecidableEq

variable {Route : Type}

/-- Begin a fresh history. Never reuse outstanding comparisons after reset. -/
@[expose] public def Snapshot.empty (id : Identity) : Snapshot Route := ⟨id, ∅⟩

/-- The comparison token for a role that may currently be absent. -/
public def Snapshot.revision (s : Snapshot Route) (role : Role) : Nat :=
  match s.entries[role]? with
  | none => 0
  | some cell => cell.revision.val

/-- The last advertised route, including during drain. -/
public def Snapshot.lookup (s : Snapshot Route) (role : Role) : Option (Entry Route) :=
  match s.entries[role]? with
  | none => none
  | some cell => cell.entry

/-- Two snapshots agreeing on identity and every role's revision and lookup are equal. -/
public theorem Snapshot.ext_lookup {s t : Snapshot Route}
    (hid : s.identity = t.identity)
    (hlook : ∀ role, s.revision role = t.revision role ∧ s.lookup role = t.lookup role) :
    s = t := by
  cases s with | mk id1 e1 =>
  cases t with | mk id2 e2 =>
  dsimp only at hid; subst hid; congr 1
  apply Std.ExtTreeMap.ext_getElem?; intro role
  obtain ⟨hrev, hent⟩ := hlook role
  simp only [Snapshot.revision, Snapshot.lookup] at hrev hent
  cases h1 : e1[role]? with
  | none =>
    cases h2 : e2[role]? with
    | none => rfl
    | some c2 =>
      rw [h1, h2] at hrev
      exact absurd hrev.symm (Nat.ne_of_gt c2.revision.property)
  | some c1 =>
    cases h2 : e2[role]? with
    | none =>
      rw [h1, h2] at hrev
      exact absurd hrev (Nat.ne_of_gt c1.revision.property)
    | some c2 =>
      rw [h1, h2] at hrev hent
      cases c1; cases c2
      dsimp only at hrev hent
      have hsub := Subtype.ext hrev
      subst hsub hent
      rfl

/-- The effect of an accepted change on one role. -/
@[expose] public def Change.next (change : Change Route) (prior : Option (Entry Route)) :
    Option (Option (Entry Route)) :=
  match change with
  | .register worker route => some (some ⟨worker, route, false⟩)
  | .drain => prior.map fun e => some { e with draining := true }
  | .withdraw => prior.map fun _ => none

/-- Compare and change a single role via `FencedCell.VersionedCell.cas`.
No entry means no drain or withdrawal. -/
public def Snapshot.apply (s : Snapshot Route) (role : Role) (expected : Nat)
    (change : Change Route) : Option (Snapshot Route) := do
  let next ← change.next (s.lookup role)
  let current : VersionedCell (Option (Entry Route)) := ⟨s.revision role, s.lookup role⟩
  let updated ← current.cas expected next
  return ⟨s.identity, s.entries.insert role ⟨⟨expected + 1, Nat.succ_pos _⟩, updated.value⟩⟩

/-- A withdrawal also consumes its revision, preventing an old proposal
from matching on absence when a role leaves and rejoins. -/
public theorem Snapshot.apply_stale (s : Snapshot Route) (role : Role) (expected : Nat)
    (change : Change Route) (stale : s.revision role ≠ expected) :
    s.apply role expected change = none := by
  simp [apply, VersionedCell.cas, stale]

variable {s t : Snapshot Route} {role : Role} {expected : Nat} {change : Change Route}

private theorem applied (step : s.apply role expected change = some t) :
    s.revision role = expected ∧ ∃ next, change.next (s.lookup role) = some next ∧
      t = ⟨s.identity, s.entries.insert role ⟨⟨expected + 1, Nat.succ_pos _⟩, next⟩⟩ := by
  by_cases h : s.revision role = expected
  · cases v : change.next (s.lookup role) <;> simp [Snapshot.apply, VersionedCell.cas, h, v] at step ⊢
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
  · cases change <;> cases v : s.lookup role <;> simp [apply, VersionedCell.cas, h, Change.next, v]
  · simp [s.apply_stale role expected change h, h]

/-- Every successful comparison consumes exactly one revision. -/
public theorem Snapshot.revision_apply (step : s.apply role expected change = some t) :
    s.revision role = expected ∧ t.revision role = expected + 1 := by
  obtain ⟨h, _, _, rfl⟩ := applied step
  exact ⟨h, by simp [revision, Std.ReflCmp.compare_self]⟩

/-- Only the requested role changes. The history and activation stay fixed. -/
public theorem Snapshot.lookup_apply (step : s.apply role expected change = some t) :
    t.identity = s.identity ∧ change.next (s.lookup role) = some (t.lookup role) ∧
      ∀ other, role ≠ other → t.lookup other = s.lookup other ∧ t.revision other = s.revision other := by
  obtain ⟨_, _, next, rfl⟩ := applied step
  refine ⟨rfl, by simp [lookup, Std.ReflCmp.compare_self, ← next], ?_⟩
  intro other diff
  have hne : compare role other ≠ .eq := fun heq => diff (Std.LawfulEqOrd.eq_of_compare heq)
  simp [lookup, revision, Std.ExtTreeMap.getElem?_insert, hne]

/-- Project a named snapshot to the observations available to a caller
of one role. Neither worker identity nor a route is required for absence. -/
@[expose] public def Snapshot.observation (s : Snapshot Route) (role : Role) :
    Observation Identity (Entry Route) :=
  ⟨s.identity, s.revision role, s.lookup role⟩

/-- A scope or revision mismatch leaves the directory unchanged. -/
@[expose] public def Snapshot.update (s : Snapshot Route) (id : Identity) (role : Role)
    (expected : Nat) (change : Change Route) : Bool × Snapshot Route :=
  if s.identity = id then
    match s.apply role expected change with
    | some next => (true, next)
    | none => (false, s)
  else (false, s)

/-- Whether a directory slot at `revision` holding `entry` can be refreshed to
`address` (either a brand-new revision-0 slot or an undrained entry at the same route). -/
@[expose] public def Entry.refreshableAt {Route : Type} [BEq Route] (revision : Nat)
    (entry : Option (Entry Route)) (address : Route) : Bool :=
  match entry with
  | none => revision == 0
  | some e => !e.draining && e.route == address

/-- Whether `role` in `snapshot` can be refreshed to `address`. -/
public def Snapshot.refreshableAt {Route : Type} [BEq Route] (snapshot : Snapshot Route)
    (role : Role) (address : Route) : Bool :=
  Entry.refreshableAt (snapshot.revision role) (snapshot.lookup role) address

/-- Read or conditionally change a role within the identified history.
Conflicts return false. An IO error can leave the outcome unknown. -/
public structure Provider (Route : Type) where
  /-- Observe a consistent set of roles, routes and revisions. -/
  read : IO (Snapshot Route)
  /-- Apply the change only to the specified identity, role and revision. -/
  update : Identity → Role → Nat → Change Route → IO Bool

end Hydra.Controller.ExecutorDirectory
