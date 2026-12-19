module

public import HydraWorkerLaws.RemoteExecution
import all HydraAuthorityLaws.Execution.ExecutionAuthority
import all HydraAuthority.WorkerRecovery
import all HydraAuthority.WorkerExecution

/-! Count independent launches, including committed rights with no reply.
One physical occurrence includes its delegated work. Order each issue and
start separately in the common authority history across all routes. -/

namespace Hydra.Agent.RemoteExecution.Launch

open WorkerRecovery WorkerExecution SupervisedExecution
open Hydra.ExecutionAuthority (Attempt Policy State Step Guard Safe)

variable {Operation Claimant Descriptor : Type}
    {Context Principal Worker Work Resource Physical : Type*}

/-- A cut across the authority and every route, including old endpoints. -/
public structure Cut (Context Physical : Type*) where
  /-- Shared assignments, holds and worker phases. -/
  ledger : State Context
  /-- All independent runs and unused launch rights. -/
  actual : Inventory Physical

variable (p : Policy Context Principal Worker Work Resource)
    (bind : Physical → Binding Operation Claimant Descriptor)
    (journal : Attempt → Option (Binding Operation Claimant Descriptor))
    (registered : Cut Context Physical → Binding Operation Claimant Descriptor → Prop)

/-- The route was enrolled before issue and the protected record matches
the binding. The adapter must justify persistence of that record. -/
public structure Issued (s t : Cut Context Physical) (r : Physical) : Prop where
  /-- A new physical launch right. -/
  right : r ∈ t.actual.permissions
  /-- It was previously absent. -/
  fresh : r ∉ s.actual.permissions
  /-- A registered route for the full binding at issue. -/
  enrolled : registered s (bind r)
  /-- The retained evidence binds the occurrence to the exact grant. -/
  recorded : journal (attempt (bind r)) = some (bind r)
  /-- Check the reservation and current authority at issue. -/
  allowed : Guard p s.ledger (attempt (bind r)) .begin
  /-- Install the pending phase. -/
  pending : t.ledger.phase (attempt (bind r)) = .pending

/-- Project each effect at the execution boundary. Observations and
refusals with no effect can be omitted. -/
public structure Move (s t : Cut Context Physical) : Prop where
  /-- A single checked transition in the common authority. -/
  step : Step p s.ledger t.ledger
  /-- Serialize issue even when two names address different executors. -/
  issue : ∃ selected : Option Physical, ∀ r ∈ t.actual.permissions,
    r ∉ s.actual.permissions → selected = some r ∧ Issued p bind journal registered s t r
  /-- No retained right remains exercisable after use or revocation. -/
  pending : ∀ r ∈ s.actual.permissions, r ∈ t.actual.permissions →
    t.ledger.phase (attempt (bind r)) = .pending
  /-- A new physical action exercises its own previously issued right. -/
  start : ∀ r ∈ t.actual.live, r ∉ s.actual.live →
    r ∈ s.actual.permissions ∧ t.ledger.phase (attempt (bind r)) = .active
  /-- No surviving action has been confirmed quiet. -/
  running : ∀ r ∈ s.actual.live, r ∈ t.actual.live → (t.ledger.phase (attempt (bind r))).live

/-- Every outstanding occurrence has a unique allocation, a matching
protected identity and an appropriate worker phase. -/
public structure Aligned (s : Cut Context Physical) : Prop where
  /-- Overlapping independent occurrences cannot share a slot. -/
  distinct : Set.InjOn (attempt ∘ bind) s.actual.outstanding
  /-- Recover the exact protected occurrence and dispatch. -/
  bound : ∀ r ∈ s.actual.outstanding, journal (attempt (bind r)) = some (bind r)
  /-- Every exercisable right still has its pending phase. -/
  pending : ∀ r ∈ s.actual.permissions, s.ledger.phase (attempt (bind r)) = .pending
  /-- Active descendants count even while stopping. -/
  running : ∀ r ∈ s.actual.live, (s.ledger.phase (attempt (bind r))).live

variable {p bind journal registered} {s t u : Cut Context Physical} {r q : Physical}

public theorem Aligned.covers (ok : Aligned bind journal s) :
    ∀ r ∈ s.actual.outstanding, (s.ledger.phase (attempt (bind r))).outstanding := by
  rintro r (h|h)
  · exact Or.inl (ok.running r h)
  · exact Or.inr (ok.pending r h)

private theorem Move.classify (m : Move p bind journal registered s t)
    (h : r ∈ t.actual.outstanding) :
    r ∈ s.actual.outstanding ∨ Issued p bind journal registered s t r := by
  obtain active|pending := h
  · by_cases old : r ∈ s.actual.live
    · exact .inl (.inl old)
    · exact .inl (.inr (m.start r active old).1)
  · by_cases old : r ∈ s.actual.permissions
    · exact .inl (.inr old)
    · obtain ⟨_, fresh⟩ := m.issue
      exact .inr (fresh r pending old).2

private theorem Issued.separate (issued : Issued p bind journal registered s t r)
    (ok : Aligned bind journal s) (old : q ∈ s.actual.outstanding) :
    attempt (bind r) ≠ attempt (bind q) := by
  intro same
  have held : s.ledger.phase (attempt (bind r)) = .held := issued.allowed.1
  rw [same] at held
  have h := ok.covers q old
  simp [held, Phase.outstanding, Phase.live] at h

/-- A new permission cannot collide with an earlier charge, even when
the old route is being replaced in the same transition. -/
public theorem Move.aligned (m : Move p bind journal registered s t)
    (ok : Aligned bind journal s) : Aligned bind journal t := by
  constructor
  · intro r hr q hq same
    rcases m.classify hr with a|a <;> rcases m.classify hq with b|b
    · exact ok.distinct a b same
    · exact (b.separate ok a same.symm).elim
    · exact (a.separate ok b same).elim
    · obtain ⟨_, one⟩ := m.issue
      exact Option.some.inj ((one r a.right a.fresh).1.symm.trans (one q b.right b.fresh).1)
  · intro r hr
    rcases m.classify hr with a|a
    · exact ok.bound r a
    · exact a.recorded
  · intro r hr
    by_cases old : r ∈ s.actual.permissions
    · exact m.pending r old hr
    · obtain ⟨_, one⟩ := m.issue
      exact (one r hr old).2.pending
  · intro r hr
    by_cases old : r ∈ s.actual.live
    · exact m.running r old hr
    · rw [(m.start r hr old).2]
      trivial

variable (path : Relation.ReflTransGen (Move p bind journal registered) s t)
    (empty : s.actual.outstanding = ∅)
include path empty

/-- Every finite prefix preserves alignment and projects to a checked
authority history. Recovery must include the preceding history. -/
public theorem aligned : Aligned bind journal t ∧
    Relation.ReflTransGen (Step p) s.ledger t.ledger := by
  induction path with
  | refl =>
    have absent : ∀ x, x ∉ s.actual.outstanding := by simp [empty]
    exact ⟨⟨fun _ h => (absent _ h).elim, fun _ h => (absent _ h).elim,
      fun _ h => (absent _ (.inr h)).elim, fun _ h => (absent _ (.inl h)).elim⟩, .refl⟩
  | tail _ m ih => exact ⟨m.aligned ih.1, ih.2.tail m.step⟩

/-- An earlier enrollment and issue under the exact identity precede
the new physical action. Authority is checked again at the action itself
and the original right is consumed, even if no reply arrives. -/
public theorem before_start (move : Move p bind journal registered t u)
    (started : r ∈ u.actual.live) (first : r ∉ t.actual.live) :
    (∃ a b, Relation.ReflTransGen (Move p bind journal registered) s a ∧
      Move p bind journal registered a b ∧ Issued p bind journal registered a b r ∧
      Relation.ReflTransGen (Move p bind journal registered) b t) ∧
    Guard p t.ledger (attempt (bind r)) .start ∧ r ∉ u.actual.permissions := by
  obtain ⟨right, active⟩ := move.start r started first
  have pending := (aligned path empty).1.pending r right
  refine ⟨?_, Hydra.ExecutionAuthority.start_guarded p move.step _
    (by simp [pending]) active, fun retained => ?_⟩
  · clear pending started first active move
    induction path with
    | refl =>
      have member : r ∈ s.actual.outstanding := .inr right
      simp [empty] at member
    | @tail a b prior m ih =>
      by_cases old : r ∈ a.actual.permissions
      · obtain ⟨a, b, prefixPath, issue, recorded, post⟩ := ih old
        exact ⟨a, b, prefixPath, issue, recorded, post.tail m⟩
      · obtain ⟨_, one⟩ := m.issue
        exact ⟨_, _, prior, m, (one r right old).2, .refl⟩
  · have remains := move.pending r right retained
    simp [active] at remains

/-- Count any finite collection of independent runs or permissions once
each, regardless of agreement on names, descriptors or logical work. -/
public theorem capacity (initial : Safe p s.ledger) (runs : Finset Physical)
    (included : (↑runs : Set Physical) ⊆ t.actual.outstanding) :
    Set.MapsTo (attempt ∘ bind) t.actual.outstanding (↑t.ledger.reservation.held) ∧
    Capacity.withinCapacity (p.limit t.ledger.reservation.context)
      (fun r => p.charge (attempt (bind r))) runs := by
  obtain ⟨ok, steps⟩ := aligned path empty
  exact charged p steps initial bind t.actual runs included ok.distinct ok.covers

/-- Two exact samples at one cut may support adoption through different
names. If their charges coincide, they describe one physical occurrence
and the recovered binding agrees with the protected record. -/
public theorem aliases {Name : Type*}
    (resolve : Name → Option (Binding Operation Claimant Descriptor)) (left right : Name)
    (a b : Observation (Binding Operation Claimant Descriptor) Physical) (epoch : Nat)
    (exactA : a.Interprets t.actual) (exactB : b.Interprets t.actual)
    (first : Adopts resolve left (bind r) a epoch r)
    (second : Adopts resolve right (bind q) b epoch q)
    (same : attempt (bind r) = attempt (bind q)) :
    r = q ∧ resolve left = resolve right ∧ journal (attempt (bind r)) = resolve left := by
  have ok := (aligned path empty).1
  have live := ((adopts_iff _ _ _ _ _ _ exactA).mp first).2.2.2.2
  have other := ((adopts_iff _ _ _ _ _ _ exactB).mp second).2.2.2.2
  have eq := ok.distinct (show r ∈ t.actual.outstanding from .inl live)
    (show q ∈ t.actual.outstanding from .inl other) same
  subst q
  exact ⟨rfl, first.1.trans second.1.symm, (ok.bound _ (.inl live)).trans first.1.symm⟩

end Hydra.Agent.RemoteExecution.Launch
