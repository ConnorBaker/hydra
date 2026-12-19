module

public import Mathlib.Logic.Relation

/-!
An elastic pool can acknowledge a desired capacity before any host joins.
Providers attest the exact accepted intent and independently authorize each
host incarnation for membership. A desired count or discovery result alone
supplies neither attestation. The revision comparison presumes one retained
pool history. Controller ownership and fencing external provider writes
require their own authority, even when the desired intent is unchanged.
-/

namespace Hydra.Controller.HostCapacity

/-- One desired capacity of a provisioned pool. The pool key identifies the
installation and its retained history. A reset requires a fresh key. -/
public structure Intent (Pool : Type*) where
  /-- Provisioned pool whose capacity may change. -/
  pool : Pool
  /-- Intent revision within that pool's protected history. -/
  revision : Nat
  /-- Desired host count, including zero. -/
  desired : Nat
  deriving DecidableEq

/-- Provider acknowledgment concerns the desired capacity. The number of
verified members can differ from that target. -/
public inductive Status where
  /-- The provider has yet to confirm the desired capacity. -/
  | outstanding
  /-- The provider confirmed the exact intent. -/
  | acknowledged
  deriving DecidableEq

/-- The retained desired capacity intent and its acknowledgment status. -/
public structure State (Pool : Type*) where
  /-- Current desired capacity. -/
  intent : Intent Pool
  /-- Status of the matching provider acknowledgment. -/
  status : Status

/-- A provider-reported authorization for one incarnation to belong to an intent's
pool membership. The authorization need not identify which capacity change
launched the host. A provider may reauthorize a known host for a later intent
after checking its retained identity and disposition. A previously unknown
host needs positive evidence of its association with the current intent. -/
public structure Member (Pool Host : Type*) where
  /-- Intent under which membership was authorized. -/
  authorization : Intent Pool
  /-- Independently identified host incarnation. -/
  host : Host

namespace State

variable {Pool Host : Type*}

/-- Initialize the local intent history with target zero. -/
public def initial (pool : Pool) : State Pool := ⟨⟨pool, 0, 0⟩, .outstanding⟩

variable [DecidableEq Pool]

/-- Compare the retained intent before recording a fresh one. Even a repeated
target needs a fresh revision when the operator supersedes an intent. Retrying
delivery of an existing intent uses the original ticket instead. Already
admitted members, their holds and outstanding provider effects remain the
responsibilities of their respective authorities. -/
public def replace (s : State Pool) (before : Intent Pool) (desired : Nat) : Option (State Pool) :=
  if s.intent = before then
    some ⟨{before with revision := before.revision + 1, desired}, .outstanding⟩
  else none

/-- Accept a verified provider receipt for the current desired intent.
Replaying the exact receipt preserves the acknowledged state. -/
public def acknowledge (s : State Pool) (receipt : Intent Pool) : Option (State Pool) :=
  if s.intent = receipt then some {s with status := .acknowledged} else none

/-- Match an independently verified membership observation to the current
acknowledged positive intent. The result is indexed by that snapshot.
Recheck the intent when committing registration. Readiness, launch permission
and attempt retirement require separate checks. -/
public def verify (s : State Pool) (seen : Member Pool Host) :
    Option {member : Member Pool Host // member.authorization = s.intent ∧
      s.status = .acknowledged ∧ 0 < s.intent.desired} :=
  if h : seen.authorization = s.intent ∧ s.status = .acknowledged ∧ 0 < s.intent.desired then
    some ⟨seen, h⟩
  else none

/-- Success preserves the observed incarnation and matches its entire intent. -/
public theorem verify_exact {s : State Pool} {seen : Member Pool Host} {accepted}
    (ok : s.verify seen = some accepted) : accepted.val = seen ∧
      seen.authorization = s.intent ∧ s.status = .acknowledged ∧ 0 < s.intent.desired := by
  unfold verify at ok
  split at ok
  · rename_i valid
    cases ok
    exact ⟨rfl, valid⟩
  · contradiction

/-- Even an authentic report cannot qualify during an outstanding intent. -/
public theorem verify_outstanding {s : State Pool} (waiting : s.status = .outstanding)
    (seen : Member Pool Host) : s.verify seen = none := by
  simp [verify, waiting]

/-- A target of zero permits no membership even after acknowledgment. -/
public theorem verify_zero {s : State Pool} (zero : s.intent.desired = 0)
    (seen : Member Pool Host) : s.verify seen = none := by
  simp [verify, zero]

/-- An attested incarnation from the acknowledged positive intent can be
observed. Its provenance remains in the result for the next boundary. -/
public theorem verify_current {s : State Pool} (acknowledged : s.status = .acknowledged)
    (positive : 0 < s.intent.desired) (host : Host) :
    (s.verify ⟨s.intent, host⟩).map (·.val.host) = some host := by
  simp [verify, acknowledged, positive]

/-- Each state update supersedes an intent or acknowledges one. Host discovery
does not alter the authoritative desired capacity. -/
public inductive Step : State Pool → State Pool → Prop where
  /-- Supersede the retained intent with a new revision. -/
  | replace {before after : State Pool} {ticket : Intent Pool} {desired : Nat}
      (ok : before.replace ticket desired = some after) : Step before after
  /-- Record a provider receipt for the retained intent. -/
  | acknowledge {before after : State Pool} {ticket : Intent Pool}
      (ok : before.acknowledge ticket = some after) : Step before after

private theorem replaced {before after : State Pool} {ticket : Intent Pool} {desired : Nat}
    (ok : before.replace ticket desired = some after) :
    after.intent.revision = before.intent.revision + 1 := by
  unfold replace at ok
  split at ok
  · rename_i same
    cases ok
    rw [same]
  · contradiction

/-- Acknowledgments preserve the full intent. A change strictly advances the
revision even if the target returns to an earlier value. -/
public theorem history {before after : State Pool} (steps : Relation.ReflTransGen Step before after) :
    (after.intent = before.intent ∧ (before.status = .acknowledged → after = before)) ∨
      before.intent.revision < after.intent.revision := by
  induction steps with
  | refl => exact .inl ⟨rfl, fun _ => rfl⟩
  | tail _ step ih =>
    cases step with
    | replace ok =>
      right
      rw [replaced ok]
      apply Nat.lt_succ_of_le
      rcases ih with ⟨same, _⟩ | advanced
      · simp [same]
      · exact Nat.le_of_lt advanced
    | acknowledge ok =>
      unfold acknowledge at ok
      split at ok
      · cases ok
        rcases ih with ⟨same, stable⟩ | advanced
        · refine .inl ⟨same, fun confirmed => ?_⟩
          rw [stable confirmed]
          cases before
          simp_all
        · exact .inr advanced
      · contradiction

/-- Rechecking the returned observation against any later snapshot of this
history can succeed only at the original revision and exact intent. -/
public theorem recheck {before after : State Pool} {seen : Member Pool Host} {accepted}
    (ok : before.verify seen = some accepted) (steps : Relation.ReflTransGen Step before after) :
    (after = before ∧ accepted.val = seen) ∨
      (before.intent.revision < after.intent.revision ∧ after.verify accepted.val = none) := by
  obtain ⟨exactMember, authorized, confirmed, _⟩ := verify_exact ok
  rcases history steps with ⟨_, stable⟩ | advanced
  · exact .inl ⟨stable confirmed, exactMember⟩
  · have stale : before.intent ≠ after.intent := by
      intro same
      rw [same] at advanced
      exact Nat.lt_irrefl _ advanced
    exact .inr ⟨advanced, by simp [verify, exactMember, authorized, stale]⟩

/-- Superseding even an outstanding intent rejects a late receipt or
membership observation tagged with the old intent over all later transitions.
The desired count can be the same again. -/
public theorem superseded {before next after : State Pool} {ticket : Intent Pool} {desired : Nat}
    (changed : before.replace ticket desired = some next)
    (steps : Relation.ReflTransGen Step next after) (host : Host) :
    after.acknowledge before.intent = none ∧ after.verify ⟨before.intent, host⟩ = none := by
  have advance : next.intent.revision ≤ after.intent.revision := by
    rcases history steps with ⟨same, _⟩ | advanced
    · simp [same]
    · exact Nat.le_of_lt advanced
  rw [replaced changed] at advance
  have stale : after.intent ≠ before.intent := by
    intro same
    rw [same] at advance
    exact Nat.not_succ_le_self _ advance
  simp [acknowledge, verify, stale, Ne.symm stale]

end State
end Hydra.Controller.HostCapacity
