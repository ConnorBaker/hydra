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
installation; the revision identifies an intent in its retained history. -/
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

/-- An attested authorization for one incarnation to belong to an intent's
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

/-- The returned membership preserves the observed incarnation. -/
public theorem verify_exact {s : State Pool} {seen : Member Pool Host} {accepted}
    (ok : s.verify seen = some accepted) : accepted.val = seen := by
  unfold verify at ok
  split at ok
  · cases ok
    rfl
  · contradiction

/-- Even an authentic report cannot qualify during an outstanding intent. -/
public theorem verify_outstanding {s : State Pool} (waiting : s.status = .outstanding)
    (seen : Member Pool Host) : s.verify seen = none := by
  simp [verify, waiting]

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

private theorem step_revision_le {before after : State Pool} (step : Step before after) :
    before.intent.revision ≤ after.intent.revision := by
  cases step with
  | replace ok => rw [replaced ok]; exact Nat.le_succ _
  | acknowledge ok =>
    unfold acknowledge at ok
    split at ok
    · cases ok
      exact Nat.le_refl _
    · contradiction

/-- The intent revision survives every subsequent acknowledgment and
supersession in the same retained state history. -/
public theorem revision_le {before after : State Pool} (steps : Relation.ReflTransGen Step before after) :
    before.intent.revision ≤ after.intent.revision := by
  induction steps with
  | refl => exact Nat.le_refl _
  | tail _ step ih => exact Nat.le_trans ih (step_revision_le step)

/-- Superseding even an outstanding intent rejects a late receipt or
membership observation tagged with the old intent over all later transitions.
The desired count can be the same again. -/
public theorem superseded {before next after : State Pool} {ticket : Intent Pool} {desired : Nat}
    (changed : before.replace ticket desired = some next)
    (steps : Relation.ReflTransGen Step next after) (host : Host) :
    after.acknowledge before.intent = none ∧ after.verify ⟨before.intent, host⟩ = none := by
  have advance := revision_le steps
  rw [replaced changed] at advance
  have stale : after.intent ≠ before.intent := by
    intro same
    rw [same] at advance
    exact Nat.not_succ_le_self _ advance
  simp [acknowledge, verify, stale, Ne.symm stale]

end State
end Hydra.Controller.HostCapacity
