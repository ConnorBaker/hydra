module

public import HydraElasticityLaws.HostCapacity
public import HydraElasticityLaws.WarmPool.Host
public import HydraWorkerRecovery.TerminationEvidence
import all HydraElasticityLaws.HostCapacity

/-! Providers supply facts about one pool, host incarnation and observation cut.
Hydra interprets them. A cloud scale request, successful lookup, reachable
listener and proof that an occurrence has stopped are four different facts. -/

namespace Hydra.Controller.HostCapacity

open Hydra.Agent (WorkerInstance TerminationEvidence)
open Hydra.WP

-- Each authority is scoped to the actual installation, claimant and provider.
local notation "Scope" => ExecutorDirectory.Identity × UInt64 × String
variable {s t : State Scope}

/-- An AWS, Azure or GCP provider adapter owes these separate attestations.
`authorized` is time indexed; `terminated` concerns the exact provider incarnation,
not a reused hostname. A pool needs a new identity after history reset. -/
public structure Evidence where
  accepted : Intent Scope → Nat → Prop
  authorized : Intent Scope → String → WorkerInstance → Nat → Prop
  terminated : Scope → String → WorkerInstance → String → Nat → Prop

/-- Same occurrence and intent at both the independent provider and the
controller. The provider is not asked to decide grant or release eligibility. -/
public def Evidence.member (facts : Evidence) (id : String) (n : Nat)
    (s : State Scope) (seen : Member Scope WorkerInstance) : Prop :=
  facts.accepted seen.authorization n ∧ facts.authorized seen.authorization id seen.host n ∧
    (s.verify seen).isSome

/-- Positive membership at a cut, even if previously outstanding. It gives no
claim on gate state, future capacity or actual dispatch. -/
public theorem current {facts : Evidence} {id n} {seen : Member Scope WorkerInstance}
    (h : facts.member id n s seen) :
    seen.authorization = s.intent ∧ s.status = .acknowledged ∧ 0 < s.intent.desired ∧
    facts.accepted s.intent n ∧ facts.authorized s.intent id seen.host n := by
  obtain ⟨a, m, verified⟩ := h
  unfold State.verify at verified
  split at verified
  · rename_i ok
    exact ⟨ok.1, ok.2.1, ok.2.2, ok.1 ▸ a, ok.1 ▸ m⟩
  · contradiction

/-- The turn may be delayed through arbitrary supersessions. Requiring the
*same* intent at the registration cut excludes stale positive evidence. -/
public theorem stale {first : State Scope} {ticket desired} (changed : first.replace ticket desired = some s)
    (steps : Relation.ReflTransGen State.Step s t) (facts : Evidence) (id : String) (n : Nat)
    (actor : WorkerInstance) : ¬facts.member id n t ⟨first.intent, actor⟩ := by
  intro h
  have refused := (State.superseded changed steps actor).2
  have good := h.2.2
  rw [refused] at good
  contradiction

/-- Only join an independently confirmed termination with the exact pool,
instance, attested provider and actor. Token syntax by itself proves nothing
about provider state. A Pod UID requires its own evidence instead. -/
public def Evidence.ended (facts : Evidence) (pool : Scope) (id : String)
    (actor : WorkerInstance) (atCut : Nat) (ev : TerminationEvidence) : Prop :=
  match ev with
  | .hostTerminated p i a proof _ _ _ =>
    p = pool.2.2 ∧ i = id ∧ a = actor ∧ facts.terminated pool i a proof atCut
  | .podTerminated _ => False

/-- Membership and the host decision concern the same actor. A host manager returning Stop
has checked the gate and intake, but does not establish termination. -/
public theorem stopped {facts : Evidence} {id provider n seen} {owner : WarmPool.Host.Owner}
    {a b : World} {ev} (member : facts.member id n s seen)
    (scope : s.intent.pool = (owner.id, owner.who, provider))
    (decided : WarmPool.Host.decide owner false (some seen.host) a = .ok .stop b)
    (endCut : Nat) (after : n ≤ endCut)
    (evidence : facts.ended s.intent.pool id seen.host endCut ev) :
    WarmPool.Host.Stopped owner (some seen.host) a b ∧
    ev.boundActor = seen.host ∧ facts.authorized s.intent id seen.host n ∧
    ∃ proof, facts.terminated (owner.id, owner.who, provider) id seen.host proof endCut ∧ n ≤ endCut := by
  obtain ⟨_, actor, eq, closed⟩ := WarmPool.Host.stop decided
  cases eq
  cases ev with
  | podTerminated => contradiction
  | hostTerminated p i who proof _ _ _ =>
    obtain ⟨_, rfl, rfl, yes⟩ := evidence
    exact ⟨closed, rfl, (current member).2.2.2.2, proof, scope ▸ yes, after⟩

/-- A provider that only attests membership cannot justify any host release
by passing a well-formed string. -/
public theorem noTermination {facts : Evidence} {pool id actor n}
    (missing : ∀ proof, ¬facts.terminated pool id actor proof n) (ev : TerminationEvidence) :
    ¬facts.ended pool id actor n ev := by
  cases ev with
  | podTerminated => exact fun h => h
  | hostTerminated p i who proof _ _ _ =>
    rintro ⟨_, rfl, rfl, yes⟩
    exact missing _ yes

end Hydra.Controller.HostCapacity
