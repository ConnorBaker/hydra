module

public import HydraQueue.BuildIngress
public import HydraSessions.AuthorityCall.Projection
public import HydraSessions.AuthorityCall.Reply
import all HydraSessions.AuthorityCall
public import HydraQueueLaws.BuildIngress

/-! Submit and Observe are independent unary calls. A caller can repeat either
after a cut, or query by identity without ever receiving a Submit receipt.
These checks concern decoded replies. Wire decoding, faithful echoes, scope
authorization and preservation of the binding across calls remain obligations
of the client, handler and storage adapters. -/

namespace Hydra.Controller.BuildIngress.Session

open Hydra.Protocol Hydra.Protocol.AuthorityCall
open Hydra.Completion (Key)

/-- Retain every build field, including optional field presence, on retry. -/
public structure Submission where
  /-- The scoped token the caller retains across retries. -/
  id : Identity
  /-- The full build the caller submitted under that token. -/
  build : Build

/-- A fresh observation can ask for a known key or recover one by identity. -/
public structure Query where
  /-- The scoped token whose registration the caller asks to observe. -/
  id : Identity
  /-- The expected registration key, when the caller already has one. -/
  expected : Option Key

/-- Even conflict and rejection must echo the attempted submission. -/
public def submitted (request : Submission) (reply : Submission × Result) : Prop :=
  reply.1 = request

/-- Absence at this read is possible with or without an expected key.
A mismatch requires a key to compare. A registration must agree with it. -/
public def observed (query : Query) (reply : Query × Observation) : Prop :=
  reply.1 = query ∧ match reply.2 with
    | .absent => True
    | .keyMismatch => query.expected ≠ none
    | .registered key _ _ _ => ∀ expected, query.expected = some expected → expected = key

/-- One exchange owns its attempt identity independently of the retained
logical request. Retrying that request can allocate a different owner. -/
public def Owned {Owner Q R : Type} (answers : Q → R → Prop)
    (call : Owner × Q) (reply : Owner × R) : Prop :=
  reply.1 = call.1 ∧ answers call.2 reply.2

/-- Both endpoint projections finish on this reply exactly when the
attempt agrees and the original unwrapped exchange can finish. -/
public theorem owned_iff {Owner Q R : Type} {answers : Q → R → Prop}
    {request : Q} {reply : R} {owner source : Owner} (old initial) :
    Answered (Owned answers) (owner, request) old [(source, reply)] (source, reply) ↔
      source = owner ∧ Answered answers request initial [reply] reply := by
  simp only [answered_iff, Owned, true_and]

/-- One lost attempt and a fresh attempt at exactly the same request.
Only the second attempt has a delivered reply. -/
public def Retried {Q R : Type} (answers : Q → R → Prop) (q : Q) (r : R) : Prop :=
  (AuthorityCall.caller q (answers q)).MTr .ready
    [.call q, .cut q, .call q, .response q r] (.answered r)

private theorem retried_iff {Q R : Type} {answers : Q → R → Prop} {q : Q} {r : R} :
    Retried answers q r ↔ answers q r := by
  constructor
  · intro trace
    cases trace with
    | stepL a t =>
      obtain ⟨m, _⟩ := a
      cases m
      cases t with
      | stepL b t =>
        obtain ⟨m, eq⟩ := b
        cases m <;> cases eq
        cases t with
        | stepL c t =>
          obtain ⟨m, _⟩ := c
          cases m
          cases t with
          | stepL d t =>
            obtain ⟨m, eq⟩ := d
            cases m <;> cases eq
            assumption
  · intro ok
    exact .stepL ⟨.request, rfl⟩ (.stepL ⟨.transportCut, rfl⟩
      (.stepL ⟨.retry, rfl⟩ (.stepL ⟨.response r ok, rfl⟩ .refl)))

private theorem retry_projection {Q R : Type} (answers : Q → R → Prop) (q : Q) (r : R)
    (old : Value Q R) :
    Retried answers q r ↔ Projected answers q old [.request q, .response r] := by
  rw [retried_iff, projected_iff]
  constructor
  · exact fun ok => ⟨r, RequestReply.response_trace ok⟩
  · rintro ⟨_, trace⟩
    obtain ⟨eq, ok⟩ := RequestReply.accepted_trace trace
    cases eq
    exact ok

/-- The delivered Submit attempt projects to one exchange for the saved submission. -/
public theorem submit_retry (request : Submission) (reply : Submission × Result) (old) :
    Retried submitted request reply ↔
      Projected submitted request old [.request request, .response reply] :=
  retry_projection ..

/-- An Observe retry needs no prior Submit trace. Its answer concerns the new read. -/
public theorem observe_retry (query : Query) (reply : Query × Observation) (old) :
    Retried observed query reply ↔
      Projected observed query old [.request query, .response reply] :=
  retry_projection ..

/-- Recovery additionally checks the identity and full work saved by the caller. -/
public def Recovers (request : Submission) (query : Query) (reply : Query × Observation)
    (key : Key) : Prop :=
  observed query reply ∧ query.id = request.id ∧
    ∃ decision grant, reply.2 = .registered key request.build decision grant

/-- For a correlated registration under the saved identity, recovery accepts
exactly the key an exact Submit replay against this binding would return. -/
public theorem recovers_iff_replay {request : Submission} {query : Query} {echo : Query}
    {stored : Build} {key found : Key} {decision grant}
    (same : query.id = request.id)
    (answered : Answered observed query (.request query)
      [(echo, .registered key stored decision grant)] (echo, .registered key stored decision grant)) :
    Recovers request query (echo, .registered key stored decision grant) found ↔
      replay stored request.build key = .registered found := by
  have checked := (answered_iff.mp answered).2
  rw [replay_registered_iff]
  simp [Recovers, checked, same, and_comm]

/-- Exact recovery after a cut works both before and after learning the key.
Even a matching build and key cannot substitute for the original identity. -/
public theorem retry_recovers_iff {request : Submission} {query echo : Query}
    {stored : Build} {key found : Key} {decision grant} :
    let reply := (echo, Observation.registered key stored decision grant)
    Retried observed query reply ∧ Recovers request query reply found ↔
      echo = query ∧ query.id = request.id ∧
      (query.expected = none ∨ query.expected = some found) ∧
      replay stored request.build key = .registered found := by
  intro reply
  rw [retried_iff]
  constructor
  · rintro ⟨checked, _, same, _, _, eq⟩
    have expected : ∀ k, query.expected = some k → k = key := checked.2
    dsimp [reply] at eq
    cases eq
    refine ⟨checked.1, same, ?_, (replay_registered_iff ..).mpr ⟨rfl, rfl⟩⟩
    cases h : query.expected with
    | none => exact .inl rfl
    | some k => exact .inr (congrArg some (expected k h))
  · rintro ⟨rfl, same, expected, accepted⟩
    obtain ⟨rfl, rfl⟩ := (replay_registered_iff ..).mp accepted
    have checked : observed echo reply := by
      refine ⟨rfl, fun k h => ?_⟩
      rcases expected with missing | known
      · cases missing.symm.trans h
      · exact Option.some.inj (h.symm.trans known)
    exact ⟨checked, checked, same, _, _, rfl⟩

/-- Forgetting just the expected path leaves a valid keyed observation
but changes the build. The caller cannot recover that submission's receipt. -/
public theorem missing_path {request : Submission} {path : String}
    (present : request.build.expectedPath = some path) (key : Key) :
    let query : Query := ⟨request.id, some key⟩
    let reply := (query, Observation.registered key
      { request.build with expectedPath := none } .unknown none)
    Answered observed query (.request query) [reply] reply ∧ ¬ Recovers request query reply key := by
  intro query reply
  have answered : Answered observed query (.request query) [reply] reply :=
    answered_iff.mpr ⟨rfl, rfl, fun _ eq => (Option.some.inj eq).symm⟩
  refine ⟨answered, ?_⟩
  rw [recovers_iff_replay (request := request) (query := query) rfl answered, replay_registered_iff]
  intro h
  have eq := congrArg Build.expectedPath h.1
  rw [present] at eq
  cases eq

local notation "World" => ST.Internal.Void IO.RealWorld

variable {scope : Scope} {service : Service} {a b : World}

/-- A decoded Submit answer backed by this scoped application invocation. -/
public def SubmittedAt (scope : Scope) (service : Service) (a b : World)
    (request : Submission) (reply : Submission × Result) : Prop :=
  submitted request reply ∧ Invoked scope service.submit request.id request.build reply.2 a b

/-- A decoded Observe answer backed by this read, including any expected key. -/
public def ObservedAt (scope : Scope) (service : Service) (a b : World)
    (query : Query) (reply : Query × Observation) : Prop :=
  observed query reply ∧ Invoked scope service.observe query.id query.expected reply.2 a b

/-- The Submit application result with its exact echo completes a projected
exchange, including when the service declines registration. -/
public theorem submit_answered {request : Submission} {result : Result}
    (called : Invoked scope service.submit request.id request.build result a b) (old) :
    Answered (SubmittedAt scope service a b) request old [(request, result)] (request, result) :=
  answered_iff.mpr ⟨rfl, rfl, called⟩

end Hydra.Controller.BuildIngress.Session
