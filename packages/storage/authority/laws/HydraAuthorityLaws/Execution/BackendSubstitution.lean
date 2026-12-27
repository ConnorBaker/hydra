module

public import HydraAuthority.AuthorityPromotion
public import HydraAuthority.CompletionJournal
public import HydraAuthorityLaws.Execution.GrantRecovery
public import HydraSemantics.BackendSubstitution
public import Mathlib.Data.Set.Function
import all HydraAuthority.CompletionJournal
import all HydraCompletionApi.AuthorizedCompletion
import all HydraCompletionApi.Completion
import all HydraCompletionApi.GrantRecovery
import all HydraSemantics.BackendSubstitution

/-!
# Completion failover and backend substitution

A covered promotion and serving snapshot preserve acknowledged reply history,
terminal decisions, and exact grant receipts. Under fixed snapshots, read-only
and port-partitioned backends substitute transparently when their scoped
observations agree, whereas losing prefix protection, reading stale cuts,
checking ports separately on coupled specifications, or dropping keys can break
safety.
-/

namespace Hydra.Completion.Journal.Failover

open GrantRecovery (Request State)

variable {OperationId Claimant Descriptor : Type*}
variable [DecidableEq OperationId] [DecidableEq Claimant] [DecidableEq Descriptor]

private theorem steps_of_prefix {earlier later : Journal OperationId Claimant Descriptor}
    (covers : earlier <+: later) : Relation.ReflTransGen State.Step earlier.recover later.recover := by
  obtain ⟨suffix, rfl⟩ := covers; exact steps_of_append earlier suffix

/-- A covered promotion and a serving snapshot preserve acknowledged reply history
and all caller-visible terminal decisions in that history. -/
public theorem acknowledged_observations_survive
    {acknowledged protectedLog promoted served : Journal OperationId Claimant Descriptor}
    (protects : acknowledged <+: protectedLog) (promotion : protectedLog <+: promoted)
    (serving : promoted <+: served) :
    repliesFrom State.empty acknowledged <+: repliesFrom State.empty served ∧
      acknowledged.recover.authority.history.decisions ⊆ served.recover.authority.history.decisions := by
  have covered := protects.trans (promotion.trans serving)
  refine ⟨?_, Authorized.State.decisions_subset_steps (State.authority_steps (steps_of_prefix covered))⟩
  obtain ⟨suffix, rfl⟩ := covered
  simp only [repliesFrom, JournalOf.repliesFrom_append]
  exact List.prefix_append _ _

end Hydra.Completion.Journal.Failover

namespace Hydra.AuthorityPromotion

open Hydra.Completion

variable {Operation Claimant Descriptor : Type*}
variable [DecidableEq Operation] [DecidableEq Claimant] [DecidableEq Descriptor]

end Hydra.AuthorityPromotion

namespace Hydra.BackendSubstitution

open Cslib

section Scoped

variable {Key Query Reply Client Local : Type*}

/-- Read fixed answers for the admitted queries. The admission set describes
which observations are possible at this cut. An answer can itself report
absence, independently of whether its query was available. -/
public def querySnapshot (admitted : Set Query) (answer : Query → Reply) :
    LTS Unit (Option (Query × Reply)) where
  Tr _ action _ :=
    match action with
    | none => False
    | some (query, reply) => query ∈ admitted ∧ reply = answer query

/-- Agreement on admitted observations gives the same read-only interface. -/
private theorem querySnapshot_eq {admitted : Set Query} {before after : Query → Reply}
    (agree : Set.EqOn before after admitted) :
    querySnapshot admitted before = querySnapshot admitted after := by
  apply LTS.ext; funext _ action _
  cases action <;> [rfl; exact propext ⟨fun ⟨p, e⟩ => ⟨p, e.trans (agree p)⟩, fun ⟨p, e⟩ => ⟨p, e.trans (agree p).symm⟩⟩]

/-- Replace a snapshot in an arbitrary finite read context. The scope is
checked against each query's key. Both snapshots must offer the same covered
queries, and their answers must agree on those queries. -/
private theorem scoped_queries_substitute (key : Query → Key) (scope : Set Key)
    (beforeReady afterReady : Set Query) (before after : Query → Reply)
    (availability : (key ⁻¹' scope ∩ beforeReady) = (key ⁻¹' scope ∩ afterReady))
    (agree : ∀ query, key query ∈ scope → query ∈ beforeReady → before query = after query)
    (client : LTS Client (Option ((Query × Reply) ⊕ Local))) (start : Client) :
    observations (connect client (querySnapshot (key ⁻¹' scope ∩ beforeReady) before)) (start, ()) =
      observations (connect client (querySnapshot (key ⁻¹' scope ∩ afterReady) after)) (start, ()) := by
  rw [querySnapshot_eq (admitted := key ⁻¹' scope ∩ beforeReady) (fun _ permitted => agree _ permitted.1 permitted.2), availability]

end Scoped

section Ports

variable {X Y A B : Type*}

/-- Accept arbitrary actions of the other port without touching this state.
Private steps remain private and local to the original backend. -/
private def listen (A : Type*) (right : LTS Y (Option B)) : LTS Y (Option (A ⊕ B)) where
  Tr s event t := match event with
    | none => right.Tr s none t
    | some (.inl _) => s = t
    | some (.inr b) => right.Tr s (some b) t

/-- Independent interleaving. As in `connect`, the listening state comes
first in the state pair and the shared action comes first in the event sum. -/
public def ports (left : LTS X (Option A)) (right : LTS Y (Option B)) :
    LTS (Y × X) (Option (A ⊕ B)) :=
  connect (listen A right) left

end Ports

section Keys

variable {Input Key Event : Type*}

/-- Retain only the input key alongside the whole trace. Different traces
may have different witnesses, but all events in a trace share one witness. -/
public def RefinesBy (key : Input → Key) (actual spec : Input → Set (List Event)) : Prop :=
  ∀ u trace, trace ∈ actual u → ∃ v, key u = key v ∧ trace ∈ spec v

/-- Checking just the key suffices for every family of implementation languages
exactly when every matching specification trace is legal at the original input. -/
public theorem refinesBy_sound_iff (key : Input → Key) (spec legal : Input → Set (List Event)) :
    (∀ actual, RefinesBy key actual spec → ∀ u, actual u ⊆ legal u) ↔
      ∀ u v, key u = key v → spec v ⊆ legal u := by
  refine ⟨fun sound u v same t member => sound (fun i => {t | ∃ j, key i = key j ∧ t ∈ spec j}) (fun _ _ h => h) u ⟨v, same, member⟩,
    fun compatible actual refines u t observed => let ⟨v, same, witness⟩ := refines u t observed; compatible u v same witness⟩

end Keys

end Hydra.BackendSubstitution

namespace Hydra.Completion.ScopedObservations

open Cslib Hydra.BackendSubstitution
open GrantRecovery (Request Result State)

variable {OperationId Claimant Descriptor Client Local : Type*}
variable [DecidableEq Claimant] [DecidableEq Descriptor]

/-- A keyed read of the exact current authority or of a particular first
grant receipt. A receipt query includes the original grant parameters. -/
public inductive Query (OperationId Claimant Descriptor : Type*) where
  | read (key : Key)
  | receipt (key : Key) (operation : OperationId) (request : Request Claimant Descriptor)

/-- The authority entry, or the full receipt lookup response. -/
public abbrev Reply := Authorized.Entry ⊕ Option Result

/-- The generation that owns this observation. -/
public def Query.key : Query OperationId Claimant Descriptor → Key
  | .read key | .receipt key .. => key

/-- Construct the observation from recovered authority and first receipts,
irrespective of the representation from which that state was obtained. -/
public def answer (state : State OperationId Claimant Descriptor) :
    Query OperationId Claimant Descriptor → Reply
  | .read key => .inl (state.authority key)
  | .receipt key operation request => .inr (state.lookupGrantReceipt key operation request)

/-- Equality of the scoped authority entries and receipt lookup answers
preserves every finite read-context trace at the fixed cut. The serving sets
give an explicit availability condition. -/
public theorem replace
    (before after : State OperationId Claimant Descriptor) (scope : Set Key)
    (beforeReady afterReady : Set (Query OperationId Claimant Descriptor))
    (availability :
      (Query.key ⁻¹' scope ∩ beforeReady) = (Query.key ⁻¹' scope ∩ afterReady))
    (reads : ∀ key ∈ scope, Query.read key ∈ beforeReady → before.authority key = after.authority key)
    (receipts : ∀ key ∈ scope, ∀ operation request,
      Query.receipt key operation request ∈ beforeReady →
      before.lookupGrantReceipt key operation request = after.lookupGrantReceipt key operation request)
    (client : LTS Client (Option ((Query OperationId Claimant Descriptor × Reply) ⊕ Local))) (start : Client) :
    observations (connect client (querySnapshot (Query.key ⁻¹' scope ∩ beforeReady) (answer before))) (start, ()) =
      observations (connect client (querySnapshot (Query.key ⁻¹' scope ∩ afterReady) (answer after))) (start, ()) := by
  apply scoped_queries_substitute Query.key scope beforeReady afterReady (answer before) (answer after) availability
  rintro (_ | _) owned ready <;> [exact congrArg Sum.inl (reads _ owned ready); exact congrArg Sum.inr (receipts _ owned _ _ ready)]

end Hydra.Completion.ScopedObservations
