module

public import HydraAuthorityLaws.Execution.BackendSubstitution
public import Mathlib.Data.Set.Function
import all HydraAuthorityLaws.Execution.BackendSubstitution
import all HydraCompletionApi.AuthorizedCompletion
import all HydraAuthority.CompletionJournal
import all HydraCompletionApi.GrantRecovery

/-!
# Scoped observations of a recovered authority

Clients at a fixed authoritative cut can ask for current entries and exact
retained receipts. The meaning of a read depends on its key, the observation
it returns, and whether it can be made from that cut. Equal answers on a
common visible scope admit the same finite client traces. Physical writer
exclusion and the deployment's ability to serve the cut have their own
obligations.
-/

namespace Hydra.BackendSubstitution

open Cslib
open scoped Hydra.BackendSubstitution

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

/-- A single reply exposes both admission and the exact answer to its query. -/
public theorem querySnapshot_singleton {admitted : Set Query} {answer : Query → Reply}
    (query : Query) (reply : Reply) :
    [(query, reply)] ∈ observations (querySnapshot admitted answer) () ↔
      query ∈ admitted ∧ reply = answer query := by
  constructor
  · rintro ⟨last, trace⟩
    obtain ⟨next, step, _⟩ := (observes_cons _ () last (query, reply) []).mp trace
    obtain ⟨_, _, _, queried, _⟩ := (visible_step_iff _ () next _).mp step
    exact queried
  · intro queried
    exact ⟨(), .stepL (.single queried) (.refl _ _)⟩

/-- Agreement on admitted observations gives the same read-only interface. -/
public theorem querySnapshot_eq {admitted : Set Query} {before after : Query → Reply}
    (agree : Set.EqOn before after admitted) :
    querySnapshot admitted before = querySnapshot admitted after := by
  apply LTS.ext
  funext _ action _
  cases action with
  | none => rfl
  | some label =>
    apply propext
    constructor
    · rintro ⟨permitted, exactReply⟩
      exact ⟨permitted, exactReply.trans (agree permitted)⟩
    · rintro ⟨permitted, exactReply⟩
      exact ⟨permitted, exactReply.trans (agree permitted).symm⟩

/-- Two snapshots have the same finite read language exactly when they admit
the same queries and agree on their exact answers. -/
public theorem querySnapshot_observations_eq_iff {beforeReady afterReady : Set Query}
    {before after : Query → Reply} :
    observations (querySnapshot beforeReady before) () = observations (querySnapshot afterReady after) () ↔
      beforeReady = afterReady ∧ Set.EqOn before after beforeReady := by
  constructor
  · intro same
    have transfer {oldReady newReady : Set Query} {old new : Query → Reply}
        (equal : observations (querySnapshot oldReady old) () = observations (querySnapshot newReady new) ())
        (query : Query) (admitted : query ∈ oldReady) :
        query ∈ newReady ∧ old query = new query := by
      have witnessed := (querySnapshot_singleton query (old query)).mpr ⟨admitted, rfl⟩
      exact (querySnapshot_singleton query (old query)).mp (equal ▸ witnessed)
    exact ⟨Set.ext fun query => ⟨fun admitted => (transfer same query admitted).1,
      fun admitted => (transfer same.symm query admitted).1⟩,
      fun query admitted => (transfer same query admitted).2⟩
  · rintro ⟨rfl, agree⟩
    rw [querySnapshot_eq agree]

/-- Replace a snapshot in an arbitrary finite read context. The scope is
checked against each query's key. Both snapshots must offer the same covered
queries, and their answers must agree on those queries. -/
public theorem scoped_queries_substitute (key : Query → Key) (scope : Set Key)
    (beforeReady afterReady : Set Query) (before after : Query → Reply)
    (availability : (key ⁻¹' scope ∩ beforeReady) = (key ⁻¹' scope ∩ afterReady))
    (agree : ∀ query, key query ∈ scope → query ∈ beforeReady → before query = after query)
    (client : LTS Client (Option ((Query × Reply) ⊕ Local))) (start : Client) :
    observations (connect client (querySnapshot (key ⁻¹' scope ∩ beforeReady) before)) (start, ()) =
      observations (connect client (querySnapshot (key ⁻¹' scope ∩ afterReady) after)) (start, ()) := by
  have same := querySnapshot_eq (admitted := key ⁻¹' scope ∩ beforeReady)
    (fun _ permitted => agree _ permitted.1 permitted.2)
  rw [same, availability]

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

/-- A retained first record fixes lookup for its original request as well as
the conflict observations for callers presenting a different request. -/
public theorem lookup_agrees_of_record {before after : State OperationId Claimant Descriptor}
    {key : Key} {operation : OperationId}
    (retained : before.records (key, operation) = after.records (key, operation))
    (request : Request Claimant Descriptor) :
    before.lookupGrantReceipt key operation request = after.lookupGrantReceipt key operation request := by
  unfold State.lookupGrantReceipt
  rw [retained]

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
  intro query owned ready
  cases query with
  | read key => exact congrArg Sum.inl (reads key owned ready)
  | receipt key operation request => exact congrArg Sum.inr (receipts key owned operation request ready)

/-- A shorter journal can change the order of an unrelated reservation and
compact a covered exact retry while preserving all scoped client traces. -/
public theorem compacted_journal_indistinguishable
    (client : LTS Client (Option ((Query Unit Unit Unit × Reply) ⊕ Local))) (start : Client) :
    let selected : Key := ⟨7, 0⟩
    let unrelated : Key := ⟨8, 0⟩
    let scope : Set Key := {selected}
    let request : Request Unit Unit := ⟨(), none, ()⟩
    let grant : Journal.Command Unit Unit Unit := .grant selected () request
    let finish : Journal.Command Unit Unit Unit := .resolve selected () 0 .succeeded
    let original : Journal Unit Unit Unit := [.reserve unrelated, .reserve selected, grant, grant, finish]
    let compacted : Journal Unit Unit Unit := [.reserve selected, grant, finish, .reserve unrelated]
    ¬ original <+: compacted ∧
      observations
        (connect client (querySnapshot (Query.key ⁻¹' scope) (answer original.recover))) (start, ()) =
      observations
        (connect client (querySnapshot (Query.key ⁻¹' scope) (answer compacted.recover))) (start, ()) := by
  intro selected unrelated scope request grant finish original compacted
  constructor
  · intro isPrefix
    have length := isPrefix.length_le
    change 5 ≤ 4 at length
    omega
  · simpa using (replace original.recover compacted.recover scope Set.univ Set.univ rfl
      (by rintro key (rfl : key = selected) _; rfl)
      (by
        rintro key (rfl : key = selected) ⟨⟩ request _
        exact lookup_agrees_of_record rfl request) client start)

/-- Erasing a rejected first receipt can preserve the exact authoritative
read while changing a single receipt observation in the same scope. -/
public theorem omitted_receipt_distinguished :
    let selected : Key := ⟨7, 0⟩
    let scope : Set Key := {selected}
    let request : Request Unit Unit := ⟨(), none, ()⟩
    let finish : Journal Bool Unit Unit :=
      [.reserve selected, .grant selected true request, .resolve selected () 0 .succeeded]
    let original : Journal Bool Unit Unit := .grant selected false request :: finish
    let query : Query Bool Unit Unit := .receipt selected false request
    let observed : Query Bool Unit Unit × Reply := (query, .inr (some (.recorded .rejected)))
    original.recover.authority selected = finish.recover.authority selected ∧
      [observed] ∈ observations (querySnapshot (Query.key ⁻¹' scope) (answer original.recover)) () ∧
      [observed] ∉ observations (querySnapshot (Query.key ⁻¹' scope) (answer finish.recover)) () := by
  dsimp only
  refine ⟨rfl, (querySnapshot_singleton _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  intro witnessed
  obtain ⟨_, lost⟩ := (querySnapshot_singleton _ _).mp witnessed
  change Sum.inr (some (.recorded .rejected) : Option Result) = Sum.inr none at lost
  cases lost

end Hydra.Completion.ScopedObservations
