module

public import HydraQueuePostgres.NamedEvaluationConsumer
public import HydraQueuePostgres.NamedEvaluationConsumer.Retry
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

namespace Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor

open Hydra.Completion Hydra.Evaluator RemoteEvaluationWork DurableQueue

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Config" => PostgresAdmission.Identity.Config
local notation "Token" => ST.Internal.Void IO.RealWorld

/-- Select one bound route for the original evaluator and compare the full
recovered successor with the observed row. The row conveys no authority. -/
public def select (routes : Array (Endpoint ε)) {pin : LedgerLineage}
    {intent : JoinedRetry.Intent} (history : Provenance intent)
    (row : HeldRound.Grant (role routes) pin) : Option (Endpoint ε) := do
  guard (row.call == history.successor && row.assignment == intent.assignment.succ)
  let authority := history.failure.failure.val.descriptor.authority
  let [endpoint] := (routes.filter (·.authority == authority)).toList | none
  let .bound _ := endpoint | none
  guard (endpoint.claimant == row.call.request.claimant)
  return endpoint

/-- The selected endpoint is bound to the original authority and sends the
exact successor and assignment on the original claimant's route. -/
public theorem selected {routes : Array (Endpoint ε)} {pin : LedgerLineage}
    {intent : JoinedRetry.Intent} {history : Provenance intent} {row : HeldRound.Grant (role routes) pin}
    {endpoint} (chosen : select routes history row = some endpoint) :
    row.call = history.successor ∧ row.assignment = intent.assignment.succ ∧
    ∃ id, ∃ route : Protected ε id,
      endpoint ∈ routes ∧ endpoint = .bound route ∧
      endpoint.authority = history.failure.failure.val.descriptor.authority ∧ endpoint.claimant = row.call.request.claimant := by
  unfold select at chosen
  have matched : (row.call == history.successor && row.assignment == intent.assignment.succ) = true := by
    cases h : (row.call == history.successor && row.assignment == intent.assignment.succ)
    · simp [h, guard, Alternative.failure] at chosen
    · rfl
  simp only [matched] at chosen
  dsimp [guard] at chosen
  split at chosen
  · rename_i candidate filtered
    cases candidate with
    | legacy => cases chosen
    | bound same =>
      simp only at chosen
      split at chosen
      · rename_i who
        cases chosen
        have inFilter : (.bound same : Endpoint ε) ∈ routes.filter (·.authority == history.failure.failure.val.descriptor.authority) := by
          apply Array.mem_toList_iff.mp
          rw [filtered]
          simp
        have ⟨member, authority⟩ := Array.mem_filter.mp inFilter
        exact ⟨eq_of_beq (Bool.and_eq_true_iff.mp matched).1, eq_of_beq (Bool.and_eq_true_iff.mp matched).2,
          _, same, member, rfl, eq_of_beq authority, eq_of_beq who⟩
      · contradiction
  · contradiction

/-- The exact current dispatch that permits this held row to resume. -/
public def dispatch {r : HeldRound.Role} {pin : LedgerLineage}
    (row : HeldRound.Grant r pin) : GrantRecovery.Dispatch UInt64 UInt64 String :=
  ⟨row.call.operation, row.call.request.claimant, row.assignment, row.call.request.descriptor⟩

private def transaction (source writer : Tx) (c : Config) : Tx :=
  let scope := PostgresAdmission.Identity.scope source writer c
  PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer scope) scope

/-- Visit a single explicit successor of the original headless registration.
Historical receipt recovery, route selection and the current charged
dispatch each gate the visit. A true result reports a completed visit.
Physical Start still uses the protected endpoint and its replay semantics. -/
public def visit (source writer : Tx) (c : Config) (routes : Array (Endpoint ε))
    (decode : ExecutionDecoder) (quiescent : Seal → IO Bool) (intent : JoinedRetry.Intent)
    (row : HeldRound.Grant (role routes) c.pin) : IO Bool := do
  let some history ← recover source writer c intent | return false
  let some endpoint := select routes history row | return false
  let store ← ResourceReservedPostgres.reopen (transaction source writer c) c.pool c.limits c.pin.identity
  unless (← store.authority.dispatch row.call.key) == some (dispatch row) do return false
  advanceWithPolicy decode store endpoint row.call row.assignment quiescent false
    (some fun _ => pure .abstain)
  return true

/-- Without a historical pair the visitor cannot select a route, read
the dispatch or call a producer. -/
public theorem no_transfer {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent intent} {row : HeldRound.Grant (role routes) c.pin} {s t : Token}
    (history : recover source writer c intent s = .ok none t) :
    visit source writer c routes decode quiescent intent row s = .ok false t := by
  unfold visit
  exact EST.bind_ok.mpr ⟨none, t, history, rfl⟩

/-- An exact historical pair survives release. A missing current dispatch
ends a visit at the live read, before it can enter the producer path. -/
public theorem not_current {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent intent} {row : HeldRound.Grant (role routes) c.pin}
    {s u v t : Token} {history endpoint store current}
    (retained : recover source writer c intent s = .ok (some history) u)
    (chosen : select routes history row = some endpoint)
    (opened : let roster := PostgresAdmission.Identity.scope source writer c
      let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v)
    (seen : store.authority.dispatch row.call.key v = .ok current t)
    (stale : current ≠ some (dispatch row)) :
    visit source writer c routes decode quiescent intent row s = .ok false t := by
  unfold visit
  refine EST.bind_ok.mpr ⟨some history, u, retained, ?_⟩
  dsimp only
  rw [chosen]
  refine EST.bind_ok.mpr ⟨store, v, opened, ?_⟩
  refine EST.bind_ok.mpr ⟨current, t, seen, ?_⟩
  have notCurrent : (current == some (dispatch row)) = false := by simpa using stale
  simp [notCurrent]
  rfl

/-- A completed visit passed the exact retained successor and current
dispatch to the common consumer under the inherited abstention rule. -/
public theorem visited {source writer : Tx} {c : Config} {routes : Array (Endpoint ε)}
    {decode quiescent intent} {row : HeldRound.Grant (role routes) c.pin} {s t : Token}
    (ok : visit source writer c routes decode quiescent intent row s = .ok true t) :
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    ∃ history endpoint store u v w,
      recover source writer c intent s = .ok (some history) u ∧
      select routes history row = some endpoint ∧
      ResourceReservedPostgres.reopen tx c.pool c.limits c.pin.identity u = .ok store v ∧
      store.authority.dispatch row.call.key v = .ok (some (dispatch row)) w ∧
      advanceWithPolicy decode store endpoint row.call row.assignment quiescent false
        (some fun _ => pure .abstain) w = .ok () t := by
  unfold visit at ok
  obtain ⟨saved, u, retained, ok⟩ := EST.bind_ok.mp ok
  cases saved with
  | none => cases ok
  | some history =>
    dsimp only at ok
    cases chosen : select routes history row with
    | none => rw [chosen] at ok; cases ok
    | some endpoint =>
      rw [chosen] at ok
      obtain ⟨store, v, opened, ok⟩ := EST.bind_ok.mp ok
      obtain ⟨current, w, seen, ok⟩ := EST.bind_ok.mp ok
      split at ok
      next matching =>
        obtain ⟨⟨⟩, _, stepped, returned⟩ := EST.bind_ok.mp ok
        cases returned
        exact ⟨history, endpoint, store, u, v, w, retained, chosen, opened,
          by simpa [eq_of_beq matching] using seen, stepped⟩
      next => cases ok

end Hydra.Controller.NamedEvaluationConsumer.Postgres.Retry.Successor
