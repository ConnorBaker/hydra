module

public import HydraQueuePostgres.RegistrationAdmission.PlacementSet
public import HydraCompletionPostgres.ResourceReserved.Decision
import all HydraQueuePostgres.RegistrationAdmission.PlacementSet
import all HydraQueuePostgres.RegistrationAdmission.Enrollment
import all HydraQueuePostgres.RegistrationAdmission.Identity
import HydraCompletionPostgres.ResourceReserved
import HydraCompletionApi.AuthorizedCompletion
import HydraWorker.ReservationScope.Core

/-! Read the complete set of alternatives and all their comparisons on
one managed destination. No planning, recovery or execution capability
is required. The caller independently authenticates the selected intent. -/

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation

open Hydra.Completion ResourceReservedPostgres DurableQueue PostgresAdmission

open NamedEvaluationMaterialization

open RealizationHandoff (SelectedIntent)

local notation "Input" => PlacementSet.Discovery.Input

local notation "Scope" => PostgresRegistration.Cursor.Scope

/-- Construct the exact call for an enrolled alternative at `assignment`.
Assignment 0 has `expected = none`; replacement assignment `n + 1` has `expected = some n`. -/
@[expose] public def callAt (call : Decision.Call) : Authorized.Assignment → Decision.Call
  | 0 => {call with request.expected := none}
  | n + 1 => {call with request.expected := some n}

/-- A durable refusal can precede even the first reservation. -/
public abbrev Unchosen (view : Decision.View) :=
  (view.receipt = none ∨ view.receipt = some (.recorded .rejected)) ∧ view.charged = none

/-- A non-winning alternative is either unchosen or holds a strictly older
superseded assignment (e.g., retired unused before replanning). -/
public abbrev PriorOrUnchosen (view : Decision.View) (winning : Authorized.Assignment) :=
  Unchosen view ∨
    ∃ prev, prev < winning ∧ view.receipt = some (.recorded (.granted prev)) ∧ view.charged.isSome

/-- The winning operation matches the enrolled offer at its exact assignment.
For assignment 0 the enrolled view also carries the direct receipt and hold. -/
public abbrev AtIndex (view : Decision.View) (input : Input) (grant : Decision.Grant) :=
  grant.row.call = callAt input.call grant.row.assignment ∧
  (grant.row.assignment = 0 →
    view.receipt = some (.recorded (.granted 0)) ∧ view.charged = some grant.held)

/-- All comparisons in rule order, including unanswered, refused, and earlier
superseded assignments. -/
public structure Observation (r : Rule) (limits : Array ResourceReservation.Limit)
    (item : SelectedIntent) (key : Key) where
  discovery : PlacementSet.Discovery r limits item item
  inputs : Fin r.placements.size → Input
  original : discovery.inputs key = .ok inputs
  entry : Authorized.Entry
  winner : Option (Fin r.placements.size × Decision.Grant)
  views : Fin r.placements.size → Decision.View
  coherent : ∀ i, (views i).entry = entry ∧ (views i).winner = winner.map Prod.snd ∧
    Decision.consistent (inputs i).call (views i) = true
  selected : match (generalizing := false) winner with
    | none => entry.assignment = none ∧ ∀ i, Unchosen (views i)
    | some (i, g) => entry.assignment = some g.row.assignment ∧ AtIndex (views i) (inputs i) g ∧
        ∀ j, j ≠ i → PriorOrUnchosen (views j) g.row.assignment

variable {r : Rule} {limits : Array ResourceReservation.Limit} {item : SelectedIntent} {key : Key}

private def classify (d : PlacementSet.Discovery r limits item item)
    (inputs : Fin r.placements.size → Input) (original : d.inputs key = .ok inputs)
    (views : Fin r.placements.size → Decision.View) : Except String (Observation r limits item key) := do
  let first := views ⟨0, d.roster.nonempty⟩
  let winner ← match first.winner with
    | none => pure none
    | some grant => do
      let some i := Fin.find? (n := r.placements.size)
          (fun i => decide ((inputs i).call.operation = grant.row.call.operation))
        | throw "unregistered managed winner"
      pure (some (i, grant))
  if coherent : ∀ i, (views i).entry = first.entry ∧ (views i).winner = winner.map Prod.snd ∧
      Decision.consistent (inputs i).call (views i) = true then
    match which : winner with
    | none =>
      if ok : first.entry.assignment = none ∧ ∀ i, Unchosen (views i) then
        return ⟨d, inputs, original, first.entry, none, views, by rw [which] at coherent; exact coherent, ok⟩
    | some (i, g) =>
      if ok : first.entry.assignment = some g.row.assignment ∧ AtIndex (views i) (inputs i) g ∧
          ∀ j, j ≠ i → PriorOrUnchosen (views j) g.row.assignment then
        return ⟨d, inputs, original, first.entry, some (i, g), views, by rw [which] at coherent; exact coherent, ok⟩
  throw "inconsistent placement decisions"

-- Use the same comparison, classification and successful charge decoder as a
-- single-operation read. Each subquery belongs to the same SELECT snapshot.

private def comparison (s : Scope) (w : HeldPage.Window) (index : Nat) (input : Input) : IO String := do
  let call := input.call
  let encoded ← Sql.encodeDispatchDescriptor call.request.descriptor
  let demand ← IO.ofExcept (charges w.limits call.request.descriptor)
  let original := Enrollment.encode s call ⟨.realization input.intent, input.id, input.worker⟩
  return s!"({index}, {call.operation}::numeric, decode('{Sql.encodeBlob original.toUTF8}', 'hex'),
    {demand}, ({Decision.statement w call encoded})::text)"

private def statement (c : Identity.Config) (s : Scope) (w : HeldPage.Window)
    (history scope : String) (expected : SelectedIntent) (k : Key)
    (inputs : Array Input) : IO String := do
  unless Agent.ReservationScope.valid history && Agent.ReservationScope.valid scope do
    throw (IO.userError "invalid managed fleet binding")
  let guard ← IO.ofExcept (PostgresCursor.guardScope s.cursor)
  let origins ← IO.ofExcept (Identity.triple c)
  let values := String.intercalate "," (← inputs.mapIdxM (comparison s w)).toList
  let address := s!"request_id = {k.request} AND generation = {k.generation}"
  let claimants := (inputs.map (·.call.request.claimant)).qsort (· < ·)
  let roster := String.intercalate "," (claimants.map toString).toList
  return s!"WITH expected(idx, operation, evidence, charges, decision) AS (VALUES {values})
    SELECT (SELECT json_agg(json_build_array(idx, decision) ORDER BY idx) FROM expected)
    FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton, lineage, binding)
    CROSS JOIN {table}.registration_cursor c
    WHERE {guard} AND c.source_bound
      AND f.wire_history = decode('{history}', 'hex') AND f.scope = decode('{scope}', 'hex')
      AND f.claimants = ARRAY[{roster}]::numeric[]
      AND f.claimants = ARRAY(SELECT claimant FROM {table}.warm_workers ORDER BY claimant)
      AND EXISTS (SELECT FROM hydra_jobset_run_registry.queue_origin
        WHERE singleton AND (evaluation, realization, ledger) = {origins})
      AND EXISTS (SELECT FROM hydra_realization_registration.allocator
        WHERE singleton AND first_request = {firstRealization} AND last_request = {lastRealization})
      AND EXISTS (SELECT FROM hydra_realization_registration.bindings
        WHERE {Enrollment.child expected k})
      AND (SELECT count(*) FROM hydra_realization_registration.bindings
        WHERE {Enrollment.parent expected}) = 1
      AND NOT EXISTS (SELECT FROM expected e FULL JOIN
        (SELECT operation, evidence FROM {table}.proposal_enrollment
          WHERE scope = {Enrollment.caller s} AND {address}) saved USING (operation)
        WHERE e.evidence IS DISTINCT FROM saved.evidence)
      AND NOT EXISTS (SELECT FROM
        (SELECT operation FROM {table}.recoverable_grants WHERE {address}) g
        FULL JOIN (SELECT operation, charges FROM {table}.slot_grants WHERE {address}) h USING (operation)
        LEFT JOIN expected e USING (operation)
        WHERE g.operation IS NULL OR h.operation IS NULL OR e.operation IS NULL
          OR e.charges IS DISTINCT FROM h.charges)"

private def parse (w : HeldPage.Window) (inputs : Fin r.placements.size → Input)
    (text : String) : IO (Fin r.placements.size → Decision.View) := do
  let replies ← IO.ofExcept (Lean.Json.parse text >>= Lean.fromJson? (α := Array (Nat × String)))
  let views ← replies.mapIdxM fun i reply => do
    unless reply.1 == i do throw (IO.userError "changed comparison order")
    if h : i < r.placements.size then
      Decision.parse w (inputs ⟨i, h⟩).call reply.2
    else throw (IO.userError "unexpected comparison")
  if h : views.size = r.placements.size then
    return fun i => views[i.val]'(h.symm ▸ i.isLt)
  throw (IO.userError "missing comparison")

private def checkedInputs (d : PlacementSet.Discovery r limits item item) (k : Key) :
    Except String { inputs // d.inputs k = .ok inputs } :=
  match d.inputs k with
  | .error cause => .error cause
  | .ok inputs => .ok ⟨inputs, rfl⟩

/-- Read-only observation of an already enrolled child. The first lookup
recovers the full retained intent. The decision statement rechecks that
same registration and every operation under the original protected pins.
A missing or inconsistent group is an error, never a pending decision. -/
public def observe (read : String → IO String) (c : Identity.Config) (history scope : String)
    (rule : Rule) (expected : SelectedIntent) (k : Key) :
    IO (Observation rule c.limits expected k) := do
  unless c.scopes.isEmpty && c.policy.isNone do throw (IO.userError "expected a dedicated managed destination")
  let tx : Sql.Postgres.Transaction := fun sql _ => read sql
  let some (.realization saved) ← PostgresEnrollment.lookup (Identity.read tx c) k
    | throw (IO.userError "missing selected registration")
  let d ← IO.ofExcept (PlacementSet.discover rule c.limits expected saved)
  let d : PlacementSet.Discovery rule c.limits expected expected := d.exact ▸ d
  let ⟨inputs, h⟩ ← IO.ofExcept (checkedInputs d k)
  let s := Identity.scope tx tx c .managedWarm
  let w := HeldPage.window c.pin c.pool c.limits k.request k.request .managedWarm
  let sql ← statement c s w history scope expected k (Array.ofFn inputs)
  let views ← parse (r := rule) w inputs (← read sql)
  IO.ofExcept (classify d inputs h views)

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
