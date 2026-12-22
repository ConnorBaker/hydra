module

public import HydraCompletionPostgres.ResourceReserved
public import HydraQueuePostgres.RegistrationAdmission
public import HydraWorker.Control
import all HydraQueuePostgres.RegistrationAdmission
import HydraCompletionApi.AuthorizedCompletion
import HydraCompletionPostgres.Evidence
import HydraWorker.ReservationScope.Core
import HydraQueuePostgres.Cursor

/-! Historical observation, placement-set snapshot, and result decoding for
one authenticated managed realization. -/

namespace Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation

open Hydra.Completion ResourceReservedPostgres Hydra.Agent.Control
open DurableQueue PostgresAdmission NamedEvaluationMaterialization
open RealizationHandoff (SelectedIntent)

local notation "Tx" => Hydra.Sql.Postgres.Transaction
local notation "Input" => PlacementSet.Discovery.Input
local notation "Scope" => PostgresRegistration.Cursor.Scope

/-- Protected destination connections and original roster. The caller
supplies the selection and call previously authenticated at the producer. -/
public structure Reader where
  /-- Managed realization registry, independent of the evaluator. -/
  source : Tx
  /-- Original native reservation and completion history. -/
  ledger : Tx
  /-- Immutable source identifiers and native pool pin. -/
  config : Identity.Config

private def Reader.scope (r : Reader) := Identity.scope r.source r.ledger r.config .managedWarm
private def Reader.tx (r : Reader) := Identity.scopedLedger r.source r.ledger r.config .managedWarm
private def Reader.registration (r : Reader) (call : Decision.Call) := atKey (Identity.read r.source r.config) call
private def Reader.enrollment (r : Reader) (call : Decision.Call) : IO (Option Expected) :=
  Identity.observeEnrollment r.source r.ledger r.config .managedWarm call

/-- Expected assignment number for a call's `expected` predecessor stamp. -/
@[expose] public def expectedAssignment (call : Decision.Call) : Authorized.Assignment :=
  call.request.expected.elim 0 Nat.succ

/-- Original enrollment call (always stored with `expected = none`). -/
@[expose] public def originalCall (call : Decision.Call) : Decision.Call :=
  {call with request.expected := none}

/-- Return the unmodified authority observation after checking the exact
selection and enrollment. Reject another winner even for identical work.
No winner is an observation, never permission to make a comparison. -/
public def progress (r : Reader) (item : SelectedIntent) (call : Decision.Call) :
    IO Decision.View := do
  let orig := originalCall call
  let some original ← r.enrollment orig
    | throw (IO.userError "missing managed enrollment")
  unless original.entry = .realization item do throw (IO.userError "changed managed selection")
  unless ← PostgresEnrollment.check (r.registration orig) r.scope.binding r.config.limits
      (.realization item) original.id original.worker orig do
    throw (IO.userError "unconfirmed managed selection")
  let view ← Decision.read r.tx r.config.pin r.config.pool r.config.limits call .managedWarm
  unless view.winner = none ∨ (view.winner.map (·.row.call) = some call ∧
      view.receipt = some (.recorded (.granted (expectedAssignment call)))) do
    throw (IO.userError "changed managed winner")
  return view

/-- Reconstruct the full dispatch, including the caller's expected assignment. -/
public def dispatch (call : Decision.Call) (assignment : Authorized.Assignment) : DispatchHandle :=
  ⟨call.key, call.operation, call.request.claimant, assignment, call.request.descriptor⟩

private def receipt (r : Reader) (key : Key) := Hydra.Completion.Postgres.Evidence.read table r.tx key

/-- Read a successful immutable outcome before its receipt, on the same
guarded history. The supplied decoder must bind the bytes to this dispatch.
A non-success or another assignment discloses no result. -/
public def readResult {Evidence : DispatchHandle → Type}
    (decode : ∀ h, ByteArray → Option (Evidence h)) (r : Reader)
    (item : SelectedIntent) (call : Decision.Call) (assignment : Authorized.Assignment) :
    IO (Option (Evidence (dispatch call assignment))) := do
  let view ← progress r item call
  unless view.entry = .terminal assignment .succeeded do return none
  let .terminal (.succeeded bytes) ← receipt r call.key
    | throw (IO.userError "missing managed terminal evidence")
  let some result := decode (dispatch call assignment) bytes
    | throw (IO.userError "invalid managed terminal evidence")
  return some result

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

private def comparison (s : Scope) (w : HeldPage.Window) (index : Nat) (input : Input) : IO String := do
  let call := input.call
  let encoded ← Sql.encodeDispatchDescriptor call.request.descriptor
  let demand ← IO.ofExcept (charges w.limits call.request.descriptor)
  let original := Enrollment.encode s call ⟨.realization input.intent, input.id, input.worker⟩
  return s!"({index}, {call.operation}::numeric, {PostgresSql.sqlText original}, {demand}, ({Decision.statement w call encoded})::text)"

private def statement (c : Identity.Config) (s : Scope) (w : HeldPage.Window)
    (history scope : String) (expected : SelectedIntent) (k : Key) (inputs : Array Input) : IO String := do
  unless Agent.ReservationScope.valid history && Agent.ReservationScope.valid scope do
    throw (IO.userError "invalid managed fleet binding")
  let guard ← IO.ofExcept (PostgresCursor.guardScope s.cursor)
  let origins ← IO.ofExcept (Identity.triple c)
  let values := String.intercalate "," (← inputs.mapIdxM (comparison s w)).toList
  let address := PostgresSql.parentKey k
  let claimants := (inputs.map (·.call.request.claimant)).qsort (· < ·)
  let roster := String.intercalate "," (claimants.map toString).toList
  return s!"WITH expected(idx, operation, evidence, charges, decision) AS (VALUES {values})
    SELECT (SELECT json_agg(json_build_array(idx, decision) ORDER BY idx) FROM expected)
    FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton, lineage, binding)
    CROSS JOIN {table}.registration_cursor c
    WHERE {guard} AND c.source_bound AND {PostgresSql.warmFleetMatch table history scope roster}
      AND EXISTS (SELECT FROM hydra_jobset_run_registry.queue_origin WHERE singleton AND (evaluation, realization, ledger) = {origins})
      AND EXISTS (SELECT FROM hydra_realization_registration.allocator WHERE singleton AND first_request = {firstRealization} AND last_request = {lastRealization})
      AND EXISTS (SELECT FROM hydra_realization_registration.bindings WHERE {Enrollment.child expected k})
      AND (SELECT count(*) FROM hydra_realization_registration.bindings WHERE {Enrollment.parent expected}) = 1
      AND NOT EXISTS (SELECT FROM expected e FULL JOIN (SELECT operation, evidence FROM {table}.proposal_enrollment WHERE scope = {Enrollment.caller s} AND {address}) saved USING (operation) WHERE e.evidence IS DISTINCT FROM saved.evidence)
      AND NOT EXISTS (SELECT FROM (SELECT operation FROM {table}.recoverable_grants WHERE {address}) g
        FULL JOIN (SELECT operation, charges FROM {table}.slot_grants WHERE {address}) h USING (operation)
        LEFT JOIN expected e USING (operation)
        WHERE g.operation IS NULL OR h.operation IS NULL OR e.operation IS NULL OR e.charges IS DISTINCT FROM h.charges)"

private def statementWithRoster (c : Identity.Config) (s : Scope) (w : HeldPage.Window)
    (history scope : String) (expected : SelectedIntent) (k : Key) (inputs : Array Input)
    (fleetClaimants : Array UInt64) : IO String := do
  unless Agent.ReservationScope.valid history && Agent.ReservationScope.valid scope do
    throw (IO.userError "invalid managed fleet binding")
  let guard ← IO.ofExcept (PostgresCursor.guardScope s.cursor)
  let origins ← IO.ofExcept (Identity.triple c)
  let values := String.intercalate "," (← inputs.mapIdxM (comparison s w)).toList
  let address := PostgresSql.parentKey k
  let claimants := fleetClaimants.qsort (· < ·)
  let roster := String.intercalate "," (claimants.map toString).toList
  return s!"WITH expected(idx, operation, evidence, charges, decision) AS (VALUES {values})
    SELECT (SELECT json_agg(json_build_array(idx, decision) ORDER BY idx) FROM expected)
    FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton, lineage, binding)
    CROSS JOIN {table}.registration_cursor c
    WHERE {guard} AND c.source_bound AND {PostgresSql.warmFleetMatch table history scope roster}
      AND EXISTS (SELECT FROM hydra_jobset_run_registry.queue_origin WHERE singleton AND (evaluation, realization, ledger) = {origins})
      AND EXISTS (SELECT FROM hydra_realization_registration.allocator WHERE singleton AND first_request = {firstRealization} AND last_request = {lastRealization})
      AND EXISTS (SELECT FROM hydra_realization_registration.bindings WHERE {Enrollment.child expected k})
      AND (SELECT count(*) FROM hydra_realization_registration.bindings WHERE {Enrollment.parent expected}) = 1
      AND NOT EXISTS (SELECT FROM expected e FULL JOIN (SELECT operation, evidence FROM {table}.proposal_enrollment WHERE scope = {Enrollment.caller s} AND {address}) saved USING (operation) WHERE e.evidence IS DISTINCT FROM saved.evidence)
      AND NOT EXISTS (SELECT FROM (SELECT operation FROM {table}.recoverable_grants WHERE {address}) g
        FULL JOIN (SELECT operation, charges FROM {table}.slot_grants WHERE {address}) h USING (operation)
        LEFT JOIN expected e USING (operation)
        WHERE g.operation IS NULL OR h.operation IS NULL OR e.operation IS NULL OR e.charges IS DISTINCT FROM h.charges)"

private def parse (w : HeldPage.Window) (inputs : Fin r.placements.size → Input) (text : String) :
    IO (Fin r.placements.size → Decision.View) := do
  let replies ← IO.ofExcept (PostgresSql.parseJsonAs (α := Array (Nat × String)) text)
  let views ← replies.mapIdxM fun i reply => do
    unless reply.1 == i do throw (IO.userError "changed comparison order")
    if h : i < r.placements.size then Decision.parse w (inputs ⟨i, h⟩).call reply.2
    else throw (IO.userError "unexpected comparison")
  if h : views.size = r.placements.size then return fun i => views[i.val]'(h.symm ▸ i.isLt)
  throw (IO.userError "missing comparison")

private def checkedInputs (d : PlacementSet.Discovery r limits item item) (k : Key) :
    Except String { inputs // d.inputs k = .ok inputs } :=
  match d.inputs k with | .error cause => .error cause | .ok inputs => .ok ⟨inputs, rfl⟩

/-- Read-only observation of an already enrolled child. The first lookup
recovers the full retained intent. The decision statement rechecks that
same registration and every operation under the original protected pins.
A missing or inconsistent group is an error, never a pending decision. -/
public def observe (read : String → IO String) (c : Identity.Config) (history scope : String)
    (rule : Rule) (expected : SelectedIntent) (k : Key) : IO (Observation rule c.limits expected k) := do
  unless c.scopes.isEmpty && c.policy.isNone do throw (IO.userError "expected a dedicated managed destination")
  let tx : Tx := fun sql _ => read sql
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

/-- Read-only observation of an already enrolled child against an expanded
fleet roster (`fleetClaimants`), allowing pre-expansion realizations whose
`rule.placements` is a strict prefix of the current fleet membership. -/
public def observeWithRoster (read : String → IO String) (c : Identity.Config) (history scope : String)
    (rule : Rule) (expected : SelectedIntent) (k : Key)
    (fleetClaimants : Array UInt64) : IO (Observation rule c.limits expected k) := do
  unless c.scopes.isEmpty && c.policy.isNone do throw (IO.userError "expected a dedicated managed destination")
  let tx : Tx := fun sql _ => read sql
  let some (.realization saved) ← PostgresEnrollment.lookup (Identity.read tx c) k
    | throw (IO.userError "missing selected registration")
  let d ← IO.ofExcept (PlacementSet.discover rule c.limits expected saved)
  let d : PlacementSet.Discovery rule c.limits expected expected := d.exact ▸ d
  let ⟨inputs, h⟩ ← IO.ofExcept (checkedInputs d k)
  let s := Identity.scope tx tx c .managedWarm
  let w := HeldPage.window c.pin c.pool c.limits k.request k.request .managedWarm
  let sql ← statementWithRoster c s w history scope expected k (Array.ofFn inputs) fleetClaimants
  let views ← parse (r := rule) w inputs (← read sql)
  IO.ofExcept (classify d inputs h views)

/-- The exact dispatch that indexes the decoded result is the winning
assignment, including after unused retirement and replanning. -/
public structure PlacementResult (Evidence : DispatchHandle → Type)
    (o : Observation r limits item key) where
  /-- Original position in the complete enrollment. -/
  index : Fin r.placements.size
  /-- The winning operation, assignment and charge at the grouped read. -/
  grant : Decision.Grant
  /-- The group identifies this exact index and grant. -/
  chosen : o.winner = some (index, grant)
  /-- The winning assignment succeeded at the grouped read. -/
  success : o.entry = .terminal grant.row.assignment .succeeded
  /-- The decoder result for the winning dispatch at this index. -/
  evidence : Evidence (dispatch grant.row.call grant.row.assignment)

/-- Both registration and receipt reads must use the same read-only port.
A write request fails before reaching the supplied reader. -/
public def resultReader (read : String → IO String) (c : Identity.Config) : Reader :=
  let tx := PostgresSql.readOnlyTx "write during placement observation" read
  ⟨tx, tx, c⟩

/-- Preserve unassigned, refused and unsuccessful comparisons. After an
observed success, a missing or changed decision is an error. -/
public def readPlacementResult {Evidence : DispatchHandle → Type}
    (decode : ∀ h, ByteArray → Option (Evidence h))
    (read : String → IO String) (c : Identity.Config) (history scope : String)
    (r : Rule) (expected : SelectedIntent) (k : Key) :
    IO (Σ o : Observation r c.limits expected k, Option (PlacementResult Evidence o)) := do
  let o ← observe read c history scope r expected k
  match o.winner.attach with
  | none => return ⟨o, none⟩
  | some ⟨(i, grant), pick⟩ =>
    if success : o.entry = .terminal grant.row.assignment .succeeded then
      let some result ← readResult decode (resultReader read c) expected grant.row.call grant.row.assignment
        | throw (IO.userError "missing successful placement receipt")
      return ⟨o, some ⟨i, grant, pick, success, result⟩⟩
    else return ⟨o, none⟩

/-- Variant of `readPlacementResult` accepting an explicit current fleet roster
for reading pre-expansion historical realizations after group expansion. -/
public def readPlacementResultWithRoster {Evidence : DispatchHandle → Type}
    (decode : ∀ h, ByteArray → Option (Evidence h))
    (read : String → IO String) (c : Identity.Config) (history scope : String)
    (r : Rule) (expected : SelectedIntent) (k : Key) (fleetClaimants : Array UInt64) :
    IO (Σ o : Observation r c.limits expected k, Option (PlacementResult Evidence o)) := do
  let o ← observeWithRoster read c history scope r expected k fleetClaimants
  match o.winner.attach with
  | none => return ⟨o, none⟩
  | some ⟨(i, grant), pick⟩ =>
    if success : o.entry = .terminal grant.row.assignment .succeeded then
      let some result ← readResult decode (resultReader read c) expected grant.row.call grant.row.assignment
        | throw (IO.userError "missing successful placement receipt")
      return ⟨o, some ⟨i, grant, pick, success, result⟩⟩
    else return ⟨o, none⟩

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
