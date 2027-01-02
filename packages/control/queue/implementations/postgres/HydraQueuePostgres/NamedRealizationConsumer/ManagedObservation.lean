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

private def receipt (r : Reader) (key : Key) := Hydra.Completion.Postgres.Evidence.read table r.tx key

/-- Read a successful immutable outcome before its receipt, on the same
guarded history. The supplied decoder must bind the bytes to this dispatch.
A non-success or another assignment discloses no result. -/
public def readResult {Evidence : DispatchHandle → Type}
    (decode : ∀ h, ByteArray → Option (Evidence h)) (r : Reader)
    (item : SelectedIntent) (call : Decision.Call) (assignment : Authorized.Assignment) :
    IO (Option (Evidence (call.handle assignment))) := do
  let view ← progress r item call
  unless view.entry = .terminal assignment .succeeded do return none
  let .terminal (.succeeded bytes) ← receipt r call.key
    | throw (IO.userError "missing managed terminal evidence")
  let some result := decode (call.handle assignment) bytes
    | throw (IO.userError "invalid managed terminal evidence")
  return some result

/-- Construct the exact call for an enrolled alternative at `assignment`.
Assignment 0 has `expected = none`; replacement assignment `n + 1` has `expected = some n`. -/
@[expose] public def callAt (call : Decision.Call) (n : Authorized.Assignment) : Decision.Call :=
  {call with request.expected := match n with | 0 => none | k + 1 => some k}

/-- A durable refusal can precede even the first reservation. -/
public abbrev Unchosen (view : Decision.Comparison) :=
  (view.receipt = none ∨ view.receipt = some (.recorded .rejected)) ∧ view.charged = none

/-- A non-winning alternative is either unchosen or holds a strictly older
superseded assignment (e.g., retired unused before replanning). -/
public abbrev PriorOrUnchosen (view : Decision.Comparison) (winning : Authorized.Assignment) :=
  Unchosen view ∨
    ∃ prev, prev < winning ∧ view.receipt = some (.recorded (.granted prev)) ∧ view.charged.isSome

-- Test the observed receipt, not every assignment below the winner.
private instance (c : Decision.Comparison) (n : Authorized.Assignment) : Decidable (PriorOrUnchosen c n) :=
  decidable_of_iff (Unchosen c ∨ c.receipt.any fun
    | .recorded (.granted k) => decide (k < n) && c.charged.isSome
    | _ => false) (by
      apply or_congr_right
      rw [Option.any_eq_true]
      grind [cases GrantRecovery.Result, cases GrantRecovery.Receipt])

/-- The winning operation matches the enrolled offer at its exact assignment.
For assignment 0 the enrolled view also carries the direct receipt and hold. -/
public abbrev AtIndex (view : Decision.Comparison) (input : Input) (grant : Decision.Grant) :=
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
  /-- Only the original receipt and its own hold vary by placement. -/
  comparisons : Fin r.placements.size → Decision.Comparison
  checked : ∀ i, (comparisons i).matchesWinner (inputs i).call (winner.map Prod.snd)
  selected : match (generalizing := false) winner with
    | none => entry.assignment = none ∧ ∀ i, Unchosen (comparisons i)
    | some (i, g) => entry.assignment = some g.row.assignment ∧ AtIndex (comparisons i) (inputs i) g ∧
        ∀ j, j ≠ i → PriorOrUnchosen (comparisons j) g.row.assignment

variable {r : Rule} {limits : Array ResourceReservation.Limit} {item : SelectedIntent} {key : Key}

/-- Point projection at the same cut, without another read. -/
@[expose] public def Observation.views (o : Observation r limits item key) (i : Fin r.placements.size) :=
  (o.comparisons i).view o.entry (o.winner.map Prod.snd)

public theorem Observation.coherent (o : Observation r limits item key) (i : Fin r.placements.size) :
    (o.views i).entry = o.entry ∧ (o.views i).winner = o.winner.map Prod.snd ∧
      Decision.consistent (o.inputs i).call (o.views i) = true := by
  refine ⟨rfl, rfl, ?_⟩
  rw [Decision.consistent, Bool.and_eq_true]
  refine ⟨beq_iff_eq.mpr ?_, o.checked i⟩
  have h := o.selected
  cases win : o.winner <;> rw [win] at h <;> simp only [views, Decision.Comparison.view, win] <;> exact h.1

private def classify (d : PlacementSet.Discovery r limits item item)
    (inputs : Fin r.placements.size → Input) (original : d.inputs key = .ok inputs)
    (reply : (Authorized.Entry × Option Decision.Grant) × (Fin r.placements.size → Decision.Comparison)) :
    Except String (Observation r limits item key) := do
  let ((entry, current), rows) := reply
  let checked (grant : Option Decision.Grant) := ∀ i, (rows i).matchesWinner (inputs i).call grant
  match current with
  | none =>
    if ok : entry.assignment = none ∧ checked none ∧ ∀ i, Unchosen (rows i) then
      return ⟨d, inputs, original, entry, none, rows, ok.2.1, ok.1, ok.2.2⟩
  | some g =>
    let some i := Fin.find? (n := r.placements.size)
        (fun i => decide ((inputs i).call.operation = g.row.call.operation))
      | throw "unregistered managed winner"
    if ok : entry.assignment = some g.row.assignment ∧ checked (some g) ∧ AtIndex (rows i) (inputs i) g ∧
        ∀ j, j ≠ i → PriorOrUnchosen (rows j) g.row.assignment then
      return ⟨d, inputs, original, entry, some (i, g), rows, ok.2.1, ok.1, ok.2.2⟩
  throw "inconsistent placement decisions"

/-- Factor out a shared stretch of the original enrollment without depending
on JSON field order or escaping. A missed hint just sends the whole record. -/
private def pieces (text : String) (shared : ByteArray) :
    Option { parts : ByteArray × ByteArray // parts.1 ++ shared ++ parts.2 = text.toUTF8 } := do
  guard (!shared.isEmpty)
  let marker := "\"evidence\":\""
  let start := (← text.find? marker).offset.byteIdx + marker.utf8ByteSize
  let bytes := text.toUTF8
  let stop := start + shared.size
  if h : stop ≤ bytes.size ∧ bytes.extract start stop = shared then
    return ⟨(bytes.extract 0 start, bytes.extract stop bytes.size), by
      dsimp only
      rw [← h.2, ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right (show start ≤ stop by omega),
        ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right h.1, ByteArray.extract_zero_size]⟩
  else none

-- The SQL CASE rejoins the middle exactly once per row. A null tail
-- selects the unsplit representation, even if every hint missed.
private def comparison (shared : ByteArray) (s : Scope) (w : HeldPage.Window) (index : Nat) (input : Input) : IO String := do
  let call := input.call
  let encoded ← ResourceReservedPostgres.encodeDispatchDescriptorPg call.request.descriptor
  let demand ← IO.ofExcept (charges w.limits call.request.descriptor)
  let original := Enrollment.encode s call ⟨.realization input.intent, input.id, input.worker⟩
  let parts := match pieces original shared with
    | some ⟨(a, b), _⟩ => s!"{Hydra.Sql.Postgres.sqlBytes a}, {Hydra.Sql.Postgres.sqlBytes b}"
    | none => s!"{Hydra.Sql.Postgres.sqlUtf8Bytes original}, NULL::bytea"
  return s!"({index}, {call.operation}::numeric, {parts}, {demand}, {Decision.comparisonArguments call encoded})"

private def statement (c : Identity.Config) (s : Scope) (w : HeldPage.Window)
    (history scope : String) (expected : SelectedIntent) (k : Key) (inputs : Array Input)
    (fleetClaimants : Option (Array UInt64) := none) : IO String := do
  unless Agent.ReservationScope.valid history && Agent.ReservationScope.valid scope do
    throw (IO.userError "invalid managed fleet binding")
  let guard ← IO.ofExcept (PostgresCursor.guardScope s.cursor)
  let origins ← IO.ofExcept (Identity.triple c)
  let shared := if inputs.size > 1 then (Hydra.Sql.encodeBlob expected.evidence).toUTF8 else ByteArray.empty
  let values := String.intercalate "," (← inputs.mapIdxM (comparison shared s w)).toList
  let address := PostgresSql.parentKey k
  let claimants := (fleetClaimants.getD (inputs.map (·.call.request.claimant))).qsort (· < ·)
  let roster := String.intercalate "," (claimants.map toString).toList
  let fleetMatch ← IO.ofExcept (PostgresSql.warmFleetMatch? table history scope roster)
  let origin := s!"EXISTS (SELECT FROM hydra_jobset_run_registry.queue_origin WHERE singleton AND (evaluation, realization, ledger) = {origins})"
  let allocator := s!"EXISTS (SELECT FROM hydra_realization_registration.allocator WHERE singleton AND first_request = {firstRealization} AND last_request = {lastRealization})"
  let enrollment := s!"{table}.proposal_enrollment WHERE scope = {Enrollment.caller s} AND {address}"
  let enrollmentMismatch := s!"EXISTS (SELECT FROM expected e FULL JOIN (SELECT operation, evidence FROM {enrollment}) saved USING (operation) WHERE e.evidence IS DISTINCT FROM saved.evidence)"
  let grantMismatch := s!"EXISTS (SELECT FROM (SELECT operation FROM {table}.recoverable_grants WHERE {address}) g
          FULL JOIN (SELECT operation, charges FROM {table}.slot_grants WHERE {address}) h USING (operation)
          LEFT JOIN expected e USING (operation)
          WHERE g.operation IS NULL OR h.operation IS NULL OR e.operation IS NULL OR e.charges IS DISTINCT FROM h.charges)"
  -- One nullable request drives both the winner and every comparison. The
  -- cursor guard pins this same pool binding and lineage, even on an empty history.
  return s!"SELECT (
    WITH expected(idx, operation, evidence, charges, decision) AS (
      SELECT i.idx, i.operation,
        CASE WHEN i.tail_part IS NULL THEN i.head_part
             ELSE i.head_part || {Hydra.Sql.Postgres.sqlBytes shared} || i.tail_part END,
        i.charges, {Decision.indexedComparison}
      FROM (VALUES {values}) i(idx, operation, head_part, tail_part, charges, claimant, predecessor, descriptor)
      {Decision.indexedJoins}),
    matched AS (
      SELECT json_build_array(json_build_array({Decision.authorityColumns}),
        (SELECT json_agg(json_build_array(idx, decision) ORDER BY idx) FROM expected)) AS decisions
      FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton, lineage, binding)
      CROSS JOIN {table}.registration_cursor c
      WHERE {guard} AND c.source_bound AND {fleetMatch}
        AND {origin} AND {allocator}
        AND EXISTS (SELECT FROM hydra_realization_registration.bindings WHERE {Enrollment.child expected k})
        AND (SELECT count(*) FROM hydra_realization_registration.bindings WHERE {Enrollment.parent expected}) = 1
        AND NOT {enrollmentMismatch} AND NOT {grantMismatch}
    )
    SELECT COALESCE(
      (SELECT decisions::text FROM matched LIMIT 1),
      (SELECT json_build_object(
        'diagnostic', true,
        'poolMatched', EXISTS (SELECT FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton, lineage, binding) WHERE {fleetMatch}),
        'cursorBound', EXISTS (SELECT FROM {table}.pool p JOIN {table}.warm_fleet f USING (singleton, lineage, binding) CROSS JOIN {table}.registration_cursor c WHERE {guard} AND c.source_bound),
        'originMatched', {origin}, 'allocatorMatched', {allocator},
        'childCount', (SELECT count(*) FROM hydra_realization_registration.bindings WHERE {Enrollment.child expected k}),
        'parentCount', (SELECT count(*) FROM hydra_realization_registration.bindings WHERE {Enrollment.parent expected}),
        'enrollmentCount', (SELECT count(*) FROM {enrollment}),
        'enrollmentMismatch', {enrollmentMismatch},
        'grantCount', (SELECT count(*) FROM {table}.recoverable_grants WHERE {address}),
        'slotGrantCount', (SELECT count(*) FROM {table}.slot_grants WHERE {address}),
        'grantMismatch', {grantMismatch}
      )::text)
    )) FROM (SELECT 1) anchor {Decision.authorityJoins k}"

private structure ObservationDiagnostic where
  diagnostic : Bool
  poolMatched : Bool
  cursorBound : Bool
  originMatched : Bool
  allocatorMatched : Bool
  childCount : Nat
  parentCount : Nat
  enrollmentCount : Nat
  enrollmentMismatch : Bool
  grantCount : Nat
  slotGrantCount : Nat
  grantMismatch : Bool
  deriving Lean.FromJson

/-- Decode one generation header and the comparisons in placement order.
Distinguishes a fresh unenrolled child (valid pending/unassigned state during
a READ COMMITTED race between `bindings` and `proposal_enrollment`) from
missing, partial, or corrupt enrollment and pin mismatches. -/
public def parseReply (w : HeldPage.Window) (inputs : Fin r.placements.size → Input) (text : String) :
    IO ((Authorized.Entry × Option Decision.Grant) × (Fin r.placements.size → Decision.Comparison)) := do
  if text.trimAscii.isEmpty then
    throw (IO.userError "managed observation invariant failure: empty database reply (bytes=0)")
  let invalid := fun message => IO.userError s!"managed observation invariant failure: {message} (bytes={text.utf8ByteSize})"
  let json ← IO.ofExcept <| (Lean.Json.parse text).mapError fun err =>
    s!"managed observation invariant failure: invalid JSON reply (bytes={text.utf8ByteSize}): {err}"
  match json with
  | .obj _ =>
    let .ok diag := Lean.fromJson? (α := ObservationDiagnostic) json
      | throw (invalid "unrecognized diagnostic object")
    unless diag.diagnostic do throw (invalid "unexpected non-diagnostic object")
    if diag.poolMatched && diag.cursorBound && diag.originMatched && diag.allocatorMatched &&
        diag.childCount == 1 && diag.parentCount == 1 &&
        diag.enrollmentCount == 0 && diag.grantCount == 0 && diag.slotGrantCount == 0 then
      throw (IO.userError "managed observation invariant failure: fresh unenrolled child (pool=true cursor=true origin=true allocator=true child=1 parent=1 enrollments=0 grants=0 slotGrants=0)")
    throw (IO.userError s!"managed observation invariant failure: pool={diag.poolMatched} cursor={diag.cursorBound} origin={diag.originMatched} allocator={diag.allocatorMatched} child={diag.childCount} parent={diag.parentCount} enrollments={diag.enrollmentCount} enrollmentMismatch={diag.enrollmentMismatch} grants={diag.grantCount} slotGrants={diag.slotGrantCount} grantMismatch={diag.grantMismatch}")
  | .arr _ =>
    let .ok ((status, current), rows) := Lean.fromJson? (α :=
        (Lean.Json × Lean.Json) × Array (Nat × Lean.Json × Lean.Json)) json
      | throw (invalid "invalid comparison array")
    let missing := IO.userError "missing comparison"
    let first ← if h : 0 < r.placements.size then pure (inputs ⟨0, h⟩) else throw missing
    let header ← Decision.parseHeader w first.call.key status current
    let comparisons ← rows.mapIdxM fun i (idx, receipt, original) => do
      unless idx == i do throw (IO.userError "changed comparison order")
      if h : i < r.placements.size then
        Decision.parseComparison w first.call.key (inputs ⟨i, h⟩).call receipt original
      else throw (IO.userError "unexpected comparison")
    if h : comparisons.size = r.placements.size then return (header, fun i => comparisons[i.val]'(h.symm ▸ i.isLt))
    throw missing
  | _ => throw (invalid "unexpected JSON reply type")

private def checkedInputs (d : PlacementSet.Discovery r limits item item) (k : Key) :
    Except String { inputs // d.inputs k = .ok inputs } :=
  match d.inputs k with | .error cause => .error cause | .ok inputs => .ok ⟨inputs, rfl⟩

/-- Read-only observation of an already enrolled child. The first lookup
recovers the full retained intent. The decision statement rechecks that
same registration and every operation under the original protected pins.
When `fleetClaimants` is supplied, matches against the expanded fleet roster. -/
public def observe (read : String → IO String) (c : Identity.Config) (history scope : String)
    (rule : Rule) (expected : SelectedIntent) (k : Key)
    (fleetClaimants : Option (Array UInt64) := none) : IO (Observation rule c.limits expected k) := do
  unless c.scopes.isEmpty && c.policy.isNone do throw (IO.userError "expected a dedicated managed destination")
  let tx : Tx := fun sql _ => read sql
  let some (.realization saved) ← PostgresEnrollment.lookup (Identity.read tx c) k
    | throw (IO.userError "missing selected registration")
  let d ← IO.ofExcept (PlacementSet.discover rule c.limits expected saved)
  let d : PlacementSet.Discovery rule c.limits expected expected := d.exact ▸ d
  let ⟨inputs, h⟩ ← IO.ofExcept (checkedInputs d k)
  let s := Identity.scope tx tx c .managedWarm
  let w := HeldPage.window c.pin c.pool c.limits k.request k.request .managedWarm
  let sql ← statement c s w history scope expected k (Array.ofFn inputs) fleetClaimants
  let reply ← parseReply (r := rule) w inputs (← read sql)
  IO.ofExcept (classify d inputs h reply)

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
  evidence : Evidence (grant.row.call.handle grant.row.assignment)

/-- Both registration and receipt reads must use the same read-only port.
A write request fails before reaching the supplied reader. -/
public def resultReader (read : String → IO String) (c : Identity.Config) : Reader :=
  let tx := Hydra.Sql.Postgres.readOnlyTx "write during placement observation" read
  ⟨tx, tx, c⟩

/-- Preserve unassigned, refused and unsuccessful comparisons. After an
observed success, reads the terminal receipt directly without re-running
enrollment or decision checks. When `fleetClaimants` is supplied, matches
against the expanded fleet roster. -/
public def readPlacementResult {Evidence : DispatchHandle → Type}
    (decode : ∀ h, ByteArray → Option (Evidence h))
    (read : String → IO String) (c : Identity.Config) (history scope : String)
    (r : Rule) (expected : SelectedIntent) (k : Key)
    (fleetClaimants : Option (Array UInt64) := none) :
    IO (Σ o : Observation r c.limits expected k, Option (PlacementResult Evidence o)) := do
  let o ← observe read c history scope r expected k fleetClaimants
  match o.winner.attach with
  | none => return ⟨o, none⟩
  | some ⟨(i, grant), pick⟩ =>
    if success : o.entry = .terminal grant.row.assignment .succeeded then
      let .terminal (.succeeded bytes) ← receipt (resultReader read c) k
        | throw (IO.userError "missing successful placement receipt")
      let some result := decode (grant.row.call.handle grant.row.assignment) bytes
        | throw (IO.userError "invalid managed terminal evidence")
      return ⟨o, some ⟨i, grant, pick, success, result⟩⟩
    else return ⟨o, none⟩

end Hydra.Controller.NamedRealizationConsumer.Postgres.ManagedObservation
