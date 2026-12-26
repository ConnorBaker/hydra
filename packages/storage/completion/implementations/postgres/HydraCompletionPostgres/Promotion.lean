module

public import HydraCompletionPostgres.Gate
import HydraFoundation.Hex
import Lean.Data.Json

/-!
# Direct physical PostgreSQL promotion

The deployment pins the old endpoint and its direct physical standby, their
shared system identifier, and the old timeline. All application transactions
participate in the gate. A verified candidate can recover the exact cutoff
once it has applied the old writer's durable fence. Loss of the old SQL
connection by itself supplies no proof of exclusion.
-/

namespace Hydra.Completion.Postgres.Promotion

open Lean (FromJson ToJson fromJson? toJson Json)

open Hydra.Completion.Promotion

open Hydra.Completion.Postgres.Gate (Connection)

/-- A direct primary-to-standby promotion. Endpoints are trusted, distinct
libpq destinations bound to the corresponding exact routing identities.
The standby follows the named source timeline. Administrators must exclude
other promoters, rewind, restore, and replacement of these destinations
while this handoff is pending. -/
public structure Plan where
  request : Request
  old : Connection
  candidate : Connection
  systemId : Nat
  sourceTimeline : Nat

/-- Interpret PostgreSQL's two unsigned 32-bit hex halves as a byte position. -/
public def lsn? (encoded : String) : Option Nat := do
  let [high, low] := encoded.splitOn "/" | none
  return (← Hydra.Hex.parseUInt32Hex? high) * UInt32.size + (← Hydra.Hex.parseUInt32Hex? low)

private def fields (line : String) : List String :=
  (line.replace "\t" " " |>.splitOn " ").filter (!·.isEmpty)

/-- Recover the direct parent's fork point from a timeline history file.
The reported ancestor rows must increase in timeline and switch position.
An older common ancestor cannot stand in for the exact source timeline. -/
public def directFork? (history : String) (parent child : Nat) : Option Nat := do
  if parent = 0 ∨ child ≤ parent then none else
  let rows := (history.splitOn "\n").map (·.trimAscii.toString) |>.filter
    (fun line => !line.isEmpty && !line.startsWith "#")
  let (timeline, offset) ← rows.foldlM (fun (previous, priorOffset) line => do
    let timeline :: switch :: _ := fields line | none
    let timeline ← timeline.toNat?
    let offset ← lsn? switch
    if previous < timeline ∧ timeline < child ∧ priorOffset ≤ offset then
      some (timeline, offset)
    else none) (0, 0)
  if timeline = parent then some offset else none

private def writerTimeline :=
  "upper(left(pg_catalog.pg_walfile_name(pg_catalog.pg_current_wal_insert_lsn()), 8))"

private def systemIdQuery := "(SELECT system_identifier::text FROM pg_catalog.pg_control_system())"

private def sourceCheckpoint := "(SELECT timeline_id FROM pg_catalog.pg_control_checkpoint())"

/-- Validate that a promotion plan has distinct endpoints, valid system ID/timeline,
and a matching `postgres:<systemId>` lineage watermark. -/
public def Plan.valid (plan : Plan) : Bool :=
  plan.request.valid && plan.request.expected.writer != plan.request.candidate.writer &&
    plan.old.database != plan.candidate.database && plan.systemId > 0 &&
    plan.sourceTimeline > 0 && plan.sourceTimeline < UInt32.size &&
    plan.request.watermark.lineage == s!"postgres:{plan.systemId}" &&
    plan.request.watermark.offset < UInt64.size

/-- A promotion plan validated against `Plan.valid`. -/
public structure VerifiedPlan where
  private mk ::
  /-- Underlying promotion plan. -/
  plan : Plan
  /-- Proof that the plan passed `Plan.valid`. -/
  isValid : plan.valid = true

/-- Validate a `Plan`, returning a proof-carrying `VerifiedPlan` on success. -/
public def VerifiedPlan.ofPlan? (plan : Plan) : Option VerifiedPlan :=
  if h : plan.valid = true then some ⟨plan, h⟩ else none

private def writerAssertion (plan : Plan) (timeline : Nat) : String :=
  s!"DO $$ BEGIN
    IF pg_catalog.pg_is_in_recovery() OR {systemIdQuery} <> '{plan.systemId}'
       OR {writerTimeline} <> upper(lpad(to_hex({timeline}::bigint), 8, '0'))
       OR pg_catalog.current_setting('fsync') <> 'on' THEN
      RAISE EXCEPTION 'unverified PostgreSQL writer identity';
    END IF;
  END $$"

/-- An admitted scalar read held for replay on this plan's direct standby.
The query must be a trusted, side-effect-free SELECT yielding one non-null
text value. Its insertion position bounds the snapshot from above. -/
public structure ReadCut where
  private mk ::
  private plan : Plan
  private database : String
  private standbyDirectory : Option String
  /-- The original SELECT, including the generation or other lookup key. -/
  statement : String
  /-- Conservative upper bound sampled after the SELECT on the writer. -/
  required : Position
  private value : String

private def readBatch (plan : Plan) (statement : String) : String :=
  s!"{writerAssertion plan plan.sourceTimeline};
    SELECT json_build_array(pg_catalog.current_database(), ({statement})::text)
      WHERE {Gate.dedicated};
    SELECT pg_catalog.pg_current_wal_insert_lsn()::text"

private def decodeRead (plan : Plan) (statement result : String)
    (standbyDirectory : Option String) : Option ReadCut := do
  let [row, bound] := result.splitOn "\n" | none
  let .ok (database, value) := Json.parse row >>= fromJson? (α := String × String) | none
  let offset ← lsn? bound
  guard (plan.request.watermark.offset ≤ offset)
  return ⟨plan, database, standbyDirectory, statement, ⟨plan.request.watermark.lineage, offset⟩, value⟩

private def Plan.readTransaction (plan : Plan) (pin : Option Gate.WriterPin) : String → IO String :=
  match pin with
  | none => Gate.transaction plan.old plan.request.scope plan.request.expected
  | some expected => Gate.pinnedTransaction plan.old plan.request.scope plan.request.expected expected

/-- Read through the open dedicated gate. Sample the WAL insertion point in
the next statement of the same session, before dropping the admission lock.
The caller supplies a current route and trusted query as for Gate.transaction.
For a protected local pair, supply the writer pin and the independently
retained canonical directory of its distinct standby. Each retry checks the
latter on the replay connection. No answer is published here. -/
public def Plan.captureRead (plan : Plan) (statement : String)
    (pin : Option Gate.WriterPin := none) (standbyDirectory : Option String := none) : IO ReadCut := do
  if h : plan.valid && standbyDirectory.all (fun path =>
      path.startsWith "/" && pin.any (fun writer => writer.directory != path)) then
    let verified : VerifiedPlan := ⟨plan, (Bool.and_eq_true _ _ |>.mp h).1⟩
    let result ← verified.plan.readTransaction pin
      (readBatch verified.plan statement)
    let some cut := decodeRead verified.plan statement result standbyDirectory
      | throw (IO.userError "missing or invalid PostgreSQL read or insertion bound")
    return cut
  else throw (IO.userError "invalid PostgreSQL read plan")

private structure Replica where
  directory : Option String
  database : String
  systemId : String
  standby : Bool
  checkpoint : Nat
  target : String
  receiving : Option Nat
  active : Bool
  replay : Option String
  deriving FromJson

private def appliedRead (cut : ReadCut) (row : Replica) : Option (Position × String) := do
  let source := cut.plan.sourceTimeline
  guard (row.directory = cut.standbyDirectory ∧ row.database = cut.database ∧
    row.systemId = toString cut.plan.systemId ∧
    row.standby ∧ row.active ∧ row.checkpoint = source ∧ row.receiving = some source ∧
    (row.target = "current" ∨ row.target = toString source))
  let offset ← row.replay >>= lsn?
  let position : Position := ⟨s!"postgres:{row.systemId}", offset⟩
  guard (position.Covers cut.required)
  return (position, cut.value)

private def observeReplica (cut : ReadCut) : IO Replica := do
  let request := cut.plan.request
  -- Avoid requiring permission to inspect PGDATA on unpinned deployments.
  let directory := if cut.standbyDirectory.isSome then
    "pg_catalog.current_setting('data_directory')" else "NULL::text"
  let result ← cut.plan.candidate.batch #[s!"SELECT json_build_object(
      'directory', {directory}, 'database', pg_catalog.current_database(), 'systemId', {systemIdQuery},
      'standby', pg_catalog.pg_is_in_recovery(), 'checkpoint', {sourceCheckpoint},
      'target', pg_catalog.current_setting('recovery_target_timeline'),
      'receiving', (SELECT received_tli FROM pg_catalog.pg_stat_wal_receiver),
      'active', {Gate.dedicated} AND {Gate.activeQuery request.scope request.expected},
      'replay', pg_catalog.pg_last_wal_replay_lsn()::text)"]
  let .ok row := Json.parse result >>= fromJson? (α := Replica)
    | throw (IO.userError "invalid PostgreSQL read replay observation")
  return row

/-- Release the original result only after fresh evidence of replay on
the pinned direct standby. Missing or stale evidence leaves the read
unconfirmed. The deployment must preserve this replica and its verified
history through any handoff and exclude independent timeline changes. -/
public def ReadCut.release (cut : ReadCut) : IO (Option (Position × String)) := do
  return appliedRead cut (← observeReplica cut)

private structure Candidate where
  systemId : String
  inRecovery : Bool
  checkpoint : Nat
  target : String
  replay : Option String
  flushed : Option String
  timeline : Option String
  history : Option String
  gate : Option String
  cutoff : Option String
  deriving FromJson

private def observe (plan : Plan) : IO Candidate := do
  let result ← plan.candidate.batch #[s!"WITH server AS MATERIALIZED (
      SELECT pg_catalog.pg_is_in_recovery() AS standby,
        CASE WHEN NOT pg_catalog.pg_is_in_recovery() THEN {writerTimeline} END AS timeline)
    SELECT json_build_object(
      'systemId', {systemIdQuery}, 'inRecovery', standby, 'checkpoint', {sourceCheckpoint},
      'target', pg_catalog.current_setting('recovery_target_timeline'),
      'replay', pg_catalog.pg_last_wal_replay_lsn()::text, 'timeline', timeline,
      'flushed', CASE WHEN NOT standby THEN pg_catalog.pg_current_wal_flush_lsn()::text END,
      'history', CASE WHEN timeline <> '00000001'
          THEN pg_catalog.pg_read_file('pg_wal/' || timeline || '.history') END,
      'gate', CASE WHEN {Gate.dedicated} THEN {Gate.stateQuery plan.request} END,
      'cutoff', {Gate.cutoffQuery plan.request}) FROM server"]
  match Json.parse result >>= fromJson? with
  | .ok found => return found
  | .error _ => throw (IO.userError "invalid PostgreSQL promotion observation")

private structure CheckedCandidate where
  applied : Nat
  writerTimeline : Option Nat
  gate : Gate.Applied

private def checkCandidate (plan : Plan) (candidate : Candidate) : Option CheckedCandidate := do
  if candidate.systemId != toString plan.systemId then none else
  let gate ← candidate.gate >>= Gate.parseState
  if candidate.inRecovery then do
    let applied ← candidate.replay >>= lsn?
    if candidate.checkpoint = plan.sourceTimeline ∧
        (candidate.target = "current" ∨ candidate.target = toString plan.sourceTimeline) ∧
        gate = .closed then
      some ⟨applied, none, gate⟩
    else none
  else do
    let timeline ← candidate.timeline >>= Hydra.Hex.parseUInt32Hex?
    let history ← candidate.history
    let fork ← directFork? history plan.sourceTimeline timeline
    let flushed ← candidate.flushed >>= lsn?
    -- A restarted writer may have no recovery cursor. Its durable descendant
    -- WAL still covers the portion of its verified parent history before the fork.
    return ⟨min flushed fork, some timeline, gate⟩

private def report (plan : Plan) (observed : CheckedCandidate) : Hydra.Completion.Promotion.Observation :=
  let role : Role := if observed.gate = .activated then .writer else .standby
  ⟨plan.request, role, ⟨plan.request.watermark.lineage, observed.applied⟩⟩

private abbrev PlanM := OptionT (ReaderT Plan IO)

private def liftOption {α : Type} (value : Option α) : PlanM α :=
  OptionT.mk (pure value)

private def recoverFenceM : PlanM Fence := do
  let plan ← read
  let .ok candidate ← liftM (m := IO) (observe plan).toBaseIO | failure
  let checked ← liftOption (checkCandidate plan candidate)
  let offset ← liftOption (candidate.cutoff >>= lsn?)
  guard (plan.request.watermark.offset ≤ offset ∧ offset ≤ checked.applied)
  return ⟨plan.request, ⟨plan.request.watermark.lineage, offset⟩⟩

private def promote (plan : Plan) (ready : Ready) : IO Bool := do
  let output ← plan.candidate.batch #[s!"SELECT CASE WHEN pg_catalog.pg_is_in_recovery()
        AND {systemIdQuery} = '{plan.systemId}' AND {sourceCheckpoint} = {plan.sourceTimeline}
        AND pg_catalog.current_setting('recovery_target_timeline') IN ('current', '{plan.sourceTimeline}')
        AND {Gate.dedicated} AND {Gate.stateQuery plan.request} = 'closed'
        AND ({Gate.cutoffQuery plan.request})::pg_lsn = '0/0'::pg_lsn + {ready.fence.watermark.offset}::numeric
        AND pg_catalog.pg_last_wal_replay_lsn() >= '0/0'::pg_lsn + {ready.replayed.applied.offset}::numeric
      THEN pg_catalog.pg_promote(true, 10) ELSE false END"]
  return output == "t"

/-- Initialize the sole gate scope on the verified source database. -/
public def provision (plan : Plan) : IO Bool := do
  let some verified := VerifiedPlan.ofPlan? plan | return false
  Gate.provisionDedicated verified.plan.old verified.plan.request.scope
    verified.plan.request.expected (writerAssertion verified.plan verified.plan.sourceTimeline)

private def requirePlanM (request : Request) : PlanM VerifiedPlan := do
  let plan ← read
  let some verified := VerifiedPlan.ofPlan? plan | failure
  guard (request == verified.plan.request)
  return verified

private def fenceM (request : Request) : PlanM Fence := do
  let verified ← requirePlanM request
  recoverFenceM <|> do
    let verify := writerAssertion verified.plan verified.plan.sourceTimeline ++ "; " ++
      Gate.dedicateStatement request.scope request.expected
    let cutoff ← OptionT.mk (fun _ => Gate.close verified.plan.old request verify)
    let offset ← liftOption (lsn? cutoff)
    return ⟨request, ⟨request.watermark.lineage, offset⟩⟩

private def replayM (request : Request) : PlanM Hydra.Completion.Promotion.Observation := do
  let verified ← requirePlanM request
  let checked ← liftOption (checkCandidate verified.plan (← observe verified.plan))
  return report verified.plan checked

private def activateM (ready : Ready) : PlanM Hydra.Completion.Promotion.Observation := do
  let verified ← requirePlanM ready.request
  let plan := verified.plan
  let required := ready.replayed.applied.offset
  let before ← liftOption (checkCandidate plan (← observe plan))
  guard (before.applied ≥ required)
  if before.writerTimeline.isNone then
    guard (← promote plan ready)
  let after ← liftOption (checkCandidate plan (← observe plan))
  let timeline ← liftOption after.writerTimeline
  guard (after.applied ≥ required)
  guard (← Gate.stageCandidate plan.candidate ready (writerAssertion plan timeline))
  let opened ← liftOption (checkCandidate plan (← observe plan))
  guard (opened.writerTimeline == some timeline && opened.gate == .activated)
  return report plan opened

/-- Build the effects for the configured exact request. PostgreSQL applies the
replicated close marker and source WAL before it can admit application SQL on
the promoted writer. The physical promotion requires the cutoff record itself
to have replayed, so a retry can recover it from an applied, lineage-checked
candidate after losing contact with the old endpoint. Callers obtain current
routes from the separate routing authority. -/
public def backend (plan : Plan) : Backend where
  fence request := (fenceM request).run.run plan
  replay request := (replayM request).run.run plan
  activate ready := (activateM ready).run.run plan

private def releaseM (receipt : Receipt) : PlanM Unit := do
  let verified ← requirePlanM receipt.request
  let plan := verified.plan
  let checked ← liftOption (verify receipt)
  let candidate ← liftOption (checkCandidate plan (← observe plan))
  let timeline ← liftOption candidate.writerTimeline
  guard (candidate.gate == .activated && candidate.applied ≥ receipt.activated.applied.offset)
  guard (← Gate.release plan.candidate checked (writerAssertion plan timeline))

/-- Enable the candidate for the receipt just confirmed by the routing
authority. The caller verifies the route is still current. An interrupted
release can be retried from a retained receipt. -/
public def release (plan : Plan) (receipt : Receipt) : IO Bool :=
  Option.isSome <$> (releaseM receipt).run.run plan

/-- Pure check that a standby's WAL tail is complete (never bypass partial WAL
tails, H7). Requires recovery mode, unpaused replay, and both `replayLsn` and
`receiveLsn` present and equal. -/
@[expose] public def walTailComplete (inRecovery paused : Bool)
    (replayLsn receiveLsn : Option Nat) : Bool :=
  inRecovery && !paused && match replayLsn, receiveLsn with
    | some replay, some recv => decide (replay = recv)
    | _, _ => false

/-- Pure check that an independent supervisor/fence confirmation token is
present, bounded, NUL-free, and not merely whitespace or a timeout/liveness/healthcheck signal. -/
@[expose] public def validFenceEvidence (evidence : String) : Bool :=
  !evidence.isEmpty && !evidence.contains '\x00' &&
  let trimmed := evidence.trimAscii.toString
  let lower := trimmed.toLower
  !trimmed.isEmpty && trimmed.utf8ByteSize ≤ 4096 &&
    !lower.contains "timeout" && !lower.contains "timed out" &&
    !lower.contains "unreachable" && !lower.contains "connection refused" &&
    !lower.contains "healthcheck" && !lower.contains "heartbeat" &&
    !lower.contains "liveness" && !lower.contains "readiness"

/-- Structured independent fencing attestation bound to one exact PostgreSQL
cluster, former writer incarnation, and promotion operation. -/
public structure FencePayload where
  systemId : Nat
  writer : String
  epoch : Nat
  operation : String
  authority : String
  confirmation : String
  deriving DecidableEq, Repr, FromJson, ToJson

/-- Pure binding check tying a `FencePayload` to a promotion `Plan`. -/
@[expose] public def FencePayload.matchesPlan (payload : FencePayload) (plan : Plan) : Bool :=
  payload.systemId == plan.systemId &&
    payload.writer == plan.request.expected.writer &&
    payload.epoch == plan.request.expected.epoch &&
    payload.operation == plan.request.operation &&
    !payload.authority.trimAscii.toString.isEmpty &&
    !payload.authority.contains '\x00' &&
    validFenceEvidence payload.confirmation

/-- Proof-carrying structured fencing attestation validated against a specific `Plan`. -/
public structure FenceAttestation (plan : Plan) where
  private mk ::
  /-- Parsed structured payload emitted by the fencing authority. -/
  payload : FencePayload
  /-- Canonical compressed JSON representation stored in `fence_evidence`. -/
  canonicalJson : String
  /-- Proof that the payload matches `plan` and passes termination checks. -/
  isValid : (payload.matchesPlan plan && validFenceEvidence canonicalJson) = true

/-- Parse and validate a JSON `FenceAttestation` against `plan`. -/
public def FenceAttestation.parse (plan : Plan) (raw : String) :
    Except String (FenceAttestation plan) := do
  let json ← Json.parse raw.trimAscii.toString
  let payload : FencePayload ← fromJson? json
  let canonical := (toJson payload).compress
  if h : (payload.matchesPlan plan && validFenceEvidence canonical) = true then
    return ⟨payload, canonical, h⟩
  else
    throw "fence attestation does not match expected PostgreSQL writer, epoch, systemId, or termination rules"

/-- Pure admission predicate for non-cooperative fenced PostgreSQL promotion:
requires both valid independent fence confirmation AND a complete standby WAL
tail (`replayLsn = receiveLsn`, in recovery, not paused). -/
@[expose] public def fencedPromotionAdmissible (fenceEvidence : Option String)
    (inRecovery paused : Bool) (replayLsn receiveLsn : Option Nat) : Bool :=
  match fenceEvidence with
  | none => false
  | some ev => validFenceEvidence ev && walTailComplete inRecovery paused replayLsn receiveLsn

private structure FencedCandidate where
  systemId : String
  inRecovery : Bool
  paused : Bool
  checkpoint : Nat
  target : String
  replay : Option String
  receive : Option String
  flushed : Option String
  timeline : Option String
  history : Option String
  gate : Option String
  active : Bool
  cutoff : Option String
  fenceEvidence : Option String
  deriving FromJson

private def observeFenced (plan : Plan) : IO FencedCandidate := do
  let result ← plan.candidate.batch #[s!"WITH server AS MATERIALIZED (
      SELECT pg_catalog.pg_is_in_recovery() AS standby,
        CASE WHEN NOT pg_catalog.pg_is_in_recovery() THEN {writerTimeline} END AS timeline)
    SELECT json_build_object(
      'systemId', {systemIdQuery}, 'inRecovery', standby,
      'paused', CASE WHEN standby THEN pg_catalog.pg_is_wal_replay_paused() ELSE false END,
      'checkpoint', {sourceCheckpoint},
      'target', pg_catalog.current_setting('recovery_target_timeline'),
      'replay', pg_catalog.pg_last_wal_replay_lsn()::text,
      'receive', pg_catalog.pg_last_wal_receive_lsn()::text,
      'timeline', timeline,
      'flushed', CASE WHEN NOT standby THEN pg_catalog.pg_current_wal_flush_lsn()::text END,
      'history', CASE WHEN timeline <> '00000001'
          THEN pg_catalog.pg_read_file('pg_wal/' || timeline || '.history') END,
      'gate', CASE WHEN {Gate.dedicated} THEN {Gate.stateQuery plan.request} END,
      'active', {Gate.dedicated} AND {Gate.activeQuery plan.request.scope plan.request.expected},
      'cutoff', {Gate.cutoffQuery plan.request},
      'fenceEvidence', {Gate.fenceEvidenceQuery plan.request.scope}) FROM server"]
  match Json.parse result >>= fromJson? with
  | .ok found => return found
  | .error _ => throw (IO.userError "invalid fenced PostgreSQL promotion observation")

private def checkFencedStandbyCore (plan : Plan) (candidate : FencedCandidate) :
    Except String Nat := do
  unless candidate.systemId == toString plan.systemId do
    throw s!"fenced standby system identifier mismatch: {candidate.systemId}"
  let replayOpt := candidate.replay >>= lsn?
  let receiveOpt := candidate.receive >>= lsn?
  unless walTailComplete candidate.inRecovery candidate.paused replayOpt receiveOpt do
    throw s!"fenced standby WAL tail incomplete (inRecovery={candidate.inRecovery}, paused={candidate.paused}, replay={candidate.replay.getD "null"}, receive={candidate.receive.getD "null"})"
  unless candidate.checkpoint == plan.sourceTimeline &&
      (candidate.target == "current" || candidate.target == toString plan.sourceTimeline) do
    throw s!"fenced standby timeline mismatch: checkpoint={candidate.checkpoint}, target={candidate.target}"
  unless candidate.active || candidate.gate == some "closed" do
    throw "fenced standby gate is neither active for expected route nor closed for this operation"
  let some replayOffset := replayOpt
    | throw "missing fenced standby replay LSN"
  unless plan.request.watermark.offset ≤ replayOffset do
    throw s!"fenced standby replay LSN {replayOffset} precedes required watermark {plan.request.watermark.offset}"
  return replayOffset

private def checkFencedStandby (plan : Plan) (attestation : FenceAttestation plan)
    (candidate : FencedCandidate) : Except String Nat := do
  unless candidate.fenceEvidence.all (· == attestation.canonicalJson) do
    throw "fenced standby already records conflicting fence evidence"
  checkFencedStandbyCore plan candidate

private def promoteFenced (plan : Plan) (ready : Ready) : IO Bool := do
  let output ← plan.candidate.batch #[s!"SELECT CASE WHEN pg_catalog.pg_is_in_recovery()
        AND NOT pg_catalog.pg_is_wal_replay_paused()
        AND pg_catalog.pg_last_wal_replay_lsn() = pg_catalog.pg_last_wal_receive_lsn()
        AND {systemIdQuery} = '{plan.systemId}' AND {sourceCheckpoint} = {plan.sourceTimeline}
        AND pg_catalog.current_setting('recovery_target_timeline') IN ('current', '{plan.sourceTimeline}')
        AND {Gate.dedicated}
        AND ({Gate.activeQuery plan.request.scope plan.request.expected} OR {Gate.stateQuery plan.request} = 'closed')
        AND pg_catalog.pg_last_wal_replay_lsn() >= '0/0'::pg_lsn + {ready.replayed.applied.offset}::numeric
      THEN pg_catalog.pg_promote(true, 10) ELSE false END"]
  return output == "t"

private inductive PromotedGate where
  | activeUnstaged
  | staged (gate : Gate.Applied)
  deriving DecidableEq

private def checkFencedPromoted (plan : Plan) (expectedEvidence? : Option String)
    (candidate : FencedCandidate) : Option (Nat × Nat × PromotedGate) := do
  guard (!candidate.inRecovery && candidate.systemId == toString plan.systemId)
  let timeline ← candidate.timeline >>= Hydra.Hex.parseUInt32Hex?
  let history ← candidate.history
  let fork ← directFork? history plan.sourceTimeline timeline
  let flushed ← candidate.flushed >>= lsn?
  guard (candidate.fenceEvidence.all fun existing => expectedEvidence?.all (· == existing))
  let pgate ←
    match candidate.gate >>= Gate.parseState with
    | some gate => some (.staged gate)
    | none => if candidate.active then some .activeUnstaged else none
  return (min flushed fork, timeline, pgate)

/-- Preflight a standby (or already-promoted recovery candidate when
`allowPromoted = true`) before invoking any destructive external fencing program. -/
public def preflightFencedStandby (plan : Plan) (allowPromoted : Bool := false) :
    IO (Except String Unit) := do
  if (VerifiedPlan.ofPlan? plan).isNone then
    return .error "invalid PostgreSQL promotion plan"
  let candidate ← observeFenced plan
  if !candidate.inRecovery && allowPromoted then
    if (checkFencedPromoted plan none candidate).isSome then
      return .ok ()
    else
      return .error "promoted PostgreSQL candidate failed lineage or gate preflight"
  match checkFencedStandbyCore plan candidate with
  | .ok _ => return .ok ()
  | .error err => return .error err

private def checkFencedRequest (plan : Plan) (request : Request) : Option VerifiedPlan := do
  let verified ← VerifiedPlan.ofPlan? plan
  guard (request == verified.plan.request)
  return verified

private def fencedFence (plan : Plan) (attestation : FenceAttestation plan) (request : Request) :
    IO (Option Fence) := do
  if (checkFencedRequest plan request).isNone then return none
  let candidate ← observeFenced plan
  if candidate.inRecovery then
    match checkFencedStandby plan attestation candidate with
    | .ok offset => return some ⟨request, ⟨request.watermark.lineage, offset⟩⟩
    | .error err => throw (IO.userError err)
  else
    let some (applied, _, pgate) := checkFencedPromoted plan (some attestation.canonicalJson) candidate
      | return none
    let some offset :=
      (match pgate with
       | .staged .activated | .staged .closed => candidate.cutoff >>= lsn?
       | .activeUnstaged => some applied)
      | return none
    unless plan.request.watermark.offset ≤ offset && offset ≤ applied do return none
    return some ⟨request, ⟨request.watermark.lineage, offset⟩⟩

private def fencedReplay (plan : Plan) (attestation : FenceAttestation plan) (request : Request) :
    IO (Option Hydra.Completion.Promotion.Observation) := do
  if (checkFencedRequest plan request).isNone then return none
  let candidate ← observeFenced plan
  if candidate.inRecovery then
    match checkFencedStandby plan attestation candidate with
    | .ok offset => return some ⟨request, .standby, ⟨request.watermark.lineage, offset⟩⟩
    | .error err => throw (IO.userError err)
  else
    let some (applied, _, pgate) := checkFencedPromoted plan (some attestation.canonicalJson) candidate
      | return none
    let role : Role := if pgate == .staged .activated then .writer else .standby
    return some ⟨request, role, ⟨request.watermark.lineage, applied⟩⟩

private def fencedActivate (plan : Plan) (attestation : FenceAttestation plan) (ready : Ready) :
    IO (Option Hydra.Completion.Promotion.Observation) := do
  if (checkFencedRequest plan ready.request).isNone then return none
  let required := ready.replayed.applied.offset
  let before ← observeFenced plan
  if before.inRecovery then
    match checkFencedStandby plan attestation before with
    | .ok offset =>
      unless offset ≥ required do return none
      unless ← promoteFenced plan ready do return none
    | .error err => throw (IO.userError err)
  let after ← observeFenced plan
  let some (applied, timeline, _) := checkFencedPromoted plan (some attestation.canonicalJson) after
    | return none
  unless applied ≥ required do return none
  unless ← Gate.stageFencedCandidate plan.candidate ready attestation.canonicalJson
      (writerAssertion plan timeline) do
    return none
  let opened ← observeFenced plan
  let some (openApplied, openTimeline, openGate) :=
      checkFencedPromoted plan (some attestation.canonicalJson) opened
    | return none
  unless openTimeline == timeline && openGate == .staged .activated do return none
  return some ⟨plan.request, .writer, ⟨plan.request.watermark.lineage, openApplied⟩⟩

/-- Non-cooperative fenced promotion backend. Never contacts the unreachable
former writer; instead requires a proof-carrying structured `FenceAttestation`
bound to `(systemId, expected.writer, expected.epoch, operation)` AND complete
standby WAL replay (`replay_lsn = receive_lsn`, never bypassing partial WAL
tails per H7). -/
public def fencedBackend (plan : Plan) (attestation : FenceAttestation plan) : Backend where
  fence := fencedFence plan attestation
  replay := fencedReplay plan attestation
  activate := fencedActivate plan attestation

end Hydra.Completion.Postgres.Promotion
