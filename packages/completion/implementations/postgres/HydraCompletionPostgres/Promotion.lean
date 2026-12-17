module

public import HydraCompletionPostgres.Gate
import Lean.Data.Json
import all Init.System.ST

/-!
# Direct physical PostgreSQL promotion

The deployment pins the old endpoint and its direct physical standby, their
shared system identifier, and the old timeline. All application transactions
participate in the gate. A verified candidate can recover the exact cutoff
once it has applied the old writer's durable fence. Loss of the old SQL
connection by itself supplies no proof of exclusion.
-/

namespace Hydra.Completion.Postgres.Promotion

open Lean (FromJson fromJson? Json)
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

private def hex (text : String) : Option Nat := do
  if text.isEmpty || text.length > 8 then none else
  text.toLower.toList.foldlM (fun result digit =>
    if '0' ≤ digit && digit ≤ '9' then some (16 * result + (digit.toNat - '0'.toNat))
    else if 'a' ≤ digit && digit ≤ 'f' then some (16 * result + (digit.toNat - 'a'.toNat + 10))
    else none) 0

/-- Interpret PostgreSQL's two unsigned 32-bit hex halves as a byte position. -/
public def lsn? (encoded : String) : Option Nat := do
  let [high, low] := encoded.splitOn "/" | none
  return (← hex high) * UInt32.size + (← hex low)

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

private def Plan.valid (plan : Plan) : Bool :=
  plan.request.valid && plan.request.expected.writer != plan.request.candidate.writer &&
    plan.old.database != plan.candidate.database && plan.systemId > 0 &&
    plan.sourceTimeline > 0 && plan.sourceTimeline < UInt32.size &&
    plan.request.watermark.lineage == s!"postgres:{plan.systemId}" &&
    plan.request.watermark.offset < UInt64.size

private def writerAssertion (plan : Plan) (timeline : Nat) : String :=
  s!"DO $$ BEGIN
    IF pg_catalog.pg_is_in_recovery()
       OR {systemIdQuery} <> '{plan.systemId}'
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
  if plan.valid && standbyDirectory.all (fun path =>
      path.startsWith "/" && pin.any (fun writer => writer.directory != path)) then
    let result ← plan.readTransaction pin
      (readBatch plan statement)
    let some cut := decodeRead plan statement result standbyDirectory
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
  let result ← cut.plan.candidate.batch #[s!"
    SELECT json_build_object(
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

/-- One direct replica sample at the release call. Its pinned database,
optional installation directory, open route and source timeline all refer to the captured read. -/
public def ReadCut.Replayed (cut : ReadCut) (s t : ST.Internal.Void IO.RealWorld)
    (applied : Position) (value : String) : Prop :=
  ∃ row, observeReplica cut s = .ok row t ∧
    row.directory = cut.standbyDirectory ∧ row.database = cut.database ∧
    row.systemId = toString cut.plan.systemId ∧
    row.standby = true ∧ row.active = true ∧ row.checkpoint = cut.plan.sourceTimeline ∧
    row.receiving = some cut.plan.sourceTimeline ∧
    (row.target = "current" ∨ row.target = toString cut.plan.sourceTimeline) ∧
    (row.replay >>= lsn?) = some applied.offset ∧
    applied.lineage = s!"postgres:{row.systemId}" ∧ value = cut.value

/-- Every released answer comes from the original scalar read and carries
coverage by the applied position of that same qualifying standby sample. -/
public theorem ReadCut.released {cut : ReadCut} {s t : ST.Internal.Void IO.RealWorld}
    {applied : Position} {value : String}
    (ok : cut.release s = .ok (some (applied, value)) t) :
    applied.Covers cut.required ∧ cut.Replayed s t applied value := by
  change (EST.bind (observeReplica cut) (fun row => pure (appliedRead cut row))) s = _ at ok
  unfold EST.bind at ok
  cases read : observeReplica cut s with
  | error e u => rw [read] at ok; contradiction
  | ok row u =>
    rw [read] at ok
    change EST.Out.ok (appliedRead cut row) u = _ at ok
    obtain ⟨success, rfl⟩ := EST.Out.ok.inj ok
    simp [appliedRead, Option.bind_eq_some_iff, guard] at success
    obtain ⟨⟨directory, db, system, standby, active, checkpoint, receiving, target⟩,
      offset, parsed, covers, rfl, rfl⟩ := success
    exact ⟨covers, row, read, directory, db, system, standby, active, checkpoint, receiving,
      or_iff_not_imp_left.mpr target, Option.bind_eq_some_iff.mpr parsed, rfl, rfl⟩

/-- The writer batch returned this exact scalar and the following
insertion bound at the expected gate. The caller supplies the physical
session and the interpretation of the trusted SQL. -/
public def ReadCut.Admitted (cut : ReadCut) (plan : Plan) (statement : String)
    (s t : ST.Internal.Void IO.RealWorld) (value : String)
    (pin : Option Gate.WriterPin := none) (standbyDirectory : Option String := none) : Prop :=
  cut.plan = plan ∧ cut.standbyDirectory = standbyDirectory ∧
  cut.statement = statement ∧ cut.required.Covers plan.request.watermark ∧
  ∃ result row bound, plan.readTransaction pin
      (readBatch plan statement) s = .ok result t ∧
    result.splitOn "\n" = [row, bound] ∧
    (Json.parse row >>= fromJson? (α := String × String)) = .ok (cut.database, value) ∧
    lsn? bound = some cut.required.offset

/-- A successful release binds the original admitted value to one
standby sample covering its insertion bound. Earlier failed probes do not
supply this evidence or change the answer. -/
public theorem ReadCut.protected_read {cut : ReadCut} {plan : Plan} {statement : String}
    {s t u v : ST.Internal.Void IO.RealWorld} {applied : Position} {value : String}
    {pin : Option Gate.WriterPin} {standbyDirectory : Option String}
    (captured : plan.captureRead statement pin standbyDirectory s = .ok cut t)
    (released : cut.release u = .ok (some (applied, value)) v) :
    cut.Admitted plan statement s t value pin standbyDirectory ∧ applied.Covers cut.required ∧
      cut.Replayed u v applied value := by
  obtain ⟨covers, checked⟩ := ReadCut.released released
  refine ⟨?_, covers, checked⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, same⟩ := checked
  unfold Plan.captureRead at captured
  split at captured
  · change EST.bind _ _ _ = _ at captured
    unfold EST.bind at captured
    cases batch : plan.readTransaction pin
        (readBatch plan statement) s with
    | error => rw [batch] at captured; contradiction
    | ok result w =>
      rw [batch] at captured
      cases decoded : decodeRead plan statement result standbyDirectory with
      | none => simp [decoded] at captured; contradiction
      | some got =>
        simp [decoded] at captured
        obtain ⟨rfl, rfl⟩ := EST.Out.ok.inj captured
        unfold decodeRead at decoded
        split at decoded <;> try contradiction
        split at decoded <;> try contradiction
        simp [Option.bind_eq_some_iff, guard] at decoded
        rename_i row bound fields _ database original parsed
        obtain ⟨offset, pos, advanced, rfl⟩ := decoded
        rw [same]
        exact ⟨rfl, rfl, rfl, ⟨rfl, advanced⟩, result, row, bound, batch, fields, parsed, pos⟩
  · contradiction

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
  let result ← plan.candidate.batch #[s!"
    WITH server AS MATERIALIZED (
      SELECT pg_catalog.pg_is_in_recovery() AS standby,
        CASE WHEN NOT pg_catalog.pg_is_in_recovery() THEN {writerTimeline} END AS timeline
    )
    SELECT json_build_object(
      'systemId', {systemIdQuery}, 'inRecovery', standby, 'checkpoint', {sourceCheckpoint},
      'target', pg_catalog.current_setting('recovery_target_timeline'),
      'replay', pg_catalog.pg_last_wal_replay_lsn()::text, 'timeline', timeline,
      'flushed', CASE WHEN NOT standby THEN pg_catalog.pg_current_wal_flush_lsn()::text END,
      'history', CASE WHEN timeline <> '00000001'
          THEN pg_catalog.pg_read_file('pg_wal/' || timeline || '.history') END,
      'gate', CASE WHEN {Gate.dedicated} THEN {Gate.stateQuery plan.request} END,
      'cutoff', {Gate.cutoffQuery plan.request}
    ) FROM server"]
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
    let timeline ← candidate.timeline >>= hex
    let history ← candidate.history
    let fork ← directFork? history plan.sourceTimeline timeline
    let flushed ← candidate.flushed >>= lsn?
    -- A restarted writer may have no recovery cursor. Its durable descendant
    -- WAL still covers the portion of its verified parent history before the fork.
    return ⟨min flushed fork, some timeline, gate⟩

private def report (plan : Plan) (observed : CheckedCandidate) : Hydra.Completion.Promotion.Observation :=
  let role : Role := if observed.gate = .activated then .writer else .standby
  ⟨plan.request, role, ⟨plan.request.watermark.lineage, observed.applied⟩⟩

private def recoverFence (plan : Plan) : IO (Option Fence) := do
  let .ok candidate ← (observe plan).toBaseIO | return none
  let some checked := checkCandidate plan candidate | return none
  let some offset := candidate.cutoff >>= lsn? | return none
  if plan.request.watermark.offset ≤ offset ∧ offset ≤ checked.applied then
    return some ⟨plan.request, ⟨plan.request.watermark.lineage, offset⟩⟩
  return none

private def promote (plan : Plan) (ready : Ready) : IO Bool := do
  let output ← plan.candidate.batch #[s!"
    SELECT CASE WHEN pg_catalog.pg_is_in_recovery()
        AND {systemIdQuery} = '{plan.systemId}' AND {sourceCheckpoint} = {plan.sourceTimeline}
        AND pg_catalog.current_setting('recovery_target_timeline') IN ('current', '{plan.sourceTimeline}')
        AND {Gate.dedicated} AND {Gate.stateQuery plan.request} = 'closed'
        AND ({Gate.cutoffQuery plan.request})::pg_lsn = '0/0'::pg_lsn + {ready.fence.watermark.offset}::numeric
        AND pg_catalog.pg_last_wal_replay_lsn() >= '0/0'::pg_lsn + {ready.replayed.applied.offset}::numeric
      THEN pg_catalog.pg_promote(true, 10) ELSE false END"]
  return output == "t"

/-- Initialize the sole gate scope on the verified source database. -/
public def provision (plan : Plan) : IO Bool := do
  if !plan.valid then return false
  Gate.provisionDedicated plan.old plan.request.scope plan.request.expected (writerAssertion plan plan.sourceTimeline)

/-- Build the effects for the configured exact request. PostgreSQL applies the
replicated close marker and source WAL before it can admit application SQL on
the promoted writer. The physical promotion requires the cutoff record itself
to have replayed, so a retry can recover it from an applied, lineage-checked
candidate after losing contact with the old endpoint. Callers obtain current
routes from the separate routing authority. -/
public def backend (plan : Plan) : Backend where
  fence request := do
    if !plan.valid || request != plan.request then return none
    if let some retained ← recoverFence plan then return some retained
    let verify := writerAssertion plan plan.sourceTimeline ++ "; " ++
      Gate.dedicateStatement request.scope request.expected
    let cutoff ← Gate.close plan.old request verify
    let some offset := cutoff >>= lsn? | return none
    return some ⟨request, ⟨request.watermark.lineage, offset⟩⟩
  replay request := do
    if !plan.valid || request != plan.request then return none
    return (checkCandidate plan (← observe plan)).map (report plan)
  activate ready := do
    if !plan.valid || ready.request != plan.request then return none
    let required := ready.replayed.applied.offset
    let some before := checkCandidate plan (← observe plan) | return none
    if before.applied < required then return none
    if before.writerTimeline.isNone && !(← promote plan ready) then return none
    let some after := checkCandidate plan (← observe plan) | return none
    let some timeline := after.writerTimeline | return none
    if after.applied < required then return none
    unless ← Gate.stageCandidate plan.candidate ready (writerAssertion plan timeline) do
      return none
    let some opened := checkCandidate plan (← observe plan) | return none
    if opened.writerTimeline != some timeline || opened.gate != .activated then return none
    return some (report plan opened)

/-- Enable the candidate for the receipt just confirmed by the routing
authority. The caller verifies the route is still current. An interrupted
release can be retried from a retained receipt. -/
public def release (plan : Plan) (receipt : Receipt) : IO Bool := do
  if !plan.valid || receipt.request != plan.request then return false
  let some checked := verify receipt | return false
  let some candidate := checkCandidate plan (← observe plan) | return false
  let some timeline := candidate.writerTimeline | return false
  if candidate.gate != .activated || candidate.applied < receipt.activated.applied.offset then return false
  Gate.release plan.candidate checked (writerAssertion plan timeline)

/-- Fields of the same successful candidate read, with the writer gate
checked and the physical timeline and flush position parsed. -/
public def ReadWriter (plan : Plan) (s t : ST.Internal.Void IO.RealWorld)
    (timeline flushed : Nat) (history : String) : Prop :=
  ∃ candidate, observe plan s = .ok candidate t ∧
    candidate.systemId = toString plan.systemId ∧ candidate.inRecovery = false ∧
    (candidate.gate >>= Gate.parseState) = some .activated ∧
    (candidate.timeline >>= hex) = some timeline ∧ candidate.history = some history ∧
    (candidate.flushed >>= lsn?) = some flushed

/-- A recovered writer report credits source history only through both the
direct parent fork and the descendant's flush position. -/
public theorem replay_writer_cut {plan : Plan} {s t : ST.Internal.Void IO.RealWorld}
    {request : Request} {position : Position}
    (success : (backend plan).replay plan.request s =
      .ok (some ⟨request, .writer, position⟩) t) :
    request = plan.request ∧
    ∃ timeline flushed history fork, ReadWriter plan s t timeline flushed history ∧
      directFork? history plan.sourceTimeline timeline = some fork ∧
      position = ⟨plan.request.watermark.lineage, min flushed fork⟩ := by
  simp [backend] at success
  split at success
  · change EST.Out.ok none s = _ at success
    cases success
  · change EST.bind (observe plan) _ s = _ at success
    unfold EST.bind at success
    cases read : observe plan s with
    | error e u => rw [read] at success; contradiction
    | ok candidate u =>
      rw [read] at success
      change EST.Out.ok ((checkCandidate plan candidate).map (report plan)) u = _ at success
      obtain ⟨mapped, rfl⟩ := EST.Out.ok.inj success
      obtain ⟨checked, check, result⟩ := Option.map_eq_some_iff.mp mapped
      simp [report] at result
      refine ⟨result.1.symm, ?_⟩
      replace result := result.2
      simp [checkCandidate, Option.bind_eq_some_iff] at check
      obtain ⟨system, gate, applied, accepted⟩ := check
      split at accepted
      · obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp accepted
        split at found <;> grind
      · rename_i writer
        obtain ⟨timeline, parsed, found⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨history, file, found⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨fork, direct, found⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨flushed, cursor, found⟩ := Option.bind_eq_some_iff.mp found
        cases Option.some.inj found
        refine ⟨timeline, flushed, history, fork, ?_, direct, result.2.symm⟩
        refine ⟨candidate, read, system, by simpa using writer, ?_, parsed, file, cursor⟩
        exact (Option.bind_eq_some_iff.mpr applied).trans (congrArg some result.1)

/-- In a fixed timeline history an older ancestor cannot replace an
accepted direct parent, even when the two switch positions agree. -/
public theorem direct_parent_unique {history : String} {parent child fork other : Nat}
    (accepted : directFork? history parent child = some fork) (different : other ≠ parent) :
    directFork? history other child = none := by
  unfold directFork? at *
  split at accepted
  · contradiction
  split
  · rfl
  obtain ⟨⟨timeline, offset⟩, rows, found⟩ := Option.bind_eq_some_iff.mp accepted
  dsimp only at rows found ⊢
  rw [rows]
  change (if timeline = other then some offset else none) = none
  split at found <;> grind

end Hydra.Completion.Postgres.Promotion
