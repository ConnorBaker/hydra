import HydraElasticityPostgres.Managed
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluationPostgres.Journal
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.HeldRound
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service
import Lean.Data.Json
import HydraTestSupport.Assertions

/-!
Real PostgreSQL integration fixture for `H12` sealed multi-page cursor drain:
- Real PostgreSQL evaluation journal (`PostgresJournal.openSession`), evaluator
  ledger, and managed destination database.
- 128 nonmatching reports + selected report at ordinal 128 (`reportCount = 129`):
  1. Uninterrupted control reaches `129/129`, `succeeded:false:1`, exact child
     registered & enrolled; 11 more `visitGroup` calls stay stable with `0`
     additional `Start` calls.
  2. Post-`128/129`-commit fault-injected reply loss leaves cursor at `128/129`
     with `0` children; first recovery `visitGroup` reaches `129/129`,
     `succeeded:false:1`, exact child registered & enrolled; 11 more
     `visitGroup` calls stay stable with `0` additional `Start` calls and
     identical child binding.
- Exhausted sealed no-selection cases at report counts `0`, `127`, `128`
  (including open `128` followed by empty marker-only seal at `128`), and `129`:
  each reaches `N/N`, `succeeded:false:0`, and `visitGroup` returns `true`
  without `"missing selected report"`.
-/

open Lean (Json toJson)
open Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Evaluator
open NamedEvaluationMaterialization
open NamedEvaluationMaterialization.Postgres
open Hydra.TestSupport (check)

private def mkReportLine (attr : List String) (drv out : Option String) : ByteArray :=
  let base := [("attrPath", toJson attr)]
  let rest := match drv, out with
    | some d, some o => [("drvPath", toJson d), ("outputs", Json.mkObj [("out", toJson o)])]
    | _, _ => [("fatal", toJson false), ("error", toJson "prefix")]
  (Json.mkObj (base ++ rest)).compress.toUTF8

private def mkPrefix (count : Nat) : Array ByteArray :=
  Array.ofFn fun (i : Fin count) =>
    mkReportLine ["ci", s!"prefix-{i.val}"] none none

private def seedAttempt (jStore : Journal.Store ByteArray ByteArray ByteArray)
    (attempt : Journal.Attempt) (source : ByteArray)
    (lines : Array ByteArray) (shouldSeal : Bool) : IO Unit := do
  match ← jStore.begin attempt source with
  | .created | .replayed => pure ()
  | other => throw (IO.userError s!"unexpected begin result: {repr other}")
  let batchSize := 64
  let mut idx := 0
  while idx < lines.size do
    let stop := min lines.size (idx + batchSize)
    let chunk := lines.extract idx stop
    match jStore.appendBatch? with
    | some appendBatch =>
      match ← appendBatch attempt idx chunk with
      | .appended | .replayed => pure ()
      | other => throw (IO.userError s!"unexpected appendBatch result: {repr other}")
    | none =>
      for offset in [:chunk.size] do
        let some line := chunk[offset]? | continue
        match ← jStore.append attempt (idx + offset) line with
        | .appended | .replayed => pure ()
        | other => throw (IO.userError s!"unexpected append result: {repr other}")
    idx := stop
  if shouldSeal then
    let enc := IetsJournal.encodeTerminal .completed
    match ← jStore.«seal» attempt ⟨lines.size, enc⟩ with
    | .sealed | .replayed => pure ()
    | other => throw (IO.userError s!"unexpected seal result: {repr other}")

private def mkProtectedPg (claimant : UInt64) (id : JournalAuthority.Id)
    (jStore : Journal.Store ByteArray ByteArray ByteArray) (starts : IO.Ref Nat) :
    RemoteEvaluationWork.Protected Unit id where
  claimant
  start req _binding _op := do
    starts.modify (· + 1)
    match ← jStore.reader.readPage req.attempt 0 1 with
    | .page _ | .offsetAhead _ =>
      return .ok ((JournalAuthority.box id Profiles.Admission).wrap .existing)
    | .unknown | .expired _ =>
      return .ok ((JournalAuthority.box id Profiles.Admission).wrap .admitted)
  prelaunch req := do
    match ← jStore.reader.readPage req.attempt 0 1 with
    | .unknown | .expired _ =>
      return .ok ((JournalAuthority.box id Journal.PrelaunchResult).wrap .occupied)
    | .page p =>
      let res : Journal.PrelaunchResult :=
        if p.reports.isEmpty && p.terminal.isSome then .replayed else .occupied
      return .ok ((JournalAuthority.box id Journal.PrelaunchResult).wrap res)
    | .offsetAhead _ =>
      return .ok ((JournalAuthority.box id Journal.PrelaunchResult).wrap .occupied)
  reader := JournalAuthority.Reader.mk jStore.reader

private def cursorSummary (eTx : Sql.Postgres.Transaction) (key : Key) (op : UInt64) :
    IO (String × String × String) := do
  let raw ← eTx s!"
    SELECT concat(
      coalesce((SELECT frontier::text || '/' || coalesce(total::text, 'open')
        FROM hydra_resource_reserved.report_cursor
        WHERE request_id = {key.request} AND generation = {key.generation} AND operation = {op}), 'absent'),
      ':',
      coalesce((SELECT state FROM hydra_resource_reserved.recoverable_requests
        WHERE request_id = {key.request} AND generation = {key.generation}), 'absent'),
      ':',
      coalesce((SELECT held::text FROM hydra_resource_reserved.slot_grants
        WHERE request_id = {key.request} AND generation = {key.generation} AND operation = {op}), 'none'))" true
  let [cursor, state, held] := raw.splitOn ":"
    | throw (IO.userError s!"unexpected cursor summary: {raw}")
  return (cursor, state, held)

private def childBindings (mTx : Sql.Postgres.Transaction) (attempt : Journal.Attempt) :
    IO (Array (String × String)) := do
  let raw ← mTx s!"
    SELECT coalesce(json_agg(json_build_array(request_id::text,
      concat(attempt::text, ':', encode(sha256(name), 'hex'), ':', encode(sha256(selection), 'hex'), ':',
        ordinal, ':', encode(sha256(evidence), 'hex')))
      ORDER BY request_id), '[]'::json)
    FROM hydra_realization_registration.bindings
    WHERE invocation = {attempt.invocation} AND attempt = {attempt.number}" true
  let arr ← IO.ofExcept ((Json.parse raw).bind (·.getArr?))
  arr.mapM fun entry => do
    let #[req, hash] ← IO.ofExcept entry.getArr?
      | throw (IO.userError s!"invalid child row: {entry.compress}")
    return (← IO.ofExcept (Lean.fromJson? req), ← IO.ofExcept (Lean.fromJson? hash))

private def childEnrolled (mTx : Sql.Postgres.Transaction) (reqId : String) : IO Bool := do
  let ans ← mTx s!"
    SELECT EXISTS (SELECT 1 FROM hydra_resource_reserved.proposal_enrollment
      WHERE request_id = {reqId} AND generation = 0)" true
  return ans == "t"

private def setupDb (psql services : String) : IO Unit := do
  let target := fun name => (⟨name, services⟩ : Sql.Postgres.ServiceTarget)
  let tx := fun name => ((target name).connection psql).primaryTransaction
  let mTx := tx "mp_managed"
  let eTx := tx "mp_eval"
  let jSvc := (target "mp_journal").connection psql
  discard <| (jSvc.primaryTransaction) "SELECT 1" true
  let jStore ← PostgresJournal.openSession jSvc.session
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 4⟩]
  let claimants : Array UInt64 := #[19]
  let wireHistory := Sql.encodeBlob (← IO.getRandomBytes 32)
  let wireScope := Sql.encodeBlob (← IO.getRandomBytes 32)
  let fleet ← WarmPool.Postgres.Managed.provision mTx ⟨"", wireHistory, "warm", limits, wireScope, claimants⟩
  let mPool ← WarmPool.Postgres.Managed.reopen mTx fleet 19
  let some dPin := mPool.store.lineage | throw (IO.userError "missing managed lineage")
  let dCfg : PostgresAdmission.Identity.Config :=
    ⟨dPin, ← PostgresAdmission.Identity.freshOrigin, fleet.pool, limits, #[], none, none⟩
  discard <| PostgresJobsetRunRegistry.openWith mTx
  discard <| PostgresRealizationRegistration.openWith mTx firstRealization lastRealization
  PostgresAdmission.Identity.provisionSource mTx dCfg
  PostgresAdmission.Identity.provisionLedger mTx mTx dCfg .managedWarm
  PostgresAdmission.Identity.provisionCaller mTx mTx dCfg .managedWarm
  PostgresAdmission.Identity.provisionEnrollment mTx mTx dCfg .managedWarm
  HeldRound.Postgres.Cursor.provision mTx dPin fleet.pool limits
    #[.realization firstRealization lastRealization claimants] .managedWarm
  let evalStore ← ResourceReservedPostgres.openWith eTx "evaluation" limits
  let some ePin := evalStore.authority.lineage | throw (IO.userError "missing eval lineage")
  let scopeStr := (toJson ("demo", "mp")).compress
  let eCfg : PostgresAdmission.Identity.Config :=
    ⟨ePin, ← PostgresAdmission.Identity.freshOrigin, "evaluation", limits, #[scopeStr], none, none⟩
  let reg ← PostgresJobsetRunRegistry.openWith eTx
  discard <| PostgresRealizationRegistration.openWith eTx firstRealization lastRealization
  PostgresAdmission.Identity.provisionSource eTx eCfg
  PostgresAdmission.Identity.provisionLedger eTx eTx eCfg .ordinary
  PostgresAdmission.Identity.provisionCaller eTx eTx eCfg .ordinary
  PostgresAdmission.Identity.provisionEnrollment eTx eTx eCfg .ordinary
  let auth ← JournalAuthority.fresh
  let evalPlacement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, #[⟨"cpu", 1⟩]⟩
  let rule : Rule := {
    authority := auth.val, profile := "source", name := ["ci", "job"], output := "out"
    originStore := "local", storeDir := "/nix/store"
    placements := #[⟨"w19", "b19", 80, 19, "ci", "local", #[⟨"cpu", 1⟩]⟩] }
  let dropAfter128 ← IO.mkRef false
  let wrappedETx : Sql.Postgres.Transaction := fun sql ro => do
    let reply ← eTx sql ro
    if !ro && (← dropAfter128.get) && sql.contains "report_cursor" && sql.contains "frontier = 128" then
      dropAfter128.set false
      throw (IO.userError "injected post-128/129-commit reply loss")
    return reply
  let link : ManagedWarm.GroupLink :=
    ⟨⟨eTx, wrappedETx, eCfg⟩, ⟨mTx, mTx, dCfg⟩, ⟨wireHistory, wireScope⟩, rule⟩
  let render := NamedPlacement.encodeOffer limits
  let execDecode := IetsInventoryProfile.executionDecoder
  let starts ← IO.mkRef (0 : Nat)
  let prot := mkProtectedPg evalPlacement.claimant auth jStore starts
  NamedEvaluationConsumer.Postgres.provision eTx eTx eCfg #[RemoteEvaluationWork.Endpoint.bound prot]
  ManagedWarm.installGroup link
  let jobLine := mkReportLine ["ci", "job"] (some "/nix/store/job.drv") (some "/nix/store/job-out")
  let registerTrigger (tok : String) (reqExpected : UInt64) :
      IO (ByteArray × Journal.Attempt × ByteArray) := do
    let evalOp ← IO.getRandomBytes 32
    let evalDesc ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create
      ⟨reqExpected, 0⟩ auth.val "source" "in".toUTF8 evalOp true)
    let bindJson := (Json.mkObj [
      ("producer", Json.mkObj [
        ("authority", toJson auth.val),
        ("profile", toJson "source"),
        ("journalSource", toJson ("in".toUTF8.toList.map (·.toNat))),
        ("operation", toJson (evalOp.toList.map (·.toNat)))]),
      ("evaluationPlacement", toJson evalPlacement),
      ("selections", toJson #[Json.mkObj [("name", toJson #["ci", "job"]), ("output", toJson "out")]])
    ]).compress.toUTF8
    let .accepted run ← reg.ensure scopeStr.toUTF8 tok.toUTF8 "false".toUTF8 bindJson
      | throw (IO.userError s!"failed to register {tok}")
    check (run.attempt == ⟨reqExpected, 0⟩) s!"expected attempt {reqExpected}/0 for {tok}, got {repr run.attempt}"
    return (tok.toUTF8, run.attempt, evalDesc.source)
  let visitOnce (tok : ByteArray) : IO Bool :=
    Reconcile.visitGroup link render scopeStr tok evalPlacement prot execDecode (fun _ => pure true)
  let attKey (a : Journal.Attempt) : Key := ⟨a.invocation, a.number⟩
  let assertSelected129 (label : String) (tok : ByteArray) (attempt : Journal.Attempt)
      (injectLoss : Bool) : IO Unit := do
    starts.set 0
    if injectLoss then
      dropAfter128.set true
      let mut sawLoss := false
      for _ in [:4] do
        match ← (visitOnce tok).toBaseIO with
        | .error _ => sawLoss := true; break
        | .ok _ => pure ()
      let stillArmed ← dropAfter128.get
      let (cur, st, held) ← cursorSummary eTx (attKey attempt) evalPlacement.operation
      let children ← childBindings mTx attempt
      check (sawLoss && !stillArmed)
        s!"{label}: expected injected post-128/129-commit error, sawLoss={sawLoss} armed={stillArmed} cur={cur} st={st} held={held} kids={children.size}"
      check (cur == "128/129" && children.isEmpty)
        s!"{label}: unexpected pre-recovery state cursor={cur} state={st} held={held} children={children.size}"
    let startsBeforeRecover ← starts.get
    let ok1 ← visitOnce tok
    check ok1 s!"{label}: first recovery visitGroup returned false"
    let (cur1, st1, held1) ← cursorSummary eTx (attKey attempt) evalPlacement.operation
    let kids1 ← childBindings mTx attempt
    check (cur1 == "129/129" && st1 == "succeeded" && held1 == "false" && kids1.size == 1)
      s!"{label}: bad state after visit 1: {cur1} {st1}:{held1}:{kids1.size}"
    let some (kidReq, _) := kids1[0]? | throw (IO.userError s!"{label}: missing child row")
    check (← childEnrolled mTx kidReq) s!"{label}: child {kidReq} not enrolled"
    let startsAfterFirst ← starts.get
    for i in [:11] do
      let ok ← visitOnce tok
      check ok s!"{label}: stability visit {i + 2} returned false"
      let (curN, stN, heldN) ← cursorSummary eTx (attKey attempt) evalPlacement.operation
      let kidsN ← childBindings mTx attempt
      check (curN == "129/129" && stN == "succeeded" && heldN == "false" && kidsN == kids1)
        s!"{label}: drift at visit {i + 2}: {curN} {stN}:{heldN}:{kidsN}"
    let startsAfterAll ← starts.get
    check (startsAfterAll == startsAfterFirst)
      s!"{label}: unexpected extra Start calls: before={startsAfterFirst} after={startsAfterAll}"
    if injectLoss then
      check (startsAfterFirst == startsBeforeRecover)
        s!"{label}: recovery triggered extra Start: before={startsBeforeRecover} after={startsAfterFirst}"
  -- 1. Uninterrupted control: 128 prefix + selected at ordinal 128 (total 129).
  let (tok1, att1, src1) ← registerTrigger "ctrl-129" 1
  seedAttempt jStore att1 src1 (mkPrefix 128 |>.push jobLine) true
  assertSelected129 "ctrl-129" tok1 att1 false
  -- 2. Fault-injected loss after 128/129 commit.
  let (tok2, att2, src2) ← registerTrigger "loss-129" 2
  seedAttempt jStore att2 src2 (mkPrefix 128 |>.push jobLine) true
  assertSelected129 "loss-129" tok2 att2 true
  let visitUntilTrue (label : String) (tok : ByteArray) : IO Unit := do
    for _ in [:4] do
      if ← visitOnce tok then return
    throw (IO.userError s!"{label}: visitGroup never returned true")
  -- 3. Exhausted sealed no-selection cases at report counts 0, 127, 128 (open then seal), 129.
  let assertNoSelection (label : String) (tok : ByteArray) (attempt : Journal.Attempt)
      (expected : Nat) : IO Unit := do
    visitUntilTrue label tok
    let (cur, st, held) ← cursorSummary eTx (attKey attempt) evalPlacement.operation
    let kids ← childBindings mTx attempt
    check (cur == s!"{expected}/{expected}" && st == "succeeded" && held == "false" && kids.isEmpty)
      s!"{label}: unexpected state {cur} {st}:{held}:{kids.size}"
    let ok2 ← visitOnce tok
    check ok2 s!"{label}: replay visitGroup returned false"
    let (cur2, st2, held2) ← cursorSummary eTx (attKey attempt) evalPlacement.operation
    let kids2 ← childBindings mTx attempt
    check (cur2 == s!"{expected}/{expected}" && st2 == "succeeded" && held2 == "false" && kids2.isEmpty)
      s!"{label}: unexpected replay state {cur2} {st2}:{held2}:{kids2.size}"
  let (tok0, att0, src0) ← registerTrigger "empty-0" 3
  seedAttempt jStore att0 src0 #[] true
  assertNoSelection "empty-0" tok0 att0 0
  let (tok127, att127, src127) ← registerTrigger "empty-127" 4
  seedAttempt jStore att127 src127 (mkPrefix 127) true
  assertNoSelection "empty-127" tok127 att127 127
  -- Open 128 first, then empty marker-only seal at 128.
  let (tok128, att128, src128) ← registerTrigger "empty-128" 5
  seedAttempt jStore att128 src128 (mkPrefix 128) false
  for _ in [:4] do
    discard <| visitOnce tok128
    let (c, _, _) ← cursorSummary eTx (attKey att128) evalPlacement.operation
    if c == "128/open" then break
  let (openCur, _, _) ← cursorSummary eTx (attKey att128) evalPlacement.operation
  check (openCur == "128/open") s!"empty-128: expected open cursor 128/open, got {openCur}"
  match ← jStore.«seal» att128 ⟨128, IetsJournal.encodeTerminal .completed⟩ with
  | .sealed => pure ()
  | other => throw (IO.userError s!"empty-128: failed to seal at 128: {repr other}")
  assertNoSelection "empty-128" tok128 att128 128
  let (tok129, att129, src129) ← registerTrigger "empty-129" 6
  seedAttempt jStore att129 src129 (mkPrefix 129) true
  assertNoSelection "empty-129" tok129 att129 129
  Hydra.Sql.Postgres.closePool
  IO.println "SealedMultiPageRecovery: 128/129 recovery and exhausted no-selection (0/127/128/129) verified"

def main (args : List String) : IO Unit := do
  let [psql, services] := args
    | throw (IO.userError "expected psql services")
  setupDb psql services
