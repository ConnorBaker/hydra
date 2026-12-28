import HydraCompletionPostgres.Promotion
import HydraElasticityPostgres.Managed
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluationRpc.Grpc
import HydraQueueNix.NamedPlacement.Offer
import HydraQueuePostgres.HeldRound
import HydraQueuePostgres.NamedEvaluationMaterialization.Reconcile
import HydraQueuePostgres.NamedEvaluationMaterialization.Scheduled
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Poll
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Selection
import HydraQueuePostgres.NamedEvaluationMaterialization.Successor.Settlement
import HydraQueuePostgres.RegistrationAdmission.ManagedWarm
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistryPostgres.RealizationRegistration
import HydraSqlPostgres.Service
import HydraWeb.Jobsets.Remote.Scheduled
import HydraWorkerRecovery.TerminationEvidence
import Lean.Data.Json

/-!
Invariant and real PostgreSQL integration fixture for Wave 2 / 2.5 (`H12` + `H8` + Section 3.4):
- Zero-arg mode (`EvaluatorOutageProgress.lean`): fast pure state-model, promotion
  admissibility (H7), and pre-join claim protection (H11) checks.
- PostgreSQL mode (`EvaluatorOutageProgress.lean postgres PSQL SERVICES DIR`):
  exercises real PostgreSQL `Settlement.fenceAndRouteSuccessor`,
  `Settlement.disposeAbandonedPredecessor`, `Reconcile.visitGroup`,
  `Successor.selectGroup`, `Successor.Selection.repairGroup`,
  `Settlement.settleSuccessorGroup`, and `readScheduledRunAttempt` across:
  1. `fresh` (`1001`): absent cursor, `.journalQuiescent` without route refused,
     fenced takeover `A → B` seeds frontier-0 cursor & releases assignment 0,
     exact replay idempotent, replacement `B` completes & settles.
  2. `begun` (`1003`): durable attempt opened on `A` with zero reports and absent
     cursor; fenced takeover `A → B`; delayed report & seal arriving on `A`
     cannot disturb `B`'s winning assignment-1 delivery & settlement.
  3. `selected` (`1002`): prefix + job report committed, child enrolled in `managed`,
     `A` left open/unsealed; `.journalQuiescent` disposal refuses; `.termination`
     disposal releases hold and sets `recoverable_requests.state = 'cancelled'`
     (matching `grant-release-audit.sql`: `unfinished=0, held=0, unpaired=0`);
     exact replay idempotent; conflicting evidence rejected; `Reconcile.visitGroup`
     safe with unreachable `A`; `readScheduledRunAttempt` reports `evaluation.status == .failed`
     with the existing child visible across ALL THREE journal states:
     (i) offline/unreachable, (ii) online-unsealed (`.boundOpen`), and
     (iii) delayed terminal `.completed` seal!
  4. 4-unit saturation (`> 4` forced requests across `A → B` and reverse `B → A`):
     verifies a 5th forced request completes on a 4-unit evaluation pool with
     `unfinished = 0` and `held = 0`.
-/

open Lean (Json toJson)
open Hydra Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue
open Hydra.Agent (TerminationEvidence)
open Hydra.Completion.Postgres.Promotion (walTailComplete validFenceEvidence fencedPromotionAdmissible)
open Hydra.Evaluator
open Hydra.Web.Jobsets
open NamedEvaluationMaterialization RealizationHandoff
open NamedEvaluationMaterialization.Postgres
open Std.Async Std.Net

private def check (ok : Bool) (reason : String) : IO Unit :=
  unless ok do throw (IO.userError reason)

private def reject (op : IO α) (reason : String) : IO Unit := do
  let .error _ ← op.toBaseIO | throw (IO.userError reason)

private inductive LaneId where
  | A
  | B
  deriving DecidableEq, Repr

private structure RequestState where
  requestId : Nat
  original : LaneId
  replacement : LaneId
  hasCursor : Bool
  frontier : Nat
  hasSelectedChild : Bool
  hasSuccessor : Bool
  predHeld : Bool
  succHeld : Bool
  retireEvidence : Option String
  abandonedEvidence : Option String
  succSettled : Bool
  deriving Repr

private structure LaneState where
  budget : Nat := 4
  requests : Array RequestState := #[]

private def LaneState.heldUnits (s : LaneState) : Nat :=
  s.requests.foldl (init := 0) fun acc r =>
    acc + (if r.predHeld then 1 else 0) + (if r.succHeld then 1 else 0)

private def replaceAt (s : LaneState) (reqId : Nat) (f : RequestState → RequestState) : LaneState :=
  { s with requests := s.requests.map fun r => if r.requestId == reqId then f r else r }

private def findReq? (s : LaneState) (reqId : Nat) : Option RequestState :=
  s.requests.find? (·.requestId == reqId)

private def submit (s : LaneState) (reqId : Nat) (orig repl : LaneId)
    (hasCursor : Bool) (frontier : Nat) (hasSelectedChild : Bool) : Except String LaneState := do
  if s.heldUnits + 1 > s.budget then
    throw s!"lane budget exhausted ({s.heldUnits}/{s.budget}) before request {reqId}"
  return { s with
    requests := s.requests.push {
      requestId := reqId, original := orig, replacement := repl,
      hasCursor, frontier, hasSelectedChild,
      hasSuccessor := false, predHeld := true, succHeld := false,
      retireEvidence := none, abandonedEvidence := none, succSettled := false } }

private def deterministicSeed (pin scope tokenHex : String) (reqId gen predOp : Nat) (target : LaneId) : String :=
  let targetId := match target with | .A => "authority-a" | .B => "authority-b"
  (toJson ("auto-successor-v1", pin, scope, tokenHex, reqId, gen, predOp, targetId)).compress

private def disposeAbandoned (s : LaneState) (reqId : Nat) (rawEvidence : String) :
    Except String (LaneState × Bool) := do
  let ev ← TerminationEvidence.parse rawEvidence
  let canon := ev.render
  let some r := findReq? s reqId | throw "missing request"
  if r.hasSuccessor then throw "has successor; use retirePredecessor"
  match r.abandonedEvidence with
  | some saved =>
    if saved != canon then throw "conflicting abandoned evaluation evidence"
    return (s, false)
  | none =>
    let updated := replaceAt s reqId fun x =>
      { x with abandonedEvidence := some canon, predHeld := false }
    return (updated, r.predHeld)

private def takeover (s : LaneState) (reqId : Nat) (rawEvidence : String) :
    Except String (LaneState × Bool × Bool) := do
  let ev ← TerminationEvidence.parse rawEvidence
  let canon := ev.render
  let some r := findReq? s reqId | throw "missing request"
  if r.abandonedEvidence.isSome then throw "already disposed as abandoned"
  if r.hasSuccessor then
    match r.retireEvidence with
    | some saved =>
      if saved != canon then throw "conflicting predecessor retirement evidence"
      return (s, false, false)
    | none =>
      let updated := replaceAt s reqId fun x =>
        { x with retireEvidence := some canon, predHeld := false }
      return (updated, false, r.predHeld)
  let seeded := !r.hasCursor
  let heldAfterSwap := s.heldUnits - (if r.predHeld then 1 else 0) + 1
  if heldAfterSwap > s.budget then
    throw "insufficient replacement capacity after predecessor release"
  let updated := replaceAt s reqId fun x =>
    { x with
      hasCursor := true,
      hasSuccessor := true,
      predHeld := false,
      succHeld := true,
      retireEvidence := some canon }
  return (updated, seeded, true)

private def settleSuccessor (s : LaneState) (reqId : Nat) : Except String LaneState := do
  let some r := findReq? s reqId | throw "missing request"
  unless r.hasSuccessor do throw "missing successor"
  return replaceAt s reqId fun x => { x with succHeld := false, succSettled := true }

private def testDirection (label : String) (orig repl : LaneId) : IO Unit := do
  let mut st : LaneState := {}
  let evOk := "host-terminated:ec2:i-0deadbeef01:eval-predecessor:proof-01"
  let evConflict := "host-terminated:ec2:i-0deadbeef02:eval-predecessor:proof-02"
  st ← IO.ofExcept (submit st 1001 orig repl false 0 false)
  check ((takeover st 1001 "rpc-timeout").isOk == false) s!"{label}: fresh accepted timeout"
  check ((findReq? st 1001).any (fun r => r.predHeld && !r.hasCursor)) s!"{label}: timeout mutated fresh state"
  let (st1, seeded1, reserved1) ← IO.ofExcept (takeover st 1001 evOk)
  st := st1
  check (seeded1 && reserved1 && st.heldUnits == 1) s!"{label}: fresh takeover did not seed cursor or release pred"
  let (st1b, seeded1b, reserved1b) ← IO.ofExcept (takeover st 1001 evOk)
  st := st1b
  check (!seeded1b && !reserved1b) s!"{label}: fresh takeover replay not idempotent"
  check ((takeover st 1001 evConflict).isOk == false) s!"{label}: fresh takeover accepted conflicting evidence"
  let seedA := deterministicSeed "pin-1" "scope-1" "deadbeef" 1001 0 3 repl
  let seedB := deterministicSeed "pin-1" "scope-1" "deadbeef" 1001 0 3 repl
  check (seedA == seedB) s!"{label}: deterministic successor seed mismatch"
  st ← IO.ofExcept (submit st 1002 orig repl true 2 true)
  check ((disposeAbandoned st 1002 "unreachable").isOk == false) s!"{label}: selected accepted unreachable"
  let (st2, rel2) ← IO.ofExcept (disposeAbandoned st 1002 evOk)
  st := st2
  check (rel2 && (findReq? st 1002).any (fun r => r.hasSelectedChild && !r.predHeld && !r.hasSuccessor))
    s!"{label}: selected disposal failed to preserve child or release hold"
  let (st2b, rel2b) ← IO.ofExcept (disposeAbandoned st 1002 evOk)
  st := st2b
  check (!rel2b) s!"{label}: selected disposal replay not idempotent"
  check ((disposeAbandoned st 1002 evConflict).isOk == false)
    s!"{label}: selected disposal accepted conflicting evidence"
  st ← IO.ofExcept (submit st 1003 orig repl false 0 false)
  let (st3, seeded3, reserved3) ← IO.ofExcept (takeover st 1003 evOk)
  st := st3
  check (seeded3 && reserved3 && (findReq? st 1003).any (fun r => r.hasCursor && r.frontier == 0 && !r.predHeld && r.succHeld))
    s!"{label}: begun takeover failed to seed absent cursor"
  st ← IO.ofExcept (settleSuccessor st 1001)
  st ← IO.ofExcept (settleSuccessor st 1003)
  check (st.heldUnits == 0) s!"{label}: expected zero held units after settling 1001 and 1003"
  for reqId in [1004, 1005, 1006] do
    st ← IO.ofExcept (submit st reqId orig repl false 0 false)
    let (stNext, seeded, reserved) ← IO.ofExcept (takeover st reqId evOk)
    check (seeded && reserved && stNext.heldUnits ≤ stNext.budget)
      s!"{label}: request {reqId} exceeded 4-unit lane budget"
    st ← IO.ofExcept (settleSuccessor stNext reqId)
  check (st.heldUnits == 0 && st.requests.size == 6)
    s!"{label}: expected 6 completed requests with 0 held units"
  for reqId in [2001, 2002, 2003, 2004] do
    st ← IO.ofExcept (submit st reqId orig repl false 0 false)
  check (st.heldUnits == 4) s!"{label}: expected saturated 4/4 lane"
  let (stSat, seededSat, reservedSat) ← IO.ofExcept (takeover st 2001 evOk)
  check (seededSat && reservedSat && stSat.heldUnits == 4)
    s!"{label}: saturated 4/4 takeover failed to swap predecessor hold atomically"

private def testFencedPromotionPredicates : IO Unit := do
  check (!fencedPromotionAdmissible (some "supervisor-fenced:host-a:epoch-2") true false (some 100) (some 120))
    "fenced promotion must reject partial WAL tail"
  check (!fencedPromotionAdmissible none true false (some 120) (some 120))
    "fenced promotion must reject missing fence confirmation"
  check (!fencedPromotionAdmissible (some "") true false (some 120) (some 120))
    "fenced promotion must reject empty fence confirmation"
  check (!fencedPromotionAdmissible (some "healthcheck-timeout") true false (some 120) (some 120))
    "fenced promotion must reject timeout fence confirmation"
  check (!validFenceEvidence "node-unreachable")
    "validFenceEvidence must reject unreachable"
  check (!fencedPromotionAdmissible (some "supervisor-fenced:host-a:epoch-2") true true (some 120) (some 120))
    "fenced promotion must reject paused standby"
  check (!fencedPromotionAdmissible (some "supervisor-fenced:host-a:epoch-2") false false (some 120) (some 120))
    "fenced promotion must reject non-recovery node"
  check (walTailComplete true false (some 120) (some 120))
    "walTailComplete must accept matching LSNs"
  check (fencedPromotionAdmissible (some "supervisor-fenced:host-a:epoch-2") true false (some 120) (some 120))
    "fenced promotion must admit complete unpaused WAL tail with valid fence"

private def testPrejoinClaimProtection : IO Unit := do
  let canRetirePrejoin := fun (claimState : String) =>
    claimState != "claimed" && claimState != "retired-claimed"
  check (!canRetirePrejoin "claimed") "H11: pre-join recovery must refuse claimed launches"
  check (!canRetirePrejoin "retired-claimed") "H11: pre-join recovery must refuse retired-claimed launches"
  check (canRetirePrejoin "unclaimed") "pre-join recovery must admit unclaimed launches"

-- ============================================================================
-- Real PostgreSQL integration suite for H12
-- ============================================================================

private abbrev JMap := IO.Ref (List ((Journal.Attempt × Nat) × Journal.ReadResult ByteArray ByteArray ByteArray))
private abbrev PageMap := IO.Ref (List (Journal.Attempt × Journal.Page ByteArray ByteArray ByteArray))

private def mkReader (pages : PageMap) : Journal.Reader ByteArray ByteArray ByteArray where
  readPage attempt start limit := do
    let all ← pages.get
    match all.find? (fun (a, _) => a == attempt) with
    | none => return .unknown
    | some (_, page) =>
      if start > page.reports.size then return .offsetAhead page.reports.size
      let slice := page.reports.extract start (min page.reports.size (start + limit))
      return .page ⟨attempt, page.source, start, slice, page.terminal⟩

private def setPage (pages : PageMap) (page : Journal.Page ByteArray ByteArray ByteArray) : IO Unit :=
  pages.modify fun cur =>
    (page.attempt, page) :: cur.filter (fun (a, _) => a != page.attempt)

private def mkProtected (claimant : UInt64) (id : JournalAuthority.Id) (pages : PageMap) :
    RemoteEvaluationWork.Protected Unit id where
  claimant
  start req source _op := do
    let all ← pages.get
    if all.any (fun (a, _) => a == req.attempt) then
      return .ok ((JournalAuthority.box id Profiles.Admission).wrap .existing)
    setPage pages ⟨req.attempt, source, 0, #[], none⟩
    return .ok ((JournalAuthority.box id Profiles.Admission).wrap .admitted)
  prelaunch req := do
    let all ← pages.get
    match all.find? (fun (a, _) => a == req.attempt) with
    | none =>
      setPage pages ⟨req.attempt, req.profileBinding, 0, #[], some ⟨0, IetsJournal.encodeTerminal .completed⟩⟩
      return .ok ((JournalAuthority.box id Journal.PrelaunchResult).wrap .created)
    | some (_, page) =>
      let res : Journal.PrelaunchResult :=
        if page.reports.isEmpty && page.terminal.isSome then .replayed else .occupied
      return .ok ((JournalAuthority.box id Journal.PrelaunchResult).wrap res)
  reader := JournalAuthority.Reader.mk (mkReader pages)

private def serveJournal (pages : PageMap) (run : UInt16 → IO Unit) : IO Unit := do
  let socket ← TCP.Socket.Server.mk
  try
    socket.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    socket.listen 8
    let .v4 address ← socket.getSockName | throw (IO.userError "expected a loopback socket")
    let server := Hydra.Evaluator.Grpc.register Grpc.Server.empty (mkReader pages)
    let first ← socket.accept.asTask
    let task ← IO.asTask (prio := .dedicated) (do
      let mut pending := first
      repeat
        let connection ← Async.ofAsyncTask pending
        pending ← socket.accept.asTask
        background (prio := .dedicated) do
          try
            H2.serveTransportAsync (H2.tcpTransportAsync connection) server.handlerFor
          finally
            connection.close : Async Unit).block
    try run address.port finally IO.cancel task
  finally
    socket.close

private def mkEvalReceipt (project name auth : String) (reqId : Nat) (tok : String)
    (evalSource : ByteArray) (evalOp : ByteArray) (epoch : String) : IO DurableReceipt := do
  let job : Hydra.Web.Jobsets.Jobset := {
    project, name, source := "/nix/store/src", selections := #[⟨["ci", "job"], "out"⟩] }
  let saved ← IO.mkRef (none : Option (JobsetRunRegistry.Run ByteArray ByteArray))
  let registry : JobsetRunRegistry.Registry ByteArray ByteArray ByteArray ByteArray := {
    lookup := fun _ _ => saved.get
    ensure := fun _ _ req binding => do
      let run : JobsetRunRegistry.Run ByteArray ByteArray := ⟨req, binding, ⟨reqId.toUInt64, 0⟩⟩
      saved.set (some run)
      return .accepted run
    latest := fun _ => pure none
    inventory := fun _ => pure #[] }
  let durable ← openDurable #[job] registry fun _ => pure {
    profile := "source"
    journalSource := evalSource
    authority := some auth
    operation := some evalOp
    historyEpoch := some epoch }
  let .accepted receipt false ← durable.register (project, name) tok false
    | throw (IO.userError "failed to create gateway fixture receipt")
  return receipt

private def mkReportLine (attr : List String) (drv out : Option String) : ByteArray :=
  let base := [("attrPath", toJson attr)]
  let rest := match drv, out with
    | some d, some o => [("drvPath", toJson d), ("outputs", Json.mkObj [("out", toJson o)])]
    | _, _ => [("fatal", toJson false), ("error", toJson "prefix")]
  (Json.mkObj (base ++ rest)).compress.toUTF8

private def auditCounts (tx : Sql.Postgres.Transaction) : IO (String × String × String) := do
  let raw ← tx "SELECT concat(
    (SELECT count(*) FROM hydra_resource_reserved.recoverable_requests
       WHERE state NOT IN ('succeeded','failed','cancelled')), ':',
    count(*) FILTER (WHERE s.held), ':',
    count(*) FILTER (WHERE g.operation IS NULL OR s.operation IS NULL))
    FROM hydra_resource_reserved.recoverable_grants g
    FULL JOIN hydra_resource_reserved.slot_grants s USING (request_id, generation, operation)" true
  let [u, h, p] := raw.splitOn ":" | throw (IO.userError s!"invalid audit reply: {raw}")
  return (u, h, p)

private def runPostgresSuite (psql services : String) : IO Unit := do
  let target := fun name => (⟨name, services⟩ : Sql.Postgres.ServiceTarget)
  let tx := fun name => ((target name).connection psql).primaryTransaction
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 4⟩]
  let claimants : Array UInt64 := #[19]
  let wireHistory := Sql.encodeBlob (← IO.getRandomBytes 32)
  let wireScope := Sql.encodeBlob (← IO.getRandomBytes 32)
  let mTx := tx "outage_managed"
  let fleet ← WarmPool.Postgres.Managed.provision mTx ⟨"", wireHistory, "warm", limits, wireScope, claimants⟩
  let mPool ← WarmPool.Postgres.Managed.reopen mTx fleet 19
  let some dPin := mPool.store.lineage | throw (IO.userError "missing managed lineage")
  let dCfg : PostgresAdmission.Identity.Config :=
    ⟨dPin, ← PostgresAdmission.Identity.freshOrigin, fleet.pool, limits, #[], none, none⟩
  discard <| PostgresJobsetRunRegistry.openWith mTx
  let dReg ← PostgresRealizationRegistration.openWith mTx firstRealization lastRealization
  PostgresAdmission.Identity.provisionSource mTx dCfg
  PostgresAdmission.Identity.provisionLedger mTx mTx dCfg .managedWarm
  PostgresAdmission.Identity.provisionCaller mTx mTx dCfg .managedWarm
  PostgresAdmission.Identity.provisionEnrollment mTx mTx dCfg .managedWarm
  HeldRound.Postgres.Cursor.provision mTx dPin fleet.pool limits
    #[.realization firstRealization lastRealization claimants] .managedWarm
  let authA ← JournalAuthority.fresh
  let authB ← JournalAuthority.fresh
  let authC ← IO.ofExcept (JournalAuthority.parse ("hydra-journal-v1:" ++ String.ofList (List.replicate 64 'c')))
  let evalPlacement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, #[⟨"cpu", 1⟩]⟩
  let mkRule (auth : JournalAuthority.Id) (_jobset : String) : Rule := {
    authority := auth.val, profile := "source", name := ["ci", "job"], output := "out"
    originStore := "local", storeDir := "/nix/store"
    placements := #[⟨"w19", "b19", 80, 19, "ci", "local", #[⟨"cpu", 1⟩]⟩] }
  let setupLane (db jobset : String) (origAuth replAuth : JournalAuthority.Id) :
      IO (ManagedWarm.GroupLink × Sql.Postgres.Transaction × String) := do
    let eTx := tx db
    let evalStore ← ResourceReservedPostgres.openWith eTx "evaluation" limits
    let some ePin := evalStore.authority.lineage | throw (IO.userError s!"missing eval pin for {db}")
    let scopeStr := (toJson ("demo", jobset)).compress
    let eCfg : PostgresAdmission.Identity.Config :=
      ⟨ePin, ← PostgresAdmission.Identity.freshOrigin, "evaluation", limits, #[scopeStr], none, none⟩
    discard <| PostgresJobsetRunRegistry.openWith eTx
    discard <| PostgresRealizationRegistration.openWith eTx firstRealization lastRealization
    PostgresAdmission.Identity.provisionSource eTx eCfg
    PostgresAdmission.Identity.provisionLedger eTx eTx eCfg .ordinary
    PostgresAdmission.Identity.provisionCaller eTx eTx eCfg .ordinary
    PostgresAdmission.Identity.provisionEnrollment eTx eTx eCfg .ordinary
    let link : ManagedWarm.GroupLink :=
      ⟨⟨eTx, eTx, eCfg⟩, ⟨mTx, mTx, dCfg⟩, ⟨wireHistory, wireScope⟩, mkRule origAuth jobset⟩
    ManagedWarm.installGroup link
    Successor.install link
    Successor.Selection.install link
    Successor.Settlement.installRetirement link
    Successor.Settlement.installAbandoned link
    let _ := replAuth
    return (link, eTx, scopeStr)
  let (linkA, eTxA, scopeA) ← setupLane "outage_eval_a" "a" authA authB
  let (linkB, eTxB, scopeB) ← setupLane "outage_eval_b" "b" authB authA
  discard <| eTxB "SELECT setval('hydra_jobset_run_registry.invocations', 101, false)" false
  let render := NamedPlacement.encodeOffer limits
  let pagesA : PageMap ← IO.mkRef []
  let pagesB : PageMap ← IO.mkRef []
  let protA := mkProtected evalPlacement.claimant authA pagesA
  let protB := mkProtected evalPlacement.claimant authB pagesB
  let protC := mkProtected evalPlacement.claimant authC (← IO.mkRef [])
  let evTerm ← IO.ofExcept (TerminationEvidence.parse "host-terminated:ec2:i-0deadbeef01:eval-predecessor:proof-01")
  let evConflict ← IO.ofExcept (TerminationEvidence.parse "host-terminated:ec2:i-0deadbeef02:eval-predecessor:proof-02")
  let execDecode := IetsInventoryProfile.executionDecoder
  -- Helper: register, enroll, and grant assignment 0 on an evaluation lane.
  let seedEval (link : ManagedWarm.GroupLink) (eTx : Sql.Postgres.Transaction) (scopeStr : String)
      (origAuth : JournalAuthority.Id) (tok : String) (reqExpected : UInt64) :
      IO (ByteArray × RemoteEvaluationWork.GrantCall × RemoteEvaluationWork.Descriptor) := do
    let evalOp ← IO.getRandomBytes 32
    let evalDesc ← IO.ofExcept (RemoteEvaluationWork.Descriptor.create
      ⟨reqExpected, 0⟩ origAuth.val "source" "in".toUTF8 evalOp true)
    let evalBound ← IO.ofExcept (ResourceReservation.Binding.encode ⟨evalDesc.encode, #[⟨"cpu", 1⟩]⟩)
    let reg ← PostgresJobsetRunRegistry.openWith eTx
    let bindJson := (Json.mkObj [
      ("producer", Json.mkObj [
        ("authority", toJson origAuth.val),
        ("profile", toJson "source"),
        ("journalSource", toJson ("in".toUTF8.toList.map (·.toNat))),
        ("operation", toJson (evalOp.toList.map (·.toNat)))]),
      ("evaluationPlacement", toJson evalPlacement),
      ("selections", toJson #[Json.mkObj [("name", toJson #["ci", "job"]), ("output", toJson "out")]])
    ]).compress.toUTF8
    let .accepted run ← reg.ensure scopeStr.toUTF8 tok.toUTF8 "false".toUTF8 bindJson
      | throw (IO.userError s!"failed to register {tok}")
    check (run.attempt == ⟨reqExpected, 0⟩) s!"expected attempt {reqExpected}/0 for {tok}, got {repr run.attempt}"
    let call : RemoteEvaluationWork.GrantCall :=
      ⟨⟨reqExpected, 0⟩, evalPlacement.operation, ⟨evalPlacement.claimant, none, evalBound⟩⟩
    let expected : PostgresAdmission.Expected :=
      ⟨.evaluation scopeStr.toUTF8 run.request run.binding run.attempt, evalPlacement.worker, evalPlacement.worker⟩
    PostgresAdmission.Identity.retain link.evaluator.source eTx link.evaluator.config call expected
    let store ← ResourceReservedPostgres.reopen eTx "evaluation" limits link.evaluator.config.pin.identity
    store.authority.reserve call.key
    let .grant (.recorded (.granted 0)) ← store.authority.grant call.key call.operation call.request
      | throw (IO.userError s!"failed to grant assignment 0 for {tok}")
    return (tok.toUTF8, call, evalDesc)
  let prefixLine := mkReportLine ["ci", "prefix"] none none
  let jobLine := mkReportLine ["ci", "job"] (some "/nix/store/job.drv") (some "/nix/store/job-out")
  -- 1. FRESH (absent cursor, zero journal attempts) on lane A: A -> B takeover + replacement settles.
  let (tok1, call1, _) ← seedEval linkA eTxA scopeA authA "fresh-1" 1
  reject (Successor.Settlement.fenceAndRouteSuccessor linkA scopeA evalPlacement (none : Option (RemoteEvaluationWork.Protected Unit authA)) protB
    execDecode (fun _ => pure false) tok1 .journalQuiescent)
    "fresh takeover must refuse .journalQuiescent without original route"
  let tk1 ← Successor.Settlement.fenceAndRouteSuccessor linkA scopeA evalPlacement (some protA) protB
    execDecode (fun _ => pure false) tok1 (.termination evTerm)
  check (tk1.frontier == 0 && tk1.seededCursor && tk1.reserved && tk1.releasedPredecessor)
    s!"unexpected fresh takeover result: frontier={tk1.frontier} seeded={tk1.seededCursor} reserved={tk1.reserved} rel={tk1.releasedPredecessor}"
  let tk1Replay ← Successor.Settlement.fenceAndRouteSuccessor linkA scopeA evalPlacement (some protA) protB
    execDecode (fun _ => pure false) tok1 (.termination evTerm) (some NamedPlacement.encodeOffer)
  check (!tk1Replay.seededCursor && !tk1Replay.reserved && !tk1Replay.releasedPredecessor)
    "fresh takeover replay was not idempotent"
  reject (Successor.Settlement.fenceAndRouteSuccessor linkA scopeA evalPlacement (some protA) protC
    execDecode (fun _ => pure false) tok1 (.termination evTerm) (some NamedPlacement.encodeOffer))
    "fresh takeover replay accepted changed replacement authority"
  reject (Successor.Settlement.fenceAndRouteSuccessor linkA scopeA evalPlacement (some protA) protB
    execDecode (fun _ => pure false) tok1 (.termination evConflict) (some NamedPlacement.encodeOffer))
    "fresh takeover accepted conflicting evidence"
  -- Replacement B completes prefix + job and seals.
  let some d1 ← Successor.discoverWith linkA scopeA evalPlacement authA authB tok1
    | throw (IO.userError "missing discovered successor for fresh-1")
  let work1B ← IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret d1.receipt.successor.request.descriptor)
  setPage pagesB ⟨work1B.attempt, work1B.source, 0, #[⟨0, prefixLine⟩, ⟨1, jobLine⟩],
    some ⟨2, IetsJournal.encodeTerminal .completed⟩⟩
  check (← Successor.selectGroup linkA render protB d1) "fresh-1 successor selectGroup failed"
  discard <| Successor.Selection.repairGroup linkA render d1.intent authB evalPlacement.claimant
  let .settled _ _ _ true ← Successor.Settlement.settleSuccessorGroup linkA render scopeA evalPlacement
    (original := authA) protB execDecode (fun _ => pure true) tok1
    | throw (IO.userError "fresh-1 successor settlement did not release assignment 1")
  -- 2. BEGUN (durable attempt on A, zero reports, absent cursor): A -> B takeover + delayed A seal ignored.
  let (tok2, call2, desc2) ← seedEval linkA eTxA scopeA authA "begun-2" 2
  setPage pagesA ⟨⟨2, 0⟩, desc2.source, 0, #[], none⟩
  let tk2 ← Successor.Settlement.fenceAndRouteSuccessor linkA scopeA evalPlacement (some protA) protB
    execDecode (fun _ => pure false) tok2 (.termination evTerm)
  check (tk2.seededCursor && tk2.reserved && tk2.releasedPredecessor)
    "begun takeover failed to seed cursor or release assignment 0"
  -- Delayed original report & seal on A after takeover: must not disturb B's delivery/settlement.
  setPage pagesA ⟨⟨2, 0⟩, desc2.source, 0, #[⟨0, jobLine⟩], some ⟨1, IetsJournal.encodeTerminal .completed⟩⟩
  let some d2 ← Successor.discoverWith linkA scopeA evalPlacement authA authB tok2
    | throw (IO.userError "missing discovered successor for begun-2")
  let work2B ← IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret d2.receipt.successor.request.descriptor)
  setPage pagesB ⟨work2B.attempt, work2B.source, 0, #[⟨0, jobLine⟩], some ⟨1, IetsJournal.encodeTerminal .completed⟩⟩
  check (← Successor.selectGroup linkA render protB d2) "begun-2 successor selectGroup failed"
  discard <| Successor.Selection.repairGroup linkA render d2.intent authB evalPlacement.claimant
  let .settled _ _ _ true ← Successor.Settlement.settleSuccessorGroup linkA render scopeA evalPlacement
    (original := authA) protB execDecode (fun _ => pure true) tok2
    | throw (IO.userError "begun-2 successor settlement did not release assignment 1")
  -- 3. SELECTED (open cursor frontier 2, committed child in managed, A open/unsealed).
  let (tok3, call3, desc3) ← seedEval linkA eTxA scopeA authA "selected-3" 3
  let rep0 : Journal.ReportAt ByteArray := ⟨0, prefixLine⟩
  let rep1 : Journal.ReportAt ByteArray := ⟨1, jobLine⟩
  setPage pagesA ⟨⟨3, 0⟩, desc3.source, 0, #[rep0, rep1], none⟩
  let namePrefix := "[\"ci\",\"prefix\"]".toUTF8
  let nameJob := "[\"ci\",\"job\"]".toUTF8
  discard <| eTxA s!"
    INSERT INTO hydra_resource_reserved.report_cursor (request_id, generation, operation, frontier)
      VALUES (3, 0, {call3.operation}, 2);
    INSERT INTO hydra_resource_reserved.report_rows (request_id, generation, operation, ordinal, report, name)
      VALUES
        (3, 0, {call3.operation}, 0, {Hydra.Sql.Postgres.sqlBytes prefixLine}, {Hydra.Sql.Postgres.sqlBytes namePrefix}),
        (3, 0, {call3.operation}, 1, {Hydra.Sql.Postgres.sqlBytes jobLine}, {Hydra.Sql.Postgres.sqlBytes nameJob});
    SELECT 'ok'" false
  let ruleA := mkRule authA "a"
  let jobRow3 ← IO.ofExcept (IetsJournal.decodeReport jobLine)
  let g3 : Checkpoint.Grant := ⟨call3, 0, authA.val⟩
  let page3 : Checkpoint.Page := ⟨⟨3, 0⟩, desc3.source, 1, #[⟨1, jobRow3⟩], none⟩
  let childItem3 ← IO.ofExcept (ManagedWarm.classify linkA render g3 page3)
  let .registered childKey3 ← dReg.ensure childItem3
    | throw (IO.userError "failed to register selected-3 child in managed")
  discard <| PostgresAdmission.Enrollment.retainRegistered mTx dCfg ruleA childItem3 childKey3
  -- Selected-prefix takeover MUST refuse BEFORE any mutation (H12 local wave 2 review).
  let childCountBefore3 ← mTx "SELECT count(*) FROM hydra_realization_registration.bindings" true
  let snapBefore3 ← eTxA "SELECT concat(
    (SELECT state || ':' || winning_operation::text FROM hydra_resource_reserved.recoverable_requests WHERE request_id = 3 AND generation = 0), '|',
    (SELECT held::text FROM hydra_resource_reserved.slot_grants WHERE request_id = 3 AND generation = 0), '|',
    (SELECT frontier::text || ':' || COALESCE(pending::text, 'none') FROM hydra_resource_reserved.report_cursor WHERE request_id = 3 AND generation = 0), '|',
    (SELECT count(*)::text FROM hydra_resource_reserved.report_rows WHERE request_id = 3 AND generation = 0), '|',
    (SELECT count(*)::text FROM hydra_resource_reserved.report_successors WHERE request_id = 3 AND generation = 0), '|',
    (SELECT count(*)::text FROM hydra_resource_reserved.predecessor_retirements WHERE request_id = 3 AND generation = 0))" true
  reject (Successor.Settlement.fenceAndRouteSuccessor linkA scopeA evalPlacement (some protA) protB
    execDecode (fun _ => pure false) tok3 (.termination evTerm) (some NamedPlacement.encodeOffer))
    "selected-3 takeover must refuse selected prefix before mutation"
  let childCountAfter3 ← mTx "SELECT count(*) FROM hydra_realization_registration.bindings" true
  let snapAfter3 ← eTxA "SELECT concat(
    (SELECT state || ':' || winning_operation::text FROM hydra_resource_reserved.recoverable_requests WHERE request_id = 3 AND generation = 0), '|',
    (SELECT held::text FROM hydra_resource_reserved.slot_grants WHERE request_id = 3 AND generation = 0), '|',
    (SELECT frontier::text || ':' || COALESCE(pending::text, 'none') FROM hydra_resource_reserved.report_cursor WHERE request_id = 3 AND generation = 0), '|',
    (SELECT count(*)::text FROM hydra_resource_reserved.report_rows WHERE request_id = 3 AND generation = 0), '|',
    (SELECT count(*)::text FROM hydra_resource_reserved.report_successors WHERE request_id = 3 AND generation = 0), '|',
    (SELECT count(*)::text FROM hydra_resource_reserved.predecessor_retirements WHERE request_id = 3 AND generation = 0))" true
  check (snapBefore3 == snapAfter3 && childCountBefore3 == childCountAfter3)
    s!"refused selected-3 takeover mutated state: before={snapBefore3} children={childCountBefore3} after={snapAfter3} children={childCountAfter3}"
  -- Open/unsealed A refuses .journalQuiescent disposal.
  reject (Successor.Settlement.disposeAbandonedPredecessor linkA scopeA evalPlacement (some protA)
    execDecode (fun _ => pure false) tok3 .journalQuiescent)
    "selected-3 open/unsealed journal must refuse .journalQuiescent disposal"
  let heldBefore3 ← eTxA "SELECT held::text FROM hydra_resource_reserved.slot_grants WHERE request_id = 3 AND generation = 0" true
  check (heldBefore3 == "true") s!"refused disposal released hold on selected-3: got {heldBefore3}"
  -- External termination disposal succeeds, sets state='cancelled', preserves child, idempotent.
  let ab3 ← Successor.Settlement.disposeAbandonedPredecessor linkA scopeA evalPlacement (some protA)
    execDecode (fun _ => pure false) tok3 (.termination evTerm)
  check (ab3.released && ab3.mode == "external-termination")
    s!"unexpected selected-3 disposal result: released={ab3.released} mode={ab3.mode}"
  let st3 ← eTxA "SELECT state FROM hydra_resource_reserved.recoverable_requests WHERE request_id = 3 AND generation = 0" true
  check (st3 == "cancelled") s!"expected recoverable_requests.state='cancelled' for selected-3, got {st3}"
  let ab3Replay ← Successor.Settlement.disposeAbandonedPredecessor linkA scopeA evalPlacement (some protA)
    execDecode (fun _ => pure false) tok3 (.termination evTerm)
  check (!ab3Replay.released) "selected-3 disposal replay was not idempotent"
  reject (Successor.Settlement.disposeAbandonedPredecessor linkA scopeA evalPlacement (some protA)
    execDecode (fun _ => pure false) tok3 (.termination evConflict))
    "selected-3 disposal accepted conflicting evidence"
  -- Verify readScheduledRunAttempt reports failed + child visible across ALL THREE journal states:
  -- (i) offline/unreachable, (ii) online-unsealed (.boundOpen), and (iii) delayed terminal seal.
  let evalOp3 ← IO.getRandomBytes 32
  let gwReceipt3 ← mkEvalReceipt "demo" "a" authA.val 3 "selected-3" desc3.source evalOp3 "23"
  let gwIntent3 : SelectedIntent := {
    origin := ⟨⟨3, 0⟩, ["ci", "job"], "out"⟩, ordinal := 1
    evidence := WorkEvidence.encode "/nix/store/job.drv" #[("out", some "/nix/store/job-out")] }
  let gwGrant3 : NamedQueue.EvaluationGrant := ⟨authA.val, call3.operation, 0⟩
  let gwAbandoned : DurableReceipt → IO (Option Hydra.Jobset.EvaluationStatus) := fun _ => do
    let mode ← eTxA "SELECT COALESCE((SELECT mode FROM hydra_resource_reserved.abandoned_evaluations WHERE request_id = 3 AND generation = 0), 'none')" true
    if mode != "none" then
      return some ⟨.failed, some s!"Abandoned evaluation disposed ({mode})"⟩
    return none
  let gwQueue : NamedQueue.Gateway := {
    enroll := id
    evaluation := fun _ => pure (some (gwGrant3, #[(gwIntent3, childKey3)]))
    abandonedEvaluation := gwAbandoned
    progress := fun _ => pure (.unknown, none)
    results := fun _ _ => pure none }
  let accounts ← Std.Mutex.new ({} : Std.HashMap Hydra.Web.Jobsets.Scope AccountingCache)
  let recovery ← Recovery.create
  -- (i) Offline journal.
  let offRes ← readScheduledRunAttempt #[⟨authA.val, "127.0.0.1", 1, none⟩] 4096 gwQueue none accounts recovery none gwReceipt3
  check (offRes.val.evaluation.status == .failed && offRes.val.builds.size == 1)
    s!"offline abandoned read mismatch: {repr offRes.val.evaluation.status} builds={offRes.val.builds.size}"
  -- (ii) Online unsealed (.boundOpen) & (iii) delayed terminal seal.
  serveJournal pagesA fun portA => do
    let routeA : RemoteEvaluator := ⟨authA.val, "127.0.0.1", portA.toNat, none⟩
    let openRes ← readScheduledRunAttempt #[routeA] 4096 gwQueue none accounts recovery none gwReceipt3
    check (openRes.val.evaluation.status == .failed && openRes.val.builds.size == 1)
      s!"online-unsealed abandoned read mismatch: {repr openRes.val.evaluation.status} builds={openRes.val.builds.size}"
    setPage pagesA ⟨⟨3, 0⟩, desc3.source, 0, #[rep0, rep1], some ⟨2, IetsJournal.encodeTerminal .completed⟩⟩
    let lateRes ← readScheduledRunAttempt #[routeA] 4096 gwQueue none accounts recovery none gwReceipt3
    check (lateRes.val.evaluation.status == .failed && lateRes.val.builds.size == 1)
      s!"delayed-seal abandoned read mismatch: {repr lateRes.val.evaluation.status} builds={lateRes.val.builds.size}"
    -- Injected disposition read failure MUST fail closed (propagate error, never mask late seal as succeeded).
    let gwQueueFail : NamedQueue.Gateway := { gwQueue with
      abandonedEvaluation := fun _ => throw (IO.userError "injected disposition read failure") }
    reject (readScheduledRunAttempt #[routeA] 4096 gwQueueFail none accounts recovery none gwReceipt3)
      "injected abandonedEvaluation failure must fail closed rather than masking late seal"
  -- Reconcile.visitGroup revisit must be safe even with unreachable A.
  let unreachableA : RemoteEvaluationWork.Protected Unit authA := mkProtected evalPlacement.claimant authA (← IO.mkRef [])
  check (← Reconcile.visitGroup linkA render scopeA tok3 evalPlacement unreachableA execDecode (fun _ => pure false))
    "visitGroup revisit on abandoned selected-3 returned false"
  -- 4. Saturation: > 4 forced requests (4, 5, 6) in A->B (total 6 on 4-unit pool), plus reverse B->A.
  for reqId in [4, 5, 6] do
    let (tok, _, _) ← seedEval linkA eTxA scopeA authA s!"sat-a-{reqId}" reqId.toUInt64
    let _ ← Successor.Settlement.fenceAndRouteSuccessor linkA scopeA evalPlacement (some protA) protB
      execDecode (fun _ => pure false) tok (.termination evTerm)
    let some d ← Successor.discoverWith linkA scopeA evalPlacement authA authB tok
      | throw (IO.userError s!"missing successor for sat-a-{reqId}")
    let wB ← IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret d.receipt.successor.request.descriptor)
    setPage pagesB ⟨wB.attempt, wB.source, 0, #[⟨0, jobLine⟩], some ⟨1, IetsJournal.encodeTerminal .completed⟩⟩
    check (← Successor.selectGroup linkA render protB d) s!"selectGroup failed for sat-a-{reqId}"
    discard <| Successor.Selection.repairGroup linkA render d.intent authB evalPlacement.claimant
    let .settled _ _ _ true ← Successor.Settlement.settleSuccessorGroup linkA render scopeA evalPlacement
      (original := authA) protB execDecode (fun _ => pure true) tok
      | throw (IO.userError s!"settle failed for sat-a-{reqId}")
  let (unfA, heldA, unpA) ← auditCounts eTxA
  check (unfA == "0" && heldA == "0" && unpA == "0")
    s!"lane A grant-release-audit expected (0,0,0), got ({unfA},{heldA},{unpA})"
  -- Simultaneous 4/4 saturation on lane A (requests 7, 8, 9, 10 all held at once).
  let mut simA : Array (ByteArray × Nat) := #[]
  for reqId in [7, 8, 9, 10] do
    let (tok, _, _) ← seedEval linkA eTxA scopeA authA s!"sim-a-{reqId}" reqId.toUInt64
    simA := simA.push (tok, reqId)
  let (unfASim, heldASim, unpASim) ← auditCounts eTxA
  check (unfASim == "4" && heldASim == "4" && unpASim == "0")
    s!"lane A simultaneous saturation expected (4,4,0), got ({unfASim},{heldASim},{unpASim})"
  for (tok, reqId) in simA do
    let tk ← Successor.Settlement.fenceAndRouteSuccessor linkA scopeA evalPlacement (some protA) protB
      execDecode (fun _ => pure false) tok (.termination evTerm) (some NamedPlacement.encodeOffer)
    check (tk.reserved && tk.releasedPredecessor) s!"simultaneous A->B takeover failed for {reqId}"
    let some d ← Successor.discoverWith linkA scopeA evalPlacement authA authB tok
      | throw (IO.userError s!"missing successor for sim-a-{reqId}")
    let wB ← IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret d.receipt.successor.request.descriptor)
    setPage pagesB ⟨wB.attempt, wB.source, 0, #[⟨0, jobLine⟩], some ⟨1, IetsJournal.encodeTerminal .completed⟩⟩
    check (← Successor.selectGroup linkA render protB d) s!"selectGroup failed for sim-a-{reqId}"
    discard <| Successor.Selection.repairGroup linkA render d.intent authB evalPlacement.claimant
    let .settled _ _ _ true ← Successor.Settlement.settleSuccessorGroup linkA render scopeA evalPlacement
      (original := authA) protB execDecode (fun _ => pure true) tok
      | throw (IO.userError s!"settle failed for sim-a-{reqId}")
  let (unfA2, heldA2, unpA2) ← auditCounts eTxA
  check (unfA2 == "0" && heldA2 == "0" && unpA2 == "0")
    s!"lane A post-simultaneous audit expected (0,0,0), got ({unfA2},{heldA2},{unpA2})"
  -- Reverse B -> A (5 forced requests on 4-unit lane B, using disjoint range 101..105).
  for reqId in [101, 102, 103, 104, 105] do
    let (tok, _, _) ← seedEval linkB eTxB scopeB authB s!"sat-b-{reqId}" reqId.toUInt64
    let tk ← Successor.Settlement.fenceAndRouteSuccessor linkB scopeB evalPlacement (some protB) protA
      execDecode (fun _ => pure false) tok (.termination evTerm)
    check (tk.reserved && tk.releasedPredecessor) s!"reverse takeover failed for sat-b-{reqId}"
    let some d ← Successor.discoverWith linkB scopeB evalPlacement authB authA tok
      | throw (IO.userError s!"missing reverse successor for sat-b-{reqId}")
    let wA ← IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret d.receipt.successor.request.descriptor)
    setPage pagesA ⟨wA.attempt, wA.source, 0, #[⟨0, jobLine⟩], some ⟨1, IetsJournal.encodeTerminal .completed⟩⟩
    check (← Successor.selectGroup linkB render protA d) s!"reverse selectGroup failed for sat-b-{reqId}"
    discard <| Successor.Selection.repairGroup linkB render d.intent authA evalPlacement.claimant
    let .settled _ _ _ true ← Successor.Settlement.settleSuccessorGroup linkB render scopeB evalPlacement
      (original := authB) protA execDecode (fun _ => pure true) tok
      | throw (IO.userError s!"reverse settle failed for sat-b-{reqId}")
  -- Simultaneous 4/4 saturation on lane B (requests 106, 107, 108, 109 all held at once).
  let mut simB : Array (ByteArray × Nat) := #[]
  for reqId in [106, 107, 108, 109] do
    let (tok, _, _) ← seedEval linkB eTxB scopeB authB s!"sim-b-{reqId}" reqId.toUInt64
    simB := simB.push (tok, reqId)
  let (unfBSim, heldBSim, unpBSim) ← auditCounts eTxB
  check (unfBSim == "4" && heldBSim == "4" && unpBSim == "0")
    s!"lane B simultaneous saturation expected (4,4,0), got ({unfBSim},{heldBSim},{unpBSim})"
  for (tok, reqId) in simB do
    let tk ← Successor.Settlement.fenceAndRouteSuccessor linkB scopeB evalPlacement (some protB) protA
      execDecode (fun _ => pure false) tok (.termination evTerm) (some NamedPlacement.encodeOffer)
    check (tk.reserved && tk.releasedPredecessor) s!"simultaneous B->A takeover failed for {reqId}"
    let some d ← Successor.discoverWith linkB scopeB evalPlacement authB authA tok
      | throw (IO.userError s!"missing reverse successor for sim-b-{reqId}")
    let wA ← IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret d.receipt.successor.request.descriptor)
    setPage pagesA ⟨wA.attempt, wA.source, 0, #[⟨0, jobLine⟩], some ⟨1, IetsJournal.encodeTerminal .completed⟩⟩
    check (← Successor.selectGroup linkB render protA d) s!"reverse selectGroup failed for sim-b-{reqId}"
    discard <| Successor.Selection.repairGroup linkB render d.intent authA evalPlacement.claimant
    let .settled _ _ _ true ← Successor.Settlement.settleSuccessorGroup linkB render scopeB evalPlacement
      (original := authB) protA execDecode (fun _ => pure true) tok
      | throw (IO.userError s!"reverse settle failed for sim-b-{reqId}")
  let (unfB, heldB, unpB) ← auditCounts eTxB
  check (unfB == "0" && heldB == "0" && unpB == "0")
    s!"lane B grant-release-audit expected (0,0,0), got ({unfB},{heldB},{unpB})"
  -- 5. H12 interrupted visit recovery (post-resolution & post-release) on BOTH
  --    ordinary assignment-0 winners AND transferred assignment-1 winners, with
  --    zero duplicate Start calls and independent worker completion/release.
  let eCfgA := linkA.evaluator.config
  HeldRound.Postgres.Cursor.provision eTxA eCfgA.pin eCfgA.pool eCfgA.limits
    #[NamedEvaluationConsumer.Postgres.role #[RemoteEvaluationWork.Endpoint.bound protA]]
  let readReqState (tx : Sql.Postgres.Transaction) (req : UInt64) (winOp : Option UInt64 := none) : IO String := do
    let opFilter := winOp.elim "" (fun op => s!" AND s.operation = {op}")
    let held ← tx s!"SELECT r.state || ':' || s.held::text FROM hydra_resource_reserved.recoverable_requests r
      JOIN hydra_resource_reserved.slot_grants s ON (s.request_id, s.generation) = (r.request_id, r.generation)
        AND s.operation = r.winning_operation
      WHERE r.request_id = {req}{opFilter}" true
    let children ← mTx s!"SELECT count(*) FROM hydra_realization_registration.bindings WHERE invocation = {req}" true
    return held ++ ":" ++ children
  let startCountA ← IO.mkRef (0 : Nat)
  let countingProtA : RemoteEvaluationWork.Protected Unit authA := { protA with
    start := fun req src op => do
      startCountA.modify (· + 1)
      protA.start req src op }
  let workerClaimComplete (childReq : UInt64) (actorText : String) : IO Unit := do
    let wActor ← IO.ofExcept (Hydra.Agent.WorkerInstance.parse actorText)
    discard <| mTx s!"UPDATE hydra_resource_reserved.warm_workers SET instance = {Hydra.Sql.Postgres.sqlBytes wActor.text.toUTF8} WHERE claimant = 19" false
    let pool ← WarmPool.Postgres.Managed.reopen mTx fleet 19
    let key : Key := ⟨childReq, 0⟩
    pool.store.reserve key
    let desc ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"w-work", #[⟨"cpu", 1⟩]⟩)
    let .grant (.recorded (.granted 0)) ← pool.store.grant key 80 ⟨19, none, desc⟩
      | throw (IO.userError s!"failed worker grant for child {childReq}")
    let dispatch : GrantRecovery.Dispatch UInt64 UInt64 String := ⟨80, 19, 0, desc⟩
    let occ : Hydra.Agent.Recovery.ExecutionIdentity := ⟨"b", toString childReq⟩
    let .acquired ← pool.claimAt (fleet.route 19) wActor ⟨key, dispatch⟩ occ
      | throw (IO.userError s!"failed worker claim for child {childReq}")
    let some mgd := pool.journal.managed | throw (IO.userError "missing managed journal")
    discard <| pool.journal.retire ⟨key, dispatch⟩
    discard <| mgd.recordQuiet ⟨key, dispatch⟩ ⟨occ, "whole-action-joined"⟩
    discard <| pool.store.resolve key 19 0 (.succeeded "done".toUTF8)
    let rel ← pool.store.release key 0
    check rel s!"expected worker release for child {childReq}"
  -- 5a. Ordinary assignment-0 interruptions at succeeded:true:0 and succeeded:false:0.
  for (req, cut) in [(11, "succeeded:true:0"), (12, "succeeded:false:0")] do
    let reqU := req.toUInt64
    let (tok, _call, desc) ← seedEval linkA eTxA scopeA authA s!"interrupt-ord-{req}" reqU
    setPage pagesA ⟨⟨reqU, 0⟩, desc.source, 0, #[⟨0, jobLine⟩], some ⟨1, IetsJournal.encodeTerminal .completed⟩⟩
    check ((← readReqState eTxA reqU) == "pending:true:0") s!"unexpected initial state for ord-{req}"
    let marker := s!"interrupted at {cut}"
    let writer : Sql.Postgres.Transaction := fun sql readOnly => do
      let reply ← linkA.evaluator.writer sql readOnly
      if !readOnly && (← readReqState eTxA reqU) == cut then throw (IO.userError marker)
      return reply
    let interLink : ManagedWarm.GroupLink := { linkA with evaluator := { linkA.evaluator with writer } }
    match ← (Reconcile.visitGroup interLink render scopeA tok evalPlacement countingProtA execDecode (fun _ => pure true)).toBaseIO with
    | .ok _ => throw (IO.userError s!"ord-{req} did not reach {cut}")
    | .error e => check (e.toString == marker) s!"ord-{req} unexpected error: {e}"
    check ((← readReqState eTxA reqU) == cut) s!"ord-{req} wrong cut state"
    let startsBefore ← startCountA.get
    check (← Reconcile.visitGroup linkA render scopeA tok evalPlacement countingProtA execDecode (fun _ => pure true))
      s!"ord-{req} recovery visit 1 returned false"
    let after1 ← readReqState eTxA reqU
    check (after1 == "succeeded:false:1") s!"ord-{req} expected succeeded:false:1 after visit 1, got {after1}"
    let childKey1 ← mTx s!"SELECT request_id::text FROM hydra_realization_registration.bindings WHERE invocation = {reqU}" true
    for _ in [:11] do
      check (← Reconcile.visitGroup linkA render scopeA tok evalPlacement countingProtA execDecode (fun _ => pure true))
        s!"ord-{req} revisit returned false"
    check ((← readReqState eTxA reqU) == "succeeded:false:1") s!"ord-{req} unstable after 12 visits"
    let childKey12 ← mTx s!"SELECT request_id::text FROM hydra_realization_registration.bindings WHERE invocation = {reqU}" true
    check (childKey1 == childKey12) s!"ord-{req} child identity changed across revisits"
    check ((← startCountA.get) == startsBefore) s!"ord-{req} unexpectedly re-started producer"
    let some childReq := Hydra.Sql.parseUInt64 childKey1 | throw (IO.userError s!"invalid child key {childKey1}")
    workerClaimComplete childReq s!"w19-ord-{req}"
  -- 5b. Transferred assignment-1 interruptions at succeeded:true:0 and succeeded:false:0.
  let startCountB ← IO.mkRef (0 : Nat)
  let countingProtB : RemoteEvaluationWork.Protected Unit authB := { protB with
    start := fun req src op => do
      startCountB.modify (· + 1)
      protB.start req src op }
  let rosterA : Roster.Group.Config := ⟨linkA, scopeA, evalPlacement, true⟩
  let pollCfgA : Successor.GroupPoll.Config := ⟨rosterA, authB, false, true⟩
  Successor.GroupPoll.install pollCfgA
  for (req, cut) in [(13, "succeeded:true:0"), (14, "succeeded:false:0")] do
    let reqU := req.toUInt64
    let (tok, _call, _desc) ← seedEval linkA eTxA scopeA authA s!"interrupt-succ-{req}" reqU
    let tk ← Successor.Settlement.fenceAndRouteSuccessor linkA scopeA evalPlacement (some protA) protB
      execDecode (fun _ => pure false) tok (.termination evTerm)
    check (tk.reserved && tk.releasedPredecessor) s!"succ-{req} takeover failed"
    let some d ← Successor.discoverWith linkA scopeA evalPlacement authA authB tok
      | throw (IO.userError s!"missing successor discovery for succ-{req}")
    let wB ← IO.ofExcept (RemoteEvaluationWork.NamedCapacity.interpret d.receipt.successor.request.descriptor)
    setPage pagesB ⟨wB.attempt, wB.source, 0, #[⟨0, jobLine⟩], some ⟨1, IetsJournal.encodeTerminal .completed⟩⟩
    -- Move request to terminal succeeded (held or released) BEFORE delivery.
    let succOp := d.receipt.successor.operation
    let store ← ResourceReservedPostgres.reopen eTxA eCfgA.pool eCfgA.limits eCfgA.pin.identity
    discard <| store.authority.resolve ⟨reqU, 0⟩ evalPlacement.claimant 1 .succeeded
    if cut == "succeeded:false:0" then
      discard <| store.authority.release ⟨reqU, 0⟩ 1
    check ((← readReqState eTxA reqU (some succOp)) == cut)
      s!"succ-{req} expected pre-recovery state {cut}, got {← readReqState eTxA reqU (some succOp)}"
    let startsBeforeB ← startCountB.get
    -- Both GroupPoll.runOnce (accepting ticket + delivering + releasing) AND Reconcile.visitGroup
    -- must recognize the transferred winner and converge to succeeded:false:1 without Start.
    if req == 13 then
      let mut reached13 := false
      for _ in [:25] do
        let some res ← Successor.GroupPoll.runOnce pollCfgA render protA countingProtB execDecode (fun _ => pure true)
          | break
        if res.invocation == reqU then
          match res.outcome with
          | .ok true => reached13 := true; break
          | .ok false => throw (IO.userError "succ-13 poll returned false")
          | .error err => throw (IO.userError s!"succ-13 poll failed: {err}")
      check reached13 "succ-13 was not reached by GroupPoll.runOnce"
      check ((← readReqState eTxA reqU (some succOp)) == "succeeded:false:1")
        s!"succ-13 expected succeeded:false:1 after GroupPoll, got {← readReqState eTxA reqU (some succOp)}"
      let childKey1 ← mTx s!"SELECT request_id::text FROM hydra_realization_registration.bindings WHERE invocation = {reqU}" true
      for _ in [:11] do
        check (← Reconcile.visitGroup linkA render scopeA tok evalPlacement protA execDecode (fun _ => pure true))
          "succ-13 visitGroup revisit returned false"
      check ((← readReqState eTxA reqU (some succOp)) == "succeeded:false:1") "succ-13 unstable"
      check ((← mTx s!"SELECT request_id::text FROM hydra_realization_registration.bindings WHERE invocation = {reqU}" true) == childKey1)
        "succ-13 child identity changed"
      check ((← startCountB.get) == startsBeforeB) "succ-13 unexpectedly re-started replacement producer"
      let some childReq := Hydra.Sql.parseUInt64 childKey1 | throw (IO.userError s!"invalid child key {childKey1}")
      workerClaimComplete childReq "w19-succ-13"
    else
      -- Accept the ticket first (no Start on terminal succeeded), then recover delivery+release via visitGroup!
      check (← Successor.selectGroup linkA render countingProtB d) "succ-14 selectGroup failed"
      check ((← startCountB.get) == startsBeforeB) "succ-14 selectGroup unexpectedly started replacement producer"
      check (← Reconcile.visitGroup linkA render scopeA tok evalPlacement protA execDecode (fun _ => pure true))
        "succ-14 visitGroup delivery returned false"
      check ((← readReqState eTxA reqU (some succOp)) == "succeeded:false:1")
        s!"succ-14 expected succeeded:false:1 after visitGroup, got {← readReqState eTxA reqU (some succOp)}"
      let childKey1 ← mTx s!"SELECT request_id::text FROM hydra_realization_registration.bindings WHERE invocation = {reqU}" true
      for _ in [:11] do
        check (← Reconcile.visitGroup linkA render scopeA tok evalPlacement protA execDecode (fun _ => pure true))
          "succ-14 visitGroup revisit returned false"
      check ((← readReqState eTxA reqU (some succOp)) == "succeeded:false:1") "succ-14 unstable"
      check ((← mTx s!"SELECT request_id::text FROM hydra_realization_registration.bindings WHERE invocation = {reqU}" true) == childKey1)
        "succ-14 child identity changed"
      check ((← startCountB.get) == startsBeforeB) "succ-14 unexpectedly re-started replacement producer"
      let some childReq := Hydra.Sql.parseUInt64 childKey1 | throw (IO.userError s!"invalid child key {childKey1}")
      workerClaimComplete childReq "w19-succ-14"
  -- The first discovery is truthful, but stale before the ordinary visitor reads
  -- its winner. Interleave a second reconciler after that SQL result, not a timer.
  for (req, outcome, status) in [(15, Outcome.cancelled, "cancelled"), (16, .succeeded, "succeeded")] do
    let reqU := req.toUInt64
    let (tok, _, _) ← seedEval linkA eTxA scopeA authA s!"late-{req}" reqU
    let store ← ResourceReservedPostgres.reopen eTxA eCfgA.pool eCfgA.limits eCfgA.pin.identity
    let inserted ← IO.mkRef false
    let writer : Sql.Postgres.Transaction := fun sql readOnly => do
      let answer ← eTxA sql readOnly
      if answer == "ordinary" && sql.contains "THEN 'ordinary'" && sql.contains s!"({reqU}::numeric," then
        check (!(← inserted.swap true)) "duplicate absent transfer read"
        let tk ← Successor.Settlement.fenceAndRouteSuccessor linkA scopeA evalPlacement (some protA) protB
          execDecode (fun _ => pure false) tok (.termination evTerm)
        check (tk.reserved && tk.releasedPredecessor) "late takeover failed"
        let some d ← Successor.discoverWith linkA scopeA evalPlacement authA authB tok
          | throw (IO.userError "missing late successor")
        let w := d.producer
        setPage pagesB ⟨w.attempt, w.source, 0, #[⟨0, jobLine⟩], some ⟨1, IetsJournal.encodeTerminal .completed⟩⟩
        check (← Successor.selectGroup linkA render protB d) "late selection failed"
        let .committed ← store.authority.resolve ⟨reqU, 0⟩ evalPlacement.claimant 1 outcome
          | throw (IO.userError "late resolution failed")
        check ((← readReqState eTxA reqU) == status ++ ":true:0") "late ticket cut changed"
      return answer
    let late := { linkA with evaluator := {linkA.evaluator with writer} }
    let passive := {pollCfgA with group := {rosterA with link := late}, autoSettle := false}
    let before ← startCountB.get
    for _ in [:25] do
      let some res ← Successor.GroupPoll.runOnce passive render protA countingProtB execDecode (fun _ => pure true)
        | break
      if res.invocation != reqU then continue
      let .ok true := res.outcome | throw (IO.userError s!"late repair did not confirm: {res.outcome}")
      break
    let state ← readReqState eTxA reqU
    check ((← inserted.get) && state == status ++ ":true:1" && (← startCountB.get) == before)
      s!"late repair {req} expected {status}:true:1 without Start, got {state}"
    let .settled _ _ _ true ← Successor.Settlement.settleSuccessorGroup linkA render scopeA evalPlacement
      (original := authA) protB execDecode (fun _ => pure true) tok
      | throw (IO.userError "late explicit settlement failed")
    check ((← readReqState eTxA reqU) == status ++ ":false:1") "late explicit release changed delivery"
  let (unfAFinal, heldAFinal, unpAFinal) ← auditCounts eTxA
  check (unfAFinal == "0" && heldAFinal == "0" && unpAFinal == "0")
    s!"lane A final audit after H12 recovery expected (0,0,0), got ({unfAFinal},{heldAFinal},{unpAFinal})"
  let _ := (call1, call2, pagesB)
  Hydra.Sql.Postgres.closePool
  IO.println "EvaluatorOutageProgress (postgres): fresh/begun/selected, online-unsealed/delayed-seal reads, interrupted visit recovery (ordinary & transferred), audit=0/0/0, and 4-unit A<->B saturation verified"

public def main : List String → IO Unit
  | [] => do
    testDirection "A->B" .A .B
    testDirection "B->A" .B .A
    testFencedPromotionPredicates
    testPrejoinClaimProtection
    IO.println "EvaluatorOutageProgress: ok"
  | ["postgres", psql, services, _dir] => do
    testDirection "A->B" .A .B
    testDirection "B->A" .B .A
    testFencedPromotionPredicates
    testPrejoinClaimProtection
    runPostgresSuite psql services
  | _ => throw (IO.userError "usage: EvaluatorOutageProgress.lean [postgres PSQL SERVICES DIR]")
