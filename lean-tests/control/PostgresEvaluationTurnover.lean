import Std.Async.TCP
import HydraEvaluationLinux.ManagedIets
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraAdmissionPostgres.GrantProposalJournal
import HydraEvaluation.IetsInventoryProfile
import HydraEvaluation.JournalAuthority.Wire
import HydraEvaluation.ManagedIets.Descriptor
import HydraEvaluationSQLite.Journal
import HydraEvaluationSQLite.JournalAuthority
import HydraQueuePostgres.NamedEvaluationConsumer.Retry.Successor.Retirement
import HydraQueuePostgresLaws.NamedEvaluationConsumer
import HydraQueuePostgresLaws.NamedEvaluationConsumer.Retry
import HydraQueuePostgresLaws.NamedEvaluationConsumer.Retry.Successor
import HydraQueuePostgresLaws.NamedEvaluationConsumer.Retry.Successor.Retirement

open Hydra.Completion Hydra.Controller Hydra.Controller.DurableQueue Hydra.Evaluator RemoteEvaluationWork
open PostgresAdmission.Identity NamedEvaluationConsumer NamedEvaluationConsumer.Postgres
open Lean (Json toJson)

private abbrev Tx := Hydra.Sql.Postgres.Transaction
private def limits : Array ResourceReservation.Limit := #[⟨"cpu", 2⟩, ⟨"io", 1⟩, ⟨"memory", 2⟩]
private def pool := "evaluation turnover"
private def scopeName := "consumer"
private def scopeBytes := scopeName.toUTF8
private def token (n : UInt8) : ByteArray := ⟨Array.replicate 32 n⟩

private def check (test : Bool) (message : String) : IO Unit :=
  unless test do throw (IO.userError message)

private def readPins (source writer : Tx) (dir : System.FilePath) (seed : Bool) : IO Config := do
  let file := dir / "pins"
  if seed then
    let store ← ResourceReservedPostgres.openWith writer pool limits
    let some pin := store.authority.lineage | throw (IO.userError "missing fixture ledger identity")
    let origin ← freshOrigin
    IO.FS.writeFile file s!"{pin.identity}:{origin.evaluation}:{origin.realization}"
  let [identity, evaluation, realization] := (← IO.FS.readFile file).splitOn ":"
    | throw (IO.userError "invalid fixture pins")
  let store ← ResourceReservedPostgres.reopen writer pool limits identity
  let some pin := store.authority.lineage | throw (IO.userError "missing reopened ledger identity")
  let c : Config := ⟨pin, ⟨evaluation, realization⟩, pool, limits, #[scopeName], none, none⟩
  if seed then
    discard <| PostgresJobsetRunRegistry.openWith source
    discard <| PostgresRealizationRegistration.openWith source firstRealization lastRealization
    provisionSource source c
    provisionLedger source writer c
    provisionCaller source writer c
    provisionEnrollment source writer c
    ResourceReservedPostgres.provisionTurnoverReceipts writer c.pool c.limits c.pin.identity
  return c

private def profile : Profiles.Profile := ⟨"headless", "fixture-only", #[], some ManagedIets.profileDescriptor⟩

private def placement : EvaluationEnrollment.Placement := ⟨"eval", 3, 4, #[⟨"cpu", 2⟩, ⟨"io", 0⟩]⟩

private def emptySelections : String × Json := ("selections", .arr #[])

private def retryPermission := JoinedRetry.Eligibility.independentAttempt

private def registration (id : JournalAuthority.Id) (producer : UInt8)
    (policy : List (String × Json)) : ByteArray :=
  let inputs := profile.binding "/never-run"
  (Json.mkObj (policy ++ [
    ("producer", Json.mkObj [("profile", toJson profile.key), ("authority", toJson id.val),
      ("journalSource", toJson (inputs.data.map UInt8.toNat)), ("operation", toJson ((token producer).data.map UInt8.toNat))]),
    ("evaluationPlacement", toJson placement)])).compress.toUTF8

private def binding (id : JournalAuthority.Id) (rule : FailureRule) (producer : UInt8) : ByteArray :=
  registration id producer [FailureRule.field rule, retryPermission, emptySelections]

-- The explicit offer includes the invocation before enrollment. The fixture
-- knows the next value because this private registry has one serial writer.
private def explicitBinding (source : Tx) (id : JournalAuthority.Id) (producer : UInt8) : IO ByteArray := do
  let next ← source "SELECT CASE WHEN is_called THEN last_value + 1 ELSE last_value END
    FROM hydra_jobset_run_registry.invocations" true
  let some invocation := next.toNat? | throw (IO.userError "missing fixture invocation")
  let work ← IO.ofExcept (Descriptor.create ⟨invocation.toUInt64, 0⟩ id.val profile.key
    (profile.binding "/never-run") (token producer) true)
  let offer := (toJson placement).setObjVal! "id" (toJson placement.worker)
  let offer := offer.setObjVal! "descriptor" (toJson work.encode)
  return (Json.mkObj [FailureRule.field .abstain, retryPermission, emptySelections,
    ("placements", toJson #[offer])]).compress.toUTF8

private def outcome := IetsJournal.TerminalOutcome.commandFailed 7 "fixture failure"

private def openOriginal (source writer : Tx) (c : Config) (sqlite dir : System.FilePath)
    (id : JournalAuthority.Id) (name : String) (producer : UInt8) (seed : Bool)
    (registered : Option ByteArray := none) (seedJournal := true) : IO (GrantCall × Descriptor) := do
  let registry ← PostgresJobsetRunRegistry.recoverWith source
  let label := name.toUTF8
  if seed then
    let .accepted _ ← registry.ensure scopeBytes label label (registered.getD (binding id .abstain producer))
      | throw (IO.userError "could not register original evaluation")
  let some run ← registry.lookup scopeBytes label | throw (IO.userError "missing retained original")
  let entry := PostgresEnrollment.Entry.evaluation scopeBytes run.request run.binding run.attempt
  let #[offered] ← entry.offers c.limits | throw (IO.userError "expected exact evaluator offer")
  let old : GrantCall := ⟨⟨run.attempt.invocation, run.attempt.number⟩, offered.operation,
    ⟨offered.claimant, none, offered.descriptor⟩⟩
  let work ← IO.ofExcept (PostgresEnrollment.evaluationWork old)
  if seed then
    retain source writer c old ⟨entry, offered.id, offered.worker⟩
    let store ← ResourceReservedPostgres.reopen writer c.pool c.limits c.pin.identity
    let receipt := store.authority.lookupGrantReceipt old.key old.operation old.request
    for _ in [:6] do
      if (← receipt).isSome then break
      let .stopped ← runOnce source writer c 8 "evaluation" (fun frame => pure frame.plan) (fun _ => pure ())
        | throw (IO.userError "interrupted original evaluation admission")
    let some (.recorded (.granted 0)) ← receipt | throw (IO.userError "missing original grant")
  if seed && seedJournal then
    let journal := (← SQLiteJournal.openProtected sqlite (dir / "journal.sqlite") id).store
    let .created ← journal.begin work.attempt work.source | throw (IO.userError "could not seed original journal")
    let some bytes := IetsJournal.encodeJoined work.attempt work.source
        s!"hydra-iets-0123456789abcdef0123456789abcd{producer}.service" (IetsJournal.encodeTerminal outcome)
      | throw (IO.userError "could not encode joined failure")
    let .sealed ← journal.seal work.attempt ⟨0, bytes⟩ | throw (IO.userError "could not seal joined failure")
  return (old, work)

private def intent (old : GrantCall) : JoinedRetry.Intent := ⟨old, 0, 1, 42, token 12⟩

private def successor (i : JoinedRetry.Intent) (work : Descriptor) : IO (Descriptor × GrantCall) := do
  let (work, encoded) ← IO.ofExcept (i.successor work)
  return (work, i.call encoded)

private def approve (old : GrantCall) (work : Descriptor) (i : JoinedRetry.Intent) (evidence : Seal) : Bool :=
  decide (i.old = old ∧ evidence.call = old ∧ evidence.assignment = 0 ∧ evidence.descriptor = work) &&
    evidence.terminal.reportCount == 0 && evidence.terminal.outcome == outcome

private def denied (action : IO JoinedRetry.Result) (message : String) : IO Unit := do
  let .refused ← action | throw (IO.userError message)

private def unavailable (action : IO JoinedRetry.Result) (message : String) : IO Unit := do
  let .error _ ← action.toBaseIO | throw (IO.userError message)

private def held (store : ResourceReservation.Store) (old next : GrantCall) : IO Unit := do
  check ((← store.authority.authority old.key) == .pending (some 0) &&
    (← store.authority.held).contains (old.key, 0) &&
    (← store.authority.lookupGrantReceipt next.key next.operation next.request).isNone)
    "losing comparison changed the original pending charge or created a receipt"

private def vectorAt (writer : Tx) (call : GrantCall) : IO String :=
  writer s!"SELECT concat(held, ':', charges) FROM hydra_resource_reserved.slot_grants
      WHERE (request_id, generation, operation) = ({call.key.request}, {call.key.generation}, {call.operation})" true

private def transferred (writer : Tx) (store : ResourceReservation.Store) (old next : GrantCall) : IO Unit := do
  check ((← store.authority.authority old.key) == .pending (some 1) &&
    (← store.authority.held).contains (old.key, 1) && !(← store.authority.held).contains (old.key, 0) &&
    (← store.authority.lookupGrantReceipt old.key old.operation old.request) == some (.recorded (.granted 0)) &&
    (← store.authority.lookupGrantReceipt next.key next.operation next.request) == some (.recorded (.granted 1)))
    "missing exact original or successor receipt"
  check ((← vectorAt writer old) == "f:{2,0,NULL}" && (← vectorAt writer next) == "t:{2,0,NULL}")
    "turnover changed omitted or explicit zero charges"

private def won (writer : Tx) (store : ResourceReservation.Store) (old next : GrantCall) : IO Unit := do
  transferred writer store old next
  let capacity ← store.capacity
  check (capacity.all (fun load => load.held == load.limit)) "saturated pool lost charged units"

private def dispatch (source writer : Tx) (c : Config) {id : JournalAuthority.Id} (route : Protected Unit id)
    (old : GrantCall) (work : Descriptor) (i : JoinedRetry.Intent) : IO JoinedRetry.Result :=
  Retry.run source writer c route IetsInventoryProfile.executionDecoder (·.quiescent false) i (approve old work)

-- Keep the genuine joined occurrence but substitute an impossible command
-- failure. A permissive retry instruction must not strand a cold reader.
private def zeroExit : ExecutionDecoder := fun binding attempt source => do
  let ⟨event, decoder⟩ ← IetsInventoryProfile.executionDecoder binding attempt source
  return ⟨event, { decoder with terminal := fun a src n bytes => do
    let observed ← decoder.terminal a src n bytes
    return { observed with outcome := .commandFailed 0 "fixture failure" } }⟩

private def checkRollback (source writer : Tx) (c : Config) {id : JournalAuthority.Id}
    (route : Protected Unit id) (old : GrantCall) (work : Descriptor) (i : JoinedRetry.Intent)
    (next : GrantCall) (store : ResourceReservation.Store) (table : String) : IO Unit := do
  let capacity ← store.capacity
  discard <| writer s!"CREATE FUNCTION public.skip_successor() RETURNS trigger LANGUAGE plpgsql AS $$
    BEGIN IF NEW.operation = {next.operation} THEN RETURN NULL; END IF; RETURN NEW; END $$;
    CREATE TRIGGER skip_successor BEFORE INSERT ON hydra_resource_reserved.{table}
    FOR EACH ROW EXECUTE FUNCTION public.skip_successor()" false
  try
    unavailable (dispatch source writer c route old work i) s!"suppressed {table} write did not abort turnover"
    check ((← ResourceReservedPostgres.readTurnoverReceipt writer c.pool c.limits c.pin.identity
      old i.assignment next).isNone) "rollback left a turnover receipt"
    held store old next
    check ((← store.capacity) == capacity) "rollback lost charged units"
  finally
    discard <| writer s!"DROP TRIGGER skip_successor ON hydra_resource_reserved.{table};
      DROP FUNCTION public.skip_successor()" false

private def checkRival (source writer : Tx) (c : Config) {id : JournalAuthority.Id}
    (route : Protected Unit id) (old : GrantCall) (work : Descriptor) (i : JoinedRetry.Intent)
    (target : Descriptor) (next : GrantCall) (store : ResourceReservation.Store) : IO Unit := do
  let journal ← PostgresGrantProposalJournal.openWith writer "another caller"
  let opaqueCall : GrantCall := ⟨next.key, next.operation, ⟨next.request.claimant, none, "opaque"⟩⟩
  let present ← IO.mkRef false
  let racing : Tx := fun sql ro => do
    if sql.contains "DO $turnover$" then
      let .pending ← journal.prepare opaqueCall | throw (IO.userError "missing opaque competing preparation")
      present.set true
    writer sql ro
  denied (dispatch source racing c route old work i) "raced opaque proposal did not prevent transfer"
  check (← present.get) "competing proposal missed the comparison window"
  denied (dispatch source writer c route old work i) "opaque same-operation proposal did not prevent transfer"
  held store old next
  -- A different namespace can retain a Lean-valid descriptor whose profile
  -- text cannot be projected by PostgreSQL JSON operators.
  let nulWork ← IO.ofExcept (Descriptor.create target.attempt id.val target.profile ⟨#[97, 0, 98]⟩
    target.operation true)
  let body ← IO.ofExcept (ResourceReservation.Binding.encode ⟨nulWork.encode, #[]⟩)
  let rival : GrantCall := ⟨⟨100, 0⟩, 43, ⟨20, none, body⟩⟩
  let .pending ← journal.prepare rival | throw (IO.userError "missing competing NUL descriptor")
  let chosen := { i with nextOperation := 47 }
  let (_, unoccupied) ← successor chosen work
  denied (dispatch source writer c route old work chosen) "competing NUL descriptor did not protect its journal identity"
  held store old unoccupied

private def scenarios (source writer : Tx) (c : Config) (sqlite dir : System.FilePath)
    {id : JournalAuthority.Id} (route : Protected Unit id) : IO Unit := do
  let store ← ResourceReservedPostgres.reopen writer c.pool c.limits c.pin.identity
  let other : Key := ⟨999, 0⟩
  let demand ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"other work", #[⟨"io", 1⟩, ⟨"memory", 2⟩]⟩)
  store.authority.reserve other
  let .grant (.recorded (.granted 0)) ← store.authority.grant other 3 ⟨20, none, demand⟩
    | throw (IO.userError "could not saturate independent resources")
  let (old, work) ← openOriginal source writer c sqlite dir id "controls" 11 true
  let i := intent old
  let (target, next) ← successor i work
  let capacity ← store.capacity
  check (capacity.all fun load => load.held == load.limit) "fixture is not saturated"
  denied (Retry.run source writer c route IetsInventoryProfile.executionDecoder (fun _ => pure false) i
    (approve old work)) "unconfirmed join permitted transfer"
  denied (Retry.run source writer c route IetsInventoryProfile.executionDecoder (·.quiescent false) i
    (fun _ _ => false)) "abstention supplied its own retry permission"
  held store old next
  checkRollback source writer c route old work i next store "slot_grants"
  checkRollback source writer c route old work i next store "turnover_receipts"
  checkRival source writer c route old work i target next store

  let otherIntent : JoinedRetry.Intent := { i with nextOperation := 44, nextAttempt := 2, nextToken := token 13 }
  let (_, otherNext) ← successor otherIntent work
  let raced ← IO.mkRef false
  let late : Tx := fun sql ro => do
    if sql.contains "DO $turnover$" then
      let .transferred 1 ← dispatch source writer c route old work otherIntent
        | throw (IO.userError "the competing comparison did not win")
      let answer ← writer sql ro
      check (answer == "false") "losing comparison reported a transfer"
      raced.set true
      throw (IO.userError "lost the losing comparison reply")
    writer sql ro
  -- Both contenders inspect the same predecessor before either transfers.
  let losingIntent := { i with nextOperation := 45, nextAttempt := 3, nextToken := token 14 }
  unavailable (dispatch source late c route old work losingIntent) "did not hide the losing reply"
  check (← raced.get) "competing transfer did not reach the conditional comparison"
  denied (dispatch source writer c route old work losingIntent) "a losing reply replay created a new receipt"
  won writer store old otherNext
  let .stale ← store.authority.resolve old.key old.request.claimant 0 .failed
    | throw (IO.userError "old resolution superseded the new assignment")
  check (← store.authority.release old.key 1) "fixture could not release its winning test grant"

  let (obsolete, obsoleteWork) ← openOriginal source writer c sqlite dir id "cancelled predecessor" 22 true
  let lateIntent := { intent obsolete with nextOperation := 49, nextToken := token 19 }
  let (_, lateNext) ← successor lateIntent obsoleteWork
  let cancelled ← IO.mkRef false
  let cancel : Tx := fun sql ro => do
    if sql.contains "DO $turnover$" then
      let .committed ← store.authority.resolve obsolete.key obsolete.request.claimant 0 .cancelled
        | throw (IO.userError "competing cancellation did not commit")
      cancelled.set true
    writer sql ro
  denied (dispatch source cancel c route obsolete obsoleteWork lateIntent) "cancelled original transferred"
  check ((← cancelled.get) && (← store.authority.authority obsolete.key) == .terminal 0 .cancelled &&
    (← store.authority.lookupGrantReceipt lateNext.key lateNext.operation lateNext.request).isNone &&
    (← store.authority.held).contains (obsolete.key, 0)) "losing comparison released the cancelled hold"
  check (← store.authority.release obsolete.key 0) "could not release the cancelled fixture occurrence"

private def checkEligibility (source writer : Tx) (c : Config) (sqlite dir : System.FilePath)
    {id : JournalAuthority.Id} (route : Protected Unit id) : IO Unit := do
  let store ← ResourceReservedPostgres.reopen writer c.pool c.limits c.pin.identity
  let abstain := FailureRule.field .abstain
  let child := ("selections", toJson #[Json.mkObj [("name", toJson ["job"]), ("output", toJson "out")]])
  let negatives := [
    ("missing permission", 45, [abstain, emptySelections], "missing or invalid"),
    ("unknown permission", 50, [abstain, emptySelections, ("evaluationRetry", .str "other")], "does not permit"),
    ("malformed permission", 51, [abstain, emptySelections, ("evaluationRetry", .null)], "missing or invalid"),
    ("missing selections", 46, [abstain, retryPermission], "requires explicit retained"),
    ("nonempty selections", 47, [abstain, retryPermission, child], "has materialization selections"),
    ("malformed selections", 48, [abstain, retryPermission, ("selections", .null)], "array"),
    ("missing failure policy", 49, [retryPermission, emptySelections], "does not authorize abstention")]
  for (name, producer, fields, reason) in negatives do
    let (old, work) ← openOriginal source writer c sqlite dir id name producer true
      (some (registration id producer fields))
    let i := { intent old with nextOperation := 53, nextToken := token 58 }
    let (_, next) ← successor i work
    let .error cause ← (dispatch source writer c route old work i).toBaseIO
      | throw (IO.userError s!"{name} permitted retry")
    check (cause.toString.contains reason) s!"{name} failed at another boundary: {cause}"
    held store old next
    check (← store.authority.release old.key 0) s!"could not release fixture for {name}"
  let explicit ← explicitBinding source id 55
  let (old, work) ← openOriginal source writer c sqlite dir id "explicit placement" 55 true (some explicit)
  let i := { intent old with nextOperation := 57, nextToken := token 59 }
  let (_, next) ← successor i work
  let .transferred 1 ← dispatch source writer c route old work i
    | throw (IO.userError "explicit placement with retained permission did not transfer")
  won writer store old next
  check (← store.authority.release old.key 1) "could not release explicit-placement fixture"

private def startAt {id : JournalAuthority.Id} (journal : SQLiteJournal.Protected id)
    (target : Descriptor) (starts : IO.Ref (Array Profiles.Admission))
    (request : Profiles.Request) (profile operation : ByteArray) :
    IO (Except Unit (JournalAuthority.Receipt id Profiles.Admission)) := do
  check (request.attempt == target.attempt && request.profile == target.profile &&
    profile == target.profileBinding.toUTF8 && operation == target.operation) "crossed successor Start"
  let answer ← match ← journal.store.begin request.attempt target.source with
    | .created => pure Profiles.Admission.admitted
    | .replayed => pure Profiles.Admission.existing
    | .conflict => throw (IO.userError "fixture successor Start conflict")
  starts.modify (·.push answer)
  return .ok (← IO.ofExcept (JournalAuthority.Wire.checked id id.val answer))

private abbrev Retirement := Retry.Successor.Retirement.Result

private def refusedRetirement (effect : IO Retirement) (message : String) : IO Unit := do
  let .refused ← effect | throw (IO.userError message)

private inductive RetirementRace where
  | fenceFirst
  | beginFirst
  | completionFirst
  deriving BEq

private def checkRetirement (source writer : Tx) (c : Config) (sqlite dir : System.FilePath)
    {id : JournalAuthority.Id} (route : Protected Unit id) (race : RetirementRace) : IO Unit := do
  let (label, producer, operation, successorToken) : String × UInt8 × UInt64 × UInt8 := match race with
    | .fenceFirst => ("fence wins", 72, 61, 71)
    | .beginFirst => ("begin wins", 73, 62, 74)
    | .completionFirst => ("completion wins", 75, 63, 76)
  let (old, work) ← openOriginal source writer c sqlite dir id label producer true
  let i := { intent old with nextOperation := operation, nextToken := token successorToken }
  let (target, next) ← successor i work
  let .transferred 1 ← dispatch source writer c route old work i
    | throw (IO.userError s!"missing successor for {label}")
  let store ← ResourceReservedPostgres.reopen writer c.pool c.limits c.pin.identity
  let db := dir / "journal.sqlite"
  let journal ← SQLiteJournal.openProtected sqlite db id
  let starts ← IO.mkRef #[]
  let endpoint := {route with
    start := startAt journal target starts
    prelaunch := fun request => do
      let reply ← Prelaunch.apply journal.prelaunch request
      return .ok (← IO.ofExcept (JournalAuthority.Wire.checked id id.val reply)) }
  let cancel := fun (tx : Tx) (targetRoute : Protected Unit id) quiescent permit stamp =>
    let routes := #[Endpoint.bound targetRoute]
    Retry.Successor.Retirement.cancel source tx c routes IetsInventoryProfile.executionDecoder
      quiescent permit i ⟨next, stamp⟩
  let permit := fun call stamp => pure (call == next && stamp == 1)
  let quiet := fun _ => pure false
  let refuse := { endpoint with prelaunch := fun _ => throw (IO.userError "unauthorized fence reached journal") }
  refusedRetirement (cancel writer refuse quiet (fun _ _ => pure false) 1) "operator cancellation was not checked"
  refusedRetirement (cancel writer refuse quiet permit 0) "wrong successor stamp reached cancellation"
  won writer store old next
  if race == .fenceFirst then
    let lostFence := { endpoint with prelaunch := fun requested => do
      let .ok reply ← endpoint.prelaunch requested | throw (IO.userError "fixture prelaunch failed")
      let .created := reply.value | throw (IO.userError "missing initial fence")
      return .error () }
    -- Keep an actual Start observation paused after its last successful
    -- dispatch read while the exact fence commits and its reply is lost.
    let checks ← IO.mkRef (0 : Nat)
    let cut : Tx := fun sql ro => do
      let answer ← writer sql ro
      if sql.contains "SELECT concat(g.operation, ':', g.claimant" then
        check (answer != "none") "fixture read no dispatch before cut"
        checks.modify (· + 1)
        if (← checks.get) == 2 then
          refusedRetirement (cancel writer lostFence quiet permit 1) "lost fence response authorized release"
          won writer store old next
          let .retired .fenced ⟨.committed, _⟩ true ← cancel writer endpoint quiet permit 1
            | throw (IO.userError "durable fence replay did not cancel and release")
      return answer
    let routes := #[Endpoint.bound endpoint]
    check (← Retry.Successor.visit source cut c routes IetsInventoryProfile.executionDecoder quiet i ⟨next, 1⟩)
      "delayed successor visit did not consume its observed dispatch"
    check ((← checks.get) == 2 && (← starts.get) == #[.existing]) "fenced delayed Begin created a producer"
  else
    let routes := #[Endpoint.bound endpoint]
    check (← Retry.Successor.visit source writer c routes IetsInventoryProfile.executionDecoder quiet i ⟨next, 1⟩)
      "begin-first successor did not start"
    refusedRetirement (cancel writer endpoint quiet permit 1) "begun unjoined successor released"
    won writer store old next
    let some joined := IetsJournal.encodeJoined target.attempt target.source
      "hydra-iets-fedcba9876543210fedcba9876543210.service" (IetsJournal.encodeTerminal .completed)
      | throw (IO.userError "missing fixture joined bytes")
    let .sealed ← journal.store.seal target.attempt ⟨0, joined⟩ | throw (IO.userError "missing fixture terminal")
    refusedRetirement (cancel writer endpoint quiet permit 1) "joined marker alone released the successor"
    won writer store old next
    let observeUnit := fun unit (evidence : Seal) => pure (evidence.call == next && evidence.assignment == 1 &&
      evidence.descriptor == target && evidence.terminal.reportCount == 0 &&
      evidence.terminal.outcome == .completed && evidence.joined.any (·.unit == unit))
    refusedRetirement (cancel writer endpoint (observeUnit "another-joined-unit") permit 1)
      "quiescence for a different joined unit released the successor"
    won writer store old next
    let observed := observeUnit "hydra-iets-fedcba9876543210fedcba9876543210.service"
    let intercepted ← IO.mkRef false
    let resolution := "SELECT hydra_resource_reserved.resolve_recoverable_request"
    let competing : Tx := fun sql ro => do
      if sql.contains resolution && race == .completionFirst then
        let .committed ← store.authority.resolve next.key next.request.claimant 1 .succeeded
          | throw (IO.userError "competing success did not decide the request")
        intercepted.set true
      let reply ← writer sql ro
      if sql.contains resolution && race == .beginFirst && reply == "committed" then
        intercepted.set true
        throw (IO.userError "lost exact committed cancellation reply")
      return reply
    if race == .completionFirst then
      let .denied .conflict ← cancel competing endpoint observed permit 1
        | throw (IO.userError "retirement overwrote a concurrent lawful decision")
      check ((← intercepted.get) && (← store.authority.authority next.key) == .terminal 1 .succeeded &&
        (← store.authority.held).contains (next.key, 1)) "conflicting cancellation changed settlement"
      let .ok (.settled _ .alreadyCommitted true) ← NamedCapacity.settleSupersededWithPolicy
        IetsInventoryProfile.executionDecoder store (.bound endpoint) next 1 observed false none
        | throw (IO.userError "could not settle the lawful completion")
    else
      let .error _ ← (cancel competing endpoint observed permit 1).toBaseIO
        | throw (IO.userError "cancellation reply was not lost")
      check ((← intercepted.get) && (← store.authority.dispatch next.key).isNone &&
        (← store.authority.held).contains (next.key, 1)) "lost cancellation prematurely released successor"
      let .retired .joined ⟨.alreadyCommitted, _⟩ true ← cancel writer endpoint observed permit 1
        | throw (IO.userError "could not finish cancellation after dispatch disappeared")
    check ((← starts.get) == #[.admitted]) "running successor was admitted twice"
  let outcome := if race == .completionFirst then Outcome.succeeded else .cancelled
  check ((← store.authority.authority next.key) == .terminal 1 outcome) "retirement lost the exact decision"
  check (!(← store.authority.held).contains (next.key, 1)) "retirement left successor held"

private def fixture (source writer : Tx) (sqlite dir : System.FilePath) (seed : Bool) : IO Unit := do
  IO.FS.createDirAll dir
  let c ← readPins source writer dir seed
  let db := dir / "journal.sqlite"
  let id ← if seed then JournalAuthority.SQLite.provision sqlite db else
    IO.ofExcept (JournalAuthority.parse (← IO.FS.readFile (dir / "journal-pin")))
  if seed then IO.FS.writeFile (dir / "journal-pin") id.val
  let route : Protected Unit id := {
    reader := ← SQLiteJournal.openReader sqlite db id
    start := fun _ _ _ => throw (IO.userError "retry reached Start")
    claimant := 4
    prelaunch := fun _ => throw (IO.userError "retry reached prelaunch") }
  if seed then
    NamedEvaluationConsumer.Postgres.provision source writer c #[.bound route]
    scenarios source writer c sqlite dir route
    checkEligibility source writer c sqlite dir route
    checkRetirement source writer c sqlite dir route .fenceFirst
    checkRetirement source writer c sqlite dir route .beginFirst
    checkRetirement source writer c sqlite dir route .completionFirst
  let (old, work) ← openOriginal source writer c sqlite dir id "lost committed reply" 33 seed
  let i := { intent old with nextOperation := 51, nextToken := token 21 }
  let (target, next) ← successor i work
  let store ← ResourceReservedPostgres.reopen writer c.pool c.limits c.pin.identity
  if seed then
    let attempted ← IO.mkRef false
    let watching : Tx := fun sql ro => do
      if sql.contains "DO $turnover$" then attempted.set true
      writer sql ro
    let invalid := Retry.run source watching c route zeroExit (·.quiescent false) i
      (fun _ report => report.terminal.outcome == .commandFailed 0 "fixture failure")
    let .error cause ← invalid.toBaseIO | throw (IO.userError "zero exit accepted as a recoverable command failure")
    check (cause.toString == "invalid process exit code") s!"unexpected zero-exit refusal {cause}"
    check (!(← attempted.get)) "invalid failure reached turnover"
    held store old next
    let lost ← IO.mkRef false
    let dropReply : Tx := fun sql ro => do
      let answer ← writer sql ro
      if sql.contains "DO $turnover$" && answer == "true" then
        lost.set true
        throw (IO.userError "lost a committed transfer reply")
      return answer
    unavailable (dispatch source dropReply c route old work i) "did not hide the committed transfer reply"
    check (← lost.get) "transfer did not commit before the cut"
  won writer store old next
  unless seed do
    let blocked := route.reader.checkPages fun _ =>
      throw (IO.userError "replay visited the original evaluator journal")
    let offline := {route with reader := blocked}
    let replay := Retry.run source writer c offline IetsInventoryProfile.executionDecoder
      (fun _ => throw (IO.userError "replay read physical quiescence")) i (fun _ _ => false)
    let .recorded 1 ← replay | throw (IO.userError "cold retry did not recover the original successor receipt")
    let checkHistory := do
      let some fact ← Retry.recover source writer c i | throw (IO.userError "missing typed historical transfer")
      let report := fact.failure.failure.val
      check (fact.successor == next && report.descriptor == work && report.terminal.reportCount == 0 &&
        report.terminal.outcome == outcome && fact.join.unit == "hydra-iets-0123456789abcdef0123456789abcd33.service")
        "cold transfer lost the original joined occurrence"
    checkHistory
    let starts ← IO.mkRef (#[] : Array Profiles.Admission)
    let journal ← SQLiteJournal.openProtected sqlite db id
    let endpoint : Protected Unit id := {route with start := startAt journal target starts}
    let routes := #[Endpoint.bound endpoint]
    let roster := PostgresAdmission.Identity.scope source writer c
    let tx := PostgresAdmission.Enrollment.ledger (PostgresAdmission.Identity.ledger writer roster) roster
    let cursor ← HeldRound.Postgres.Cursor.openSource tx ⟨role routes, c.pin, c.pool, c.limits, .ordinary⟩ 8
    let marker ← cursor.observe
    let (rows, _) ← cursor.read marker.after
    let some row := rows.find? (·.call.key == next.key) | throw (IO.userError "missing successor held page row")
    check (row.call == next && row.assignment == 1) "held page did not recover exact successor"
    let visit := Retry.Successor.visit source writer c routes IetsInventoryProfile.executionDecoder (·.quiescent false)
    check (!(← visit i { row with assignment := 0 })) "crossed assignment visited"
    let other := { i with nextToken := token 77 }
    let (_, crossed) ← successor other work
    check (!(← visit i { row with call := crossed })) "crossed token visited"
    check (!(← visit other row)) "unrecorded retry intent visited"
    let otherDb := dir / "other.sqlite"
    let otherId ← JournalAuthority.SQLite.provision sqlite otherDb
    let wrong : Protected Unit otherId := {
      reader := ← SQLiteJournal.openReader sqlite otherDb otherId
      claimant := endpoint.claimant
      start := fun _ _ _ => throw (IO.userError "crossed journal reached Start")
      prelaunch := fun _ => throw (IO.userError "crossed journal reached prelaunch") }
    let reject := fun alternatives => Retry.Successor.visit source writer c alternatives IetsInventoryProfile.executionDecoder
      (·.quiescent false) i ⟨row.call, row.assignment⟩
    check (!(← reject #[.bound wrong])) "crossed authority visited"
    check (!(← reject #[.bound { endpoint with claimant := endpoint.claimant + 1 }])) "crossed claimant visited"
    check (!(← reject (routes ++ routes))) "ambiguous authority visited"
    check ((← starts.get).isEmpty) "crossed successor reached Start"
    let rewrite := fun (bytes : ByteArray) => do
      discard <| source s!"UPDATE hydra_jobset_run_registry.runs SET binding =
        decode('{Hydra.Sql.encodeBlob bytes}', 'hex') WHERE invocation = {old.key.request}" false
    for changed in [binding id .oneShot 33, registration id 33 [FailureRule.field .abstain, emptySelections]] do
      rewrite changed
      try unavailable replay "historical replay accepted changed policy or permission on the same offer"
      finally rewrite (binding id .abstain 33)

    -- Retain the exact ordinary grant rows while removing only provenance.
    let address := s!"({next.key.request}, {next.key.generation}, {next.operation})"
    let key := s!"(request_id, generation, operation) = {address}"
    let table := "hydra_resource_reserved.turnover_receipts"
    let remove := s!"DELETE FROM {table} WHERE {key}"
    for mutation in [s!"UPDATE {table} SET evidence = evidence WHERE {key}", remove, s!"TRUNCATE {table}"] do
      let .error _ ← (writer mutation false).toBaseIO | throw (IO.userError "mutable turnover receipt")
    let some raw ← ResourceReservedPostgres.readTurnoverReceipt writer c.pool c.limits c.pin.identity
        old i.assignment next | throw (IO.userError "missing fixture transfer bytes")
    let write := fun (bytes : ByteArray) => do
      discard <| writer s!"UPDATE {table} SET evidence = decode('{Hydra.Sql.encodeBlob bytes}', 'hex') WHERE {key}" false
    let some text := String.fromUTF8? raw | throw (IO.userError "invalid receipt bytes")
    let receipt ← IO.ofExcept (Json.parse text)
    let some crossed := IetsJournal.encodeJoined ⟨work.attempt.invocation, i.nextAttempt⟩ work.source
        "hydra-iets-0123456789abcdef0123456789abcd33.service" (IetsJournal.encodeTerminal outcome)
      | throw (IO.userError "cannot encode crossed evaluator join")
    let fields ← IO.ofExcept receipt.getObj?
    discard <| writer s!"ALTER TABLE {table} DISABLE TRIGGER retain_turnover" false
    try
      write (Json.obj (fields.insert "joined" (toJson (Hydra.Sql.encodeBlob crossed)))).compress.toUTF8
      try unavailable replay "turnover replay accepted a crossed occurrence"
      finally write raw
      discard <| writer remove false
      try
        won writer store old next
        denied replay "bare exact successor grant replayed as atomic turnover"
        check (!(← visit i row) && (← starts.get).isEmpty) "bare exact successor grant reached Start"
      finally
        discard <| writer s!"INSERT INTO {table} (request_id, generation, operation, predecessor, evidence)
          VALUES ({next.key.request}, {next.key.generation}, {next.operation}, {old.operation},
            decode('{Hydra.Sql.encodeBlob raw}', 'hex'))" false
    finally
      discard <| writer s!"ALTER TABLE {table} ENABLE TRIGGER retain_turnover" false
    check (← visit i row) "exact successor did not reach the consumer"
    -- Reopen the same SQLite journal at the listener before submitting Start again.
    let reopened := { endpoint with reader := ← SQLiteJournal.openReader sqlite db id }
    let replayRoutes := #[Endpoint.bound reopened]
    let resumed := Retry.Successor.visit source writer c replayRoutes IetsInventoryProfile.executionDecoder
      (·.quiescent false) i ⟨row.call, row.assignment⟩
    check (← resumed) "exact successor Start did not replay"
    check ((← starts.get) == #[.admitted, .existing]) "successor Start created more than one producer"
    let some bytes := IetsJournal.encodeJoined target.attempt target.source
      "hydra-iets-fedcba9876543210fedcba9876543210.service" (IetsJournal.encodeTerminal outcome)
      | throw (IO.userError "could not encode joined successor failure")
    let .sealed ← journal.store.seal target.attempt ⟨0, bytes⟩ | throw (IO.userError "could not seal successor failure")
    check (← resumed) "failed successor was not observed"
    won writer store old next
    check ((← starts.get).size == 2) "sealed successor reached Start"
    check (← store.authority.release old.key 1) "could not release recovered successor"
    check (!(← store.authority.held).contains (old.key, 1)) "successor remains held"
    checkHistory
    let forbidden := reopened.reader.checkPages (fun _ =>
      throw (IO.userError "released successor reached the journal"))
    let stale := #[Endpoint.bound { reopened with reader := forbidden }]
    check (!(← reject stale) && (← starts.get).size == 2) "released successor reached the consumer"
    let .recorded 1 ← replay | throw (IO.userError "release erased historical transfer")

private def postImage (tx : Tx) (atomic : Bool) : IO String := do
  let pool := "turnover provenance comparison"
  let limits : Array ResourceReservation.Limit := #[⟨"cpu", 2⟩]
  let store ← ResourceReservedPostgres.openWith tx pool limits
  let some pin := store.authority.lineage | throw (IO.userError "missing independent comparison lineage")
  let first ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"predecessor", #[⟨"cpu", 1⟩]⟩)
  let second ← IO.ofExcept (ResourceReservation.Binding.encode ⟨"successor", #[⟨"cpu", 1⟩]⟩)
  let old : GrantCall := ⟨⟨91, 0⟩, 41, ⟨17, none, first⟩⟩
  let next : GrantCall := ⟨old.key, 42, ⟨17, some 0, second⟩⟩
  let read := ResourceReservedPostgres.readTurnoverReceipt tx pool limits pin.identity old 0
  let provision := ResourceReservedPostgres.provisionTurnoverReceipts tx pool limits pin.identity
  let grant := fun (call : GrantCall) => store.authority.grant call.key call.operation call.request
  store.authority.reserve old.key
  let .grant (.recorded (.granted 0)) ← grant old | throw (IO.userError "missing comparison predecessor")
  if atomic then
    provision
    check (← ResourceReservedPostgres.turnoverWhen tx pool limits pin.identity old 0 next
      ⟨"", "TRUE"⟩ "atomic".toUTF8) "comparison turnover failed"
    check ((← read next) == some "atomic".toUTF8) "comparison turnover lost its citation"
    let crossed := { next with request := { next.request with descriptor := old.request.descriptor } }
    check ((← read crossed).isNone) "different successor descriptor matched a transfer"
    let crossed := { old with request := { old.request with descriptor := next.request.descriptor } }
    check ((← ResourceReservedPostgres.readTurnoverReceipt tx pool limits pin.identity crossed 0 next).isNone)
      "different predecessor descriptor matched a transfer"
  else
    let .grant (.recorded (.granted 1)) ← grant next | throw (IO.userError "missing ordinary comparison grant")
    check ((← store.authority.held).size == 2) "comparison did not hold two independent charges"
    check (← store.authority.release old.key 0) "ordinary release failed"
    let .error _ ← (read next).toBaseIO | throw (IO.userError "unprovisioned receipt history served a reply")
    provision
    check ((← read next).isNone) "receipt provisioning backfilled an ordinary grant and release"
  tx "SELECT row_to_json(r) FROM hydra_resource_reserved.recoverable_requests r;
      SELECT row_to_json(g) FROM hydra_resource_reserved.recoverable_grants g ORDER BY operation;
      SELECT row_to_json(s) FROM hydra_resource_reserved.slot_grants s ORDER BY operation" true

private def comparePostImages (psql atomic spare : String) : IO Unit := do
  let a ← postImage (Postgres.transactionOn {cmd := psql, args := #["-d", atomic]}) true
  let b ← postImage (Postgres.transactionOn {cmd := psql, args := #["-d", spare]}) false
  check (a == b && (a.splitOn "\n").length == 5) "atomic and ordinary paths did not have identical grant rows"

private def script (dir : System.FilePath) (bash chmod name body : String) : IO System.FilePath := do
  let path := dir / name
  IO.FS.writeFile path s!"#!{bash}\n{body}"
  discard <| IO.Process.run {cmd := chmod, args := #["0755", path.toString]}
  return path

private def cliManager := r#"
set -eu
while [[ $1 != -- ]]; do shift; done
shift
if [[ $2 == --capture-managed-iets ]]; then
  if [[ -n ${HYDRA_RETRY_TEST_CAPTURE:-} ]]; then
    "$HYDRA_RETRY_TEST_CAPTURE" "$3" >/dev/null 2>&1 &
  else
    "$@" >/dev/null 2>&1 &
  fi
else
  "$@"
fi
"#

private def availableAddress : IO UInt16 := do
  let listener ← Std.Async.TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, 0⟩)
    return (← listener.getSockName).port
  finally listener.close

private inductive CliMode where
  | scripted (bash chmod : String)
  | stock (runner executable input probe : System.FilePath)

private def stockRetry (dir probe : System.FilePath) (writer : Tx) (store : ResourceReservation.Store)
    (reader : Journal.Reader ByteArray ByteArray ByteArray) (old next : GrantCall) (target : Descriptor)
    (first : ManagedIets.JoinReceipt.Claim) (retry visit cancel : IO IO.Process.Output) : IO Unit := do
  let accept := fun (call : IO IO.Process.Output) expected => do
    let result ← call
    check (result.exitCode == 0 && result.stdout.trimAscii.toString == expected)
      s!"expected {expected}: {result.stdout} {result.stderr}"
  let refuse := do
    let result ← cancel
    check (result.exitCode != 0 && result.stderr.contains "evaluator successor cancellation refused")
      s!"unexpected cancellation result: {result.stdout} {result.stderr}"
    transferred writer store old next
  let page := fun attempt source => do
    let .page p ← reader.readPage attempt 0 1 | throw (IO.userError "missing stock evaluation")
    check (p.attempt == attempt && p.source == source && p.reports.isEmpty) "changed stock evaluation"
    return p.terminal
  let sealedFailure : ManagedIets.JoinReceipt.Claim → IO ByteArray := fun claim => do
    let deadline := (← IO.monoMsNow) + 30000
    repeat
      if let some marker ← page claim.attempt claim.source then
        let observed ← IO.ofExcept (IetsJournal.decodeObservedTerminal claim.attempt claim.source marker.outcome)
        let .commandFailed 2 diagnostic := observed.outcome | throw (IO.userError "lost Iets failure")
        check (marker.reportCount == 0 && diagnostic.contains "--invalid-hydra-test-option" &&
          (observed.joined.map (·.unit)) == some claim.unit && (← claim.confirmed dir))
          "unconfirmed stock Iets failure or join"
        return marker.outcome
      check ((← IO.monoMsNow) < deadline) "timed out waiting for managed join"
      IO.sleep 50
  let observe := fun phase (attempt : Journal.Attempt) (source : ByteArray) => do
    let unit ← IO.Process.run {cmd := probe.toString, args := #[phase, (toJson attempt.invocation).compress,
      (toJson attempt.number).compress, (toJson (source.data.map UInt8.toNat)).compress]}
    return unit.trimAscii.toString
  check (first.exitCode == 2 && first.reportCount == 0 &&
    (← observe "first" first.attempt first.source) == first.unit) "unexpected predecessor command"
  let original ← sealedFailure first
  held store old next
  check ((← vectorAt writer old) == "t:{2,0,NULL}") "wrong predecessor charge"
  accept retry "transferred 1"
  transferred writer store old next
  IO.FS.writeFile (dir / "detach") "ready"
  let release := IO.FS.writeFile (dir / "allow-exit") "ready"
  let successor ← try
    accept visit "visited"
    let inspect := do
      let unit ← observe "held" target.attempt target.source
      let claim := {first with attempt := target.attempt, source := target.source, unit}
      check (unit != first.unit && !(← (← IO.ofExcept (claim.path dir)).pathExists) &&
        (← page target.attempt target.source).isNone) "child exit supplied a join or terminal"
      return claim
    let claim ← inspect
    refuse
    check ((← inspect).unit == claim.unit) "occupied command unit changed"
    pure claim
  finally release
  check ((← observe "empty" target.attempt target.source) == successor.unit) "wrong empty cgroup"
  let failed ← sealedFailure successor
  let path ← IO.ofExcept (successor.path dir)
  let saved := dir / "withheld"
  IO.FS.rename path saved
  try refuse finally IO.FS.rename saved path
  check ((← sealedFailure successor) == failed) "refusal changed successor outcome"
  accept cancel "cancelled and released"
  check ((← store.authority.authority next.key) == .terminal 1 .cancelled &&
    (← store.authority.held).isEmpty && (← vectorAt writer next) == "f:{2,0,NULL}" &&
    (← vectorAt writer old) == "f:{2,0,NULL}") "wrong release after joined cancellation"
  accept retry "recorded 1"
  check ((← sealedFailure successor) == failed && (← sealedFailure first) == original &&
    (← observe "empty" target.attempt target.source) == successor.unit)
    "cancellation or replay changed a retained command failure"
  IO.println "Stock Iets retry held the occupied successor until both cgroup exit and archive confirmation"

private def checkCli (source writer : Tx) (sqlite dir : System.FilePath) (psql registry reconciler evaluator : String)
    (mode : CliMode) :
    IO Unit := do
  IO.FS.createDirAll dir
  let c ← readPins source writer dir true
  let database := dir / "journal.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite database
  let journal ← SQLiteJournal.openProtected sqlite database id
  let launches := dir / "launches"
  let pad := dir / "range"
  let (runner, executable, profile) ← match mode with
    | .stock runner executable input _ =>
      pure (runner, executable, {profile with source := input.toString, evaluationArgs := #["--invalid-hydra-test-option"]})
    | .scripted bash chmod => do
      let runner ← script dir bash chmod "manager" cliManager
      let row := r#"{"attrPath":["first"],"drvPath":"/nix/store/first.drv","outputs":{"out":null}}"#
      let executable ← script dir bash chmod "evaluator-command"
        s!"printf 'launch\n' >> '{launches}'\nif test -f '{pad}'; then printf '%s%4194304s\\n' '{row}' ''; fi\necho 'fixture command failed' >&2; exit 7"
      pure (runner, executable, profile)
  let worker : ManagedIets.Configuration := ⟨dir, runner, evaluator⟩
  worker.validate
  let prepare := fun label producer => do
    let letPolicy := [FailureRule.field .abstain, retryPermission, emptySelections]
    let raw ← IO.ofExcept (Json.parse (String.fromUTF8! (registration id producer letPolicy)))
    let data ← IO.ofExcept (raw.getObjVal? "producer")
    let complete := data.setObjVal! "journalSource" (toJson ((profile.binding executable.toString).data.map UInt8.toNat))
    let registered := (raw.setObjVal! "producer" complete).compress.toUTF8
    let (old, work) ← openOriginal source writer c sqlite dir id label producer true (some registered) false
    let .ok (.sealed count (.error _)) ← ManagedIets.capture worker journal.store work.attempt work.source
      executable.toString (profile.evaluationArgs.push profile.source) (identity := some id)
      | throw (IO.userError "fixture helper did not record the initial failure")
    let .page observed ← journal.store.reader.readPage work.attempt 0 1
      | throw (IO.userError "could not read the actual producer terminal")
    let some terminal := observed.terminal | throw (IO.userError "missing actual producer terminal")
    let decoded ← IO.ofExcept (IetsJournal.decodeObservedTerminal work.attempt work.source terminal.outcome)
    let .commandFailed code diagnostic := decoded.outcome | throw (IO.userError "missing failed command")
    let some joined := decoded.joined | throw (IO.userError "missing manager join")
    let archive : ManagedIets.JoinReceipt.Claim := ⟨id, work.attempt, work.source, .iets, joined.unit, count, code⟩
    check (← archive.confirmed dir) "missing actual managed archive"

    let i := { intent old with nextOperation := UInt64.ofNat (producer.toNat + 30), nextToken := token (producer + 1) }
    let (target, next) ← successor i work
    let instruction := Json.mkObj [("ledgerHistory", toJson c.pin.identity), ("request", toJson old.key.request),
      ("generation", toJson old.key.generation), ("operation", toJson old.operation), ("claimant", toJson old.request.claimant),
      ("assignment", toJson i.assignment), ("descriptor", toJson old.request.descriptor), ("nextAttempt", toJson i.nextAttempt),
      ("nextOperation", toJson i.nextOperation), ("nextToken", toJson (i.nextToken.data.map UInt8.toNat)),
      ("unit", toJson joined.unit), ("reportCount", toJson terminal.reportCount), ("exitCode", toJson code.toNat),
      ("stderr", toJson diagnostic)]
    let size := match observed.reports with
      | #[⟨0, report⟩] => report.size
      | _ => 0
    return (old, next, target, archive, instruction, size)
  let (old, next, target, archive, instruction, _) ← prepare "operator retry" 91
  let receiptFile ← IO.ofExcept (archive.path dir)
  let some host ← IO.getEnv "PGHOST" | throw (IO.userError "missing fixture PGHOST")
  let port := (← IO.getEnv "PGPORT").getD "5432"
  let some ledgerName ← IO.getEnv "PGDATABASE" | throw (IO.userError "missing fixture PGDATABASE")
  let some user ← IO.getEnv "PGUSER" | throw (IO.userError "missing fixture PGUSER")
  let services := dir / "services"
  IO.FS.writeFile services s!"[source]\nhost={host}\nport={port}\ndbname={registry}\nuser={user}\n[writer]\nhost={host}\nport={port}\ndbname={ledgerName}\nuser={user}\n"
  let service := fun name => Json.mkObj [("service", toJson name), ("serviceFile", toJson services)]
  let history := Json.mkObj [("registry", service ("source" : String)), ("ledger", service ("writer" : String)),
    ("evaluationOrigin", toJson c.origin.evaluation), ("realizationOrigin", toJson c.origin.realization),
    ("ledgerHistory", toJson c.pin.identity), ("pool", toJson c.pool), ("resourceLimits", toJson c.limits)]
  let config := dir / "retry.json"
  let request := dir / "instruction.json"
  let journalPort ← availableAddress
  let endpoint := s!"127.0.0.1:{journalPort}"
  let body := Json.mkObj [("evaluator", history), ("scope", toJson scopeName), ("authority", toJson id.val),
    ("claimant", toJson old.request.claimant), ("host", .str "127.0.0.1"), ("port", toJson journalPort.toNat),
    ("joinDirectory", toJson dir)]
  IO.FS.writeFile config body.compress
  let commandFor := fun instruction verb action operation => do
    IO.FS.writeFile request ((operation instruction).setObjVal! "action" (.str action)).compress
    let args := #[verb, config.toString, request.toString]
    IO.Process.output {cmd := reconciler, args := match mode with
      | .stock .. => args
      | .scripted .. => #[psql] ++ args}
  let command := commandFor instruction
  let deny := fun (call : IO IO.Process.Output) message => do
    let answer ← call
    check (answer.exitCode != 0 && answer.stderr.contains message) s!"wanted {message}: {answer.stderr}"
  let accept := fun (call : IO IO.Process.Output) expected => do
    let answer ← call
    check (answer.exitCode == 0 && answer.stdout.trimAscii.toString == expected) s!"expected {expected}: {answer.stderr}"
  let launch := Json.mkObj [("sqlite", toJson sqlite), ("journal", toJson database),
    ("prelaunchAuthority", toJson id.val), ("iets", toJson executable), ("profiles", toJson #[profile]),
    ("managedIets", Json.mkObj [("directory", toJson dir), ("systemdRun", toJson runner)])]
  let evaluatorFile := dir / "evaluator.json"
  IO.FS.writeFile evaluatorFile launch.compress
  let store ← ResourceReservedPostgres.reopen writer c.pool c.limits c.pin.identity
  let child ← IO.Process.spawn {cmd := evaluator, args := #[evaluatorFile.toString, endpoint], stderr := .piped}
  try
    let deadline := (← IO.monoMsNow) + 10000
    repeat
      let socket ← Std.Async.TCP.Socket.Client.mk
      let result ← try ((socket.connect (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, journalPort⟩)).block).toBaseIO
        finally socket.close
      if result.isOk then break
      if (← child.tryWait).isSome then throw (IO.userError (← child.stderr.readToEnd))
      check ((← IO.monoMsNow) < deadline) "evaluator listener did not start"
      IO.sleep 25
    let run := command "--retry-evaluation" "retry"
    if let .stock _ _ _ probe := mode then
      return ← stockRetry dir probe writer store journal.store.reader old next target archive
        (run (fun json => json)) (command "--visit-retry-successor" "visit" (fun json => json))
        (command "--cancel-retry-successor" "cancel" (fun json => json))
    deny (command "--cancel-retry-successor" "visit" (fun json => json)) "invalid evaluator retry instruction"
    deny (run (·.setObjVal! "reportReconstructionBytes" (toJson 1))) "unrecognized evaluator retry field"
    IO.FS.writeFile config (body.setObjVal! "reportReconstructionBytes" (toJson (-1 : Int))).compress
    try deny (run (fun json => json)) "reportReconstructionBytes"
    finally IO.FS.writeFile config body.compress
    deny (run (·.setObjVal! "ledgerHistory" (.str "wrong history"))) "deployment pin"
    IO.FS.writeFile config (body.setObjVal! "scope" (.str "crossed scope")).compress
    try deny (run (fun json => json)) "bound scheduler roster"
    finally IO.FS.writeFile config body.compress
    let crossed := history.setObjVal! "evaluationOrigin" (toJson c.origin.realization)
    let crossed := crossed.setObjVal! "realizationOrigin" (toJson c.origin.evaluation)
    IO.FS.writeFile config (body.setObjVal! "evaluator" crossed).compress
    try deny (run (fun json => json)) "missing bound scheduler roster"
    finally IO.FS.writeFile config body.compress
    let receipt ← IO.FS.readFile receiptFile
    IO.FS.removeFile receiptFile
    try
      deny (run (fun json => json)) "evaluator retry refused"
      held store old next
    finally IO.FS.writeFile receiptFile receipt
    deny (run (·.setObjVal! "stderr" (.str "another failure"))) "evaluator retry refused"
    held store old next
    -- Install the actual old observer shape long enough to show that this
    -- command refuses to share a ledger whose holds it could interpret.
    let route : Protected Unit id := {
      reader := ← SQLiteJournal.openReader sqlite database id
      claimant := old.request.claimant
      start := fun _ _ _ => throw (IO.userError "legacy observer reached Start")
      prelaunch := fun _ => throw (IO.userError "legacy observer reached prelaunch") }
    NamedEvaluationConsumer.Postgres.provision source writer c #[.bound route]
    try deny (run (fun json => json)) "expected a dedicated evaluator retry history"
    finally discard <| writer "DROP TABLE hydra_resource_reserved.held_cursor" false
    accept (run (fun json => json)) "transferred 1"
    -- The selected successor was never started. Cancellation first closes
    -- its protected journal before returning the charge.
    accept (command "--cancel-retry-successor" "cancel" (fun json => json)) "cancelled and released"
    deny (command "--visit-retry-successor" "visit" (fun json => json)) "evaluator successor visit refused"
    check ((← store.authority.authority old.key) == .terminal 1 .cancelled &&
      !(← store.authority.held).contains (old.key, 1)) "CLI cancellation left the wrong held stamp"
    -- A seal probe reads the first report too. Change only the deployment
    -- budget between attempts to transfer the same failed occurrence.
    IO.FS.writeFile pad "ready"
    let (prior, live, target, originalArchive, liveInstruction, size) ← prepare "live successor" 94
    IO.FS.removeFile pad
    check (size > 4 * 1024 * 1024 && size ≤ 16 * 1024 * 1024) "expected a report requiring range reads"
    let budget := fun (n : Nat) => IO.FS.writeFile config
      (body.setObjVal! "reportReconstructionBytes" (toJson n)).compress
    let withRequest := commandFor liveInstruction
    let retry := withRequest "--retry-evaluation" "retry" (fun json => json)
    budget (size - 1)
    deny retry "complete bounded byte range"
    held store prior live
    let .unknown ← journal.store.reader.readPage target.attempt 0 1
      | throw (IO.userError "short read occupied the successor attempt")
    check ((← vectorAt writer prior) == "t:{2,0,NULL}" && (← originalArchive.confirmed dir))
      "short read lost predecessor charges or joined failure"
    budget size
    accept retry "transferred 1"
    check ((← vectorAt writer live) == "t:{2,0,NULL}" && (← originalArchive.confirmed dir) &&
      (← IO.FS.readFile launches) == "launch\nlaunch\n") "range retry changed evidence or reran the producer"
    IO.println s!"Retry refused {size - 1} bytes and transferred at {size}"
    IO.FS.writeFile config body.compress
    let visit := withRequest "--visit-retry-successor" "visit" (fun json => json)
    accept visit "visited"
    let deadline := (← IO.monoMsNow) + 10000
    let observe : IO IetsJournal.ExecutionJoin := do
      repeat
        if let .page page ← journal.store.reader.readPage target.attempt 0 1 then
          if let some terminal := page.terminal then
            let observed ← IO.ofExcept
              (IetsJournal.decodeObservedTerminal target.attempt target.source terminal.outcome)
            let some joined := observed.joined | throw (IO.userError "successor process did not join")
            return joined
        check ((← IO.monoMsNow) < deadline) "successor visit did not reach native Start"
        IO.sleep 25
    let joined ← observe
    let liveArchive := { originalArchive with
      reportCount := 0, attempt := target.attempt, source := target.source, unit := joined.unit }
    let liveFile ← IO.ofExcept (liveArchive.path dir)
    check (← liveArchive.confirmed dir) "successor capture did not archive the actual manager join"
    let saved ← IO.FS.readFile liveFile
    IO.FS.removeFile liveFile
    let cancel := withRequest "--cancel-retry-successor" "cancel" (fun json => json)
    try
      accept visit "visited"
      deny cancel "evaluator successor cancellation refused"
      check ((← IO.FS.readFile launches) == "launch\nlaunch\nlaunch\n" &&
        (← store.authority.held).contains (live.key, 1))
        "successor replay relaunched work or released an unconfirmed join"
    finally IO.FS.writeFile liveFile saved
    accept cancel "cancelled and released"
    check ((← store.authority.authority live.key) == .terminal 1 .cancelled &&
      !(← store.authority.held).contains (live.key, 1)) "occupied CLI cancellation lost the joined release"
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait
  let run := command "--retry-evaluation" "retry"
  IO.FS.removeFile receiptFile
  accept (run (fun json => json)) "recorded 1"
  deny (run (·.setObjVal! "exitCode" (toJson (archive.exitCode.toNat + 1)))) "retained joined failure"
  deny (IO.Process.output {cmd := reconciler, args := #[psql, "--retry-evaluation", config.toString]})
    "usage: hydra-evaluation-reconciler-postgres"
  let unavailable := dir / "unavailable-legacy-config.json"
  for args in [#[psql, "--install-roster", unavailable.toString], #[psql, "--visit-roster", unavailable.toString],
      #[psql, unavailable.toString, "trigger"]] do
    deny (IO.Process.output {cmd := reconciler, args}) unavailable.toString
  IO.println "PostgreSQL evaluator retry command passed"

def main (args : List String) : IO Unit := do
  if let ["cli", psql, registry, sqlite, dir, reconciler, evaluator, bash, chmod] := args then
    let source := Postgres.transactionOn {cmd := psql, args := #["-d", registry]}
    let writer := Postgres.transactionOn {cmd := psql}
    checkCli source writer sqlite dir psql registry reconciler evaluator (.scripted bash chmod)
    return
  if let ["stock", psql, registry, sqlite, dir, reconciler, evaluator, runner, executable, input, probe] := args then
    let source := Postgres.transactionOn {cmd := psql, args := #["-d", registry]}
    let writer := Postgres.transactionOn {cmd := psql}
    checkCli source writer sqlite dir psql registry reconciler evaluator (.stock runner executable input probe)
    return
  if let ["equal", psql, atomic, spare] := args then
    comparePostImages psql atomic spare
    IO.println "PostgreSQL evaluator turnover equal-row control passed"
    return
  let [phase, psql, registry, sqlite, dir] := args
    | throw (IO.userError "expected PHASE PSQL REGISTRY SQLITE FIXTURE_DIRECTORY")
  check (phase == "seed" || phase == "recover") "expected seed or recover"
  let source := Postgres.transactionOn {cmd := psql, args := #["-d", registry]}
  let writer := Postgres.transactionOn {cmd := psql}
  fixture source writer sqlite dir (phase == "seed")
  IO.println s!"PostgreSQL evaluator turnover {phase} passed"
