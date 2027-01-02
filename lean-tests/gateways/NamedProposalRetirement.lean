import HydraDirectoryScheduler.ExecutorDirectory.Admission
import HydraDirectoryMemory.ExecutorDirectory.Memory
import HydraRegistrySQLite.JobsetRunRegistry
import HydraRegistrySQLite.RealizationRegistration
import HydraQueueSQLite.DurableQueue
import HydraQueueSQLite.DurableQueue.Identity
import HydraQueueSQLite.DurableQueue.Pins
import HydraQueueSQLite.DurableQueue.ProposalFile
import HydraTestSupport.Assertions
import HydraQueue.DurableQueue.EnrollmentPlacements
import HydraAdmissionSQLite.GrantProposalJournal
import HydraCompletionSQLite.ResourceReserved

open Lean (Json fromJson? toJson)
open Hydra.Controller Hydra.Controller.ExecutorDirectory Hydra.Completion Hydra.Agent
private abbrev Call := Hydra.GrantProposal.Call UInt64 UInt64 String
open Hydra.TestSupport (expect)

-- Compact projection of the real queue's diagnostics. Omit elapsed time and session randomness.
private def report (line : String) : IO String := do
  let j ← IO.ofExcept (Json.parse line)
  let field (row : Json) (k : String) := (row.getObjValAs? String k).toOption.getD "-"
  let op (row : Json) := String.intercalate "/" (["request", "generation", "operation"].map (field row))
  if field j "event" == "planning" then
    let #[r] ← IO.ofExcept (j.getObjValAs? (Array Json) "resources") | throw (IO.userError line)
    let n ← IO.ofExcept (j.getObjValAs? Nat "readyRequests")
    let sel ← IO.ofExcept (j.getObjValAs? (Array Json) "selections")
    let choices := sel.toList.map fun s => op s ++ ":" ++ field s "alternative"
    return s!"{field j "status"}(held={field r "held"},ready={n})[{String.intercalate "," choices}]"
  return String.intercalate ":" ([op j] ++ ["stage", "status", "reason", "journalSettlement"].map (field j))

-- Force a last-slot race after a real planning pass. Only an exact,
-- authenticated retirement can make an alternative fresh after preparation.
private def study (scheduler : String) (sqlite dir : System.FilePath) (early paged lostReply : Bool) : IO Unit := do
  let source := dir / "reg.sqlite"; let ledger := dir / "queue.sqlite"; let file := dir / "queue.json"
  let limits : Array ResourceReservation.Limit := #[⟨"build", 1⟩]
  let base := Json.mkObj [("sqlite", toJson sqlite), ("registrations", toJson source), ("ledger", toJson ledger),
    ("proposalDirectory", toJson dir), ("pool", toJson "q"), ("resourceLimits", toJson limits), ("evaluationScopes", .arr #[])]
  let reg ← SQLiteJobsetRunRegistry.openRegistry sqlite source
  let .stopped ← DurableQueue.run (← IO.ofExcept (fromJson? base)) true | throw (IO.userError "init")
  let worker (claim host : String) := Json.mkObj [("claimant", toJson claim), ("host", toJson host), ("port", toJson 1025)]
  let full := ((base.setObjVal! "realizationWorkers" (toJson #[worker "7" "A", worker "8" "B", worker "9" "C"]))
    |>.setObjVal! "executorDirectory" (Json.mkObj []) |>.setObjVal! "reportAuthority" (toJson "study"))
  IO.FS.writeFile file full.compress
  let cfg : DurableQueue.Config ← IO.ofExcept (fromJson? full)
  let id ← DurableQueue.Pins.read cfg
  if paged then DurableQueue.SQLiteIdentity.pin sqlite source id.scope
  let p ← Provider.localMemory (Snapshot.empty (Route := Address) id)
  let register (i : UInt64) (name : String) (rev : Nat) := do
    let w ← IO.ofExcept (WorkerInstance.parse name)
    expect (← p.update id (.realization i) rev (.register w ⟨name, 1025⟩)) "register"
  let drain := do expect (← p.update id (.realization 7) 1 .drain) "drain"
  register 7 "A" 0; register 8 "B" 0
  let openDir (json : Json) (config : DurableQueue.Config) : IO DurableQueue.PinnedRoutes := do
    let fixed ← IO.ofExcept (Admission.roster json)
    let pin ← DurableQueue.Pins.read config
    return ⟨pin, observe p.read pin (Admission.approves fixed)⟩
  let sweep (live : Option DurableQueue.LiveComparison) := do
    let (out, .stopped) ← IO.FS.withIsolatedStreams
        (DurableQueue.runFile file true (live := live) (openDirectory := some openDir)) false
      | throw (IO.userError "cancelled")
    let events ← ((out.trimAscii.toString).splitOn "\n").mapM report
    return String.intercalate " " events
  let jobs ← SQLiteRealizationRegistration.openRegistration sqlite source DurableQueue.firstRealization DurableQueue.lastRealization
  let .accepted run ← reg.ensure "ci".toUTF8 "test".toUTF8 ByteArray.empty "{}".toUTF8 | throw (IO.userError "run")
  let demand : Array ResourceReservation.Charge := #[⟨"build", 1⟩]
  let enroll (ordinal : Nat) (name : String) (offers : Array (String × UInt64 × UInt64)) := do
    let launch ← IO.ofExcept (LaunchDescriptor.encode
      { profile := "ci", derivationPath := s!"/nix/store/{name}.drv", outputName := "out" })
    let placements := offers.map fun (w, op, claimant) => Json.mkObj [
      ("id", toJson w), ("worker", toJson w), ("operation", toJson op), ("claimant", toJson claimant),
      ("demand", toJson demand), ("descriptor", toJson launch)]
    let data := (Json.mkObj [("placements", toJson placements)]).compress.toUTF8
    let .registered k ← jobs.ensure ⟨⟨run.attempt, [name], "out"⟩, ordinal, data⟩ | throw (IO.userError "job")
    let descriptor ← IO.ofExcept (ResourceReservation.Binding.encode ⟨launch, demand⟩)
    return offers.map fun (_, op, claimant) => (⟨k, op, ⟨claimant, none, descriptor⟩⟩ : Call)
  let #[c] ← enroll 0 "rival" #[("C", 30, 9)] | throw (IO.userError "C")
  let #[a, b] ← enroll 1 "job" #[("A", 20, 7), ("B", 21, 8)] | throw (IO.userError "AB")
  let job := a.key
  let store ← ResourceReservedSQLite.openStore sqlite ledger "q" limits
  let auth := store.authority
  let some lineage := auth.lineage | throw (IO.userError "no lineage")
  let journal ← SQLiteGrantProposalJournal.openJournal sqlite ledger "q"
  let granted (x : Call) := do
    let .settled orig (.granted 0) ← journal.lookup x.key x.operation | throw (IO.userError "not settled")
    expect (orig == x && (← auth.dispatch x.key) == some ⟨x.operation, x.request.claimant, 0, x.request.descriptor⟩ &&
      (← auth.lookupGrantReceipt x.key x.operation x.request) == some (.recorded (.granted 0)) &&
      (← auth.authority x.key) == .pending (some 0) && (← auth.discover) == #[x.key] &&
      (← auth.held) == #[(x.key, 0)] && (← store.capacity) == #[⟨"build", 1, 1⟩]) "grant differs"
  let release (x : Call) := do
    let .committed ← auth.resolve x.key x.request.claimant 0 .succeeded | throw (IO.userError "resolution")
    expect (← auth.release x.key 0) "release"
    expect ((← auth.authority x.key) == .terminal 0 .succeeded && (← auth.held).isEmpty && (← store.capacity) == #[⟨"build", 1, 0⟩]) "not free"
  -- Both passes use the built-in inline planner. The hook runs *after* hard validation.
  -- Enable C, let another queue opener complete an entire sweep, leave the incumbent unchanged.
  let nested ← IO.mkRef ""
  let interpose : DurableQueue.LiveComparison := fun _ _ _ offers plan => do
    unless (← nested.get).isEmpty do return .disabled
    let req := Planning.requestId job
    expect (offers.snapshot.requests == #[⟨req, .realization, #[⟨"A", "A", #[1]⟩, ⟨"B", "B", #[1]⟩]⟩] &&
      plan.val.selected == #[⟨req, .realization, ⟨"A", "A", #[1]⟩⟩] &&
      (offers.callFor req "A").map Subtype.val == some a && (offers.callFor req "B").map Subtype.val == some b) "first plan"
    register 9 "C" 0
    let event ← sweep none
    granted c
    let .unprepared ← journal.lookup job 20 | throw (IO.userError "already prepared")
    if early then drain
    nested.set event
    return .disabled
  let first ← sweep (some interpose)
  expect (!(← nested.get).isEmpty) "interposition failed"
  granted c
  let absent (x : Call) := do
    let .unprepared ← journal.lookup x.key x.operation | throw (IO.userError "unexpected preparation")
    expect (← auth.lookupGrantReceipt x.key x.operation x.request).isNone "unexpected receipt"
  if early then
    expect (first.contains "20:authorization:deferred:policy" && (← journal.pending).isEmpty) "expected early deferral"
    absent a; absent b
    expect ((← auth.authority job) == .unknown) "reserved before preparation"
    release c
    discard <| sweep none
    granted b; absent a
    expect (← journal.pending).isEmpty "pending after B"
    return
  expect (first.contains "20:submission:capacityRefused" && (← journal.pending) == #[a]) "no refusal"
  let unassigned := do
    expect ((← journal.pending) == #[a] && (← auth.lookupGrantReceipt job 20 a.request).isNone &&
      (← auth.authority job) == .pending none && (← auth.read job) == .pending &&
      (← auth.dispatch job).isNone && !(← auth.discover).contains job) "job not pending unassigned"
    absent b
  unassigned
  release c; drain
  let stalled := do
    let some intent ← SQLiteRealizationRegistration.byKey sqlite source job | throw (IO.userError "missing enrollment")
    let offers ← DurableQueue.placements (.named limits) intent.evidence (intent := some intent)
    let ready ← (← openDir full cfg).read
    expect (DurableQueue.hasExactOffer offers a && DurableQueue.hasExactOffer offers b && !ready a && ready b) "routes or offers"
    unassigned
    expect ((← auth.discover).isEmpty && (← auth.held).isEmpty && (← store.capacity) == #[⟨"build", 1, 0⟩]) "not stalled"
  stalled
  let pendingSweep := s!"proposed(held=0,ready=0)[] {Planning.requestId job}/20:recovery:receiptNotObserved:-:- {Planning.requestId job}/20:authorization:deferred:policy:-"
  for _ in [:3] do
    let observed ← sweep none
    expect (observed == pendingSweep) "unexpected admission events"
    stalled
  let row := Json.mkObj [("request", toJson a.key.request), ("generation", toJson a.key.generation),
    ("operation", toJson a.operation), ("claimant", toJson a.request.claimant), ("descriptor", toJson a.request.descriptor)]
  let policy (rows : Array Json) := Json.mkObj [("scope", toJson id.scope), ("history", toJson id.history), ("calls", toJson rows)]
  let use (json : Json) := IO.FS.writeFile file (full.setObjVal! "withdrawals" json).compress
  let fail (reason : String) := do
    let .error err ← (sweep none).toBaseIO | throw (IO.userError "invalid retirement policy accepted")
    expect (err.toString.contains reason) s!"wrong rejection: {err}"
    stalled
  let select (key : Key) (op : String) := IO.Process.output { cmd := scheduler, args :=
    #["named-pins", file.toString, "--proposal", toString key.request, toString key.generation, op] }
  let refuse (key : Key) (op : String) := do
    let out ← select key op
    expect (out.exitCode != 0 && out.stdout.isEmpty && !out.stderr.contains "job.drv") "leaked proposal"
  let original ← IO.FS.readBinFile ledger
  let read ← select job "20"
  let request ← IO.ofExcept (Json.parse read.stdout)
  expect (read.exitCode == 0 && request == policy #[row]) "selector lost the pins or exact charged bytes"
  refuse job "020"; refuse job "21"; refuse c.key "30"
  expect ((← IO.FS.readBinFile ledger) == original) "inspection changed the caller journal"
  let decode (json : Json) := fromJson? (α := DurableQueue.Config) (full.setObjVal! "withdrawals" json)
  for invalid in [toJson #[row], .null, request.setObjVal! "extra" .null,
      policy #[row.setObjVal! "operation" (toJson "020")]] do
    expect (!(decode invalid).isOk) "malformed or unit policy"
  use (policy #[row, row]); fail "multiple withdrawals"
  for invalid in [request.setObjVal! "scope" (toJson id.history), request.setObjVal! "history" (toJson id.scope)] do
    use invalid; fail "original named history and worker scope"
  let changed ← IO.ofExcept (ResourceReservation.Binding.encode
    ⟨(← IO.ofExcept (ResourceReservation.Binding.decode a.request.descriptor)).work, #[⟨"build", 0⟩]⟩)
  let spare := (row.setObjVal! "operation" (toJson b.operation)).setObjVal! "claimant" (toJson b.request.claimant)
  for invalid in [policy #[row.setObjVal! "claimant" (toJson b.request.claimant)],
      policy #[row.setObjVal! "generation" (toJson "1")], policy #[row.setObjVal! "descriptor" (toJson changed)],
      policy #[row, spare]] do
    use invalid; fail "exact original named preparation"
  expect ((← Hydra.Sql.SQLite.query sqlite ledger "SELECT count(*) FROM sqlite_schema WHERE name='hydra_resource_reserved_retirements';") == "0")
    "installed retirement before checking every binding"
  use (policy #[])
  let blocked ← sweep none
  expect (blocked.contains "retirementNotObserved" && blocked.contains "deferred:policy") "empty policy lost pending A"
  stalled
  IO.FS.writeFile file full.compress; fail "requires retirement-aware admission"
  let retirement ← ResourceReservedSQLite.openRetirement sqlite ledger "q" limits lineage
  if lostReply then
    -- Lose the retirement response between two sweeps. Recovery must work
    -- without reauthorizing it, including when the first page omits the job.
    let lost : IO Unit := do
      let .observed .retired ← retirement.retire a true | throw (IO.userError "retirement lost")
      throw (IO.userError "lost reply")
    let .error err ← lost.toBaseIO | throw (IO.userError "unexpected reply")
    expect (err.toString == "lost reply") "lost reply injection failed"
  if paged then
    if lostReply then register 7 "A" 2
    let replay := if lostReply then policy #[] else request
    IO.FS.writeFile file ((full.setObjVal! "withdrawals" replay).setObjVal! "registrationPageSize" (toJson 1)).compress
    for i in [:4] do
      let seen ← sweep none
      let stage := if !lostReply && i == 0 then "withdrawal:retired" else "retirementLookup:retired"
      expect (seen.contains stage) "reopened queue missed retirement"
      if (← auth.dispatch job).isSome then break
  else
    use request
    expect (← p.update id (.realization 8) 1 .drain) "drain spare"
    let retired ← sweep none
    expect (retired.contains "20:withdrawal:retired" && (← auth.held).isEmpty) "withdrawal bypassed routes"
    absent b
    register 8 "B" 2
    use (policy #[])
    let grantedB ← sweep none
    expect (grantedB.contains "20:retirementLookup:retired" && grantedB.contains "21:submission:grantReceipt")
      "restored B did not win after confirmed withdrawal"
  granted b
  let some batch ← DurableQueue.ProposalFile.reader dir ⟨id.history, id.scope, "q"⟩
    | throw (IO.userError "missing proposal batch")
  expect (batch.rows.map (·.operation) == #[b.operation]) "replacement not recorded"
  use (policy #[]); discard <| sweep none; granted b
  expect ((← journal.pending) == #[a] && (← auth.lookupGrantReceipt job 20 a.request).isNone)
    "retirement changed caller journal or became a grant receipt"
  let .retired ← retirement.submit a | throw (IO.userError "typed submission ignored retirement")
  let .conflict ← retirement.submit { a with request.claimant := 8 } | throw (IO.userError "changed claimant replayed retirement")
  -- A comparison already settled in the journal is not reversed by permission.
  use (policy #[spare]); discard <| sweep none; granted b
  let .observed (.comparison (.recorded (.granted 0))) ← retirement.retire b true
    | throw (IO.userError "retirement discarded the existing comparison")
  granted b
  let some (.comparison (.recorded (.granted 0))) ← retirement.observe b
    | throw (IO.userError "grant-first became retirement")
  release b
  let .error blockedOld ← (auth.grant job 20 a.request).toBaseIO | throw (IO.userError "old writer crossed fence")
  expect (blockedOld.toString.contains "retired proposal") "old writer failed for unrelated reason"
  expect ((← auth.held).isEmpty && (← auth.lookupGrantReceipt job 20 a.request).isNone) "charged delayed writer"
  -- The selector observes the caller, not the comparison/retirement decision.
  expect ((← select job "20").stdout == read.stdout) "lost retired preparation"
  refuse job "21"
  let successor := { b with operation := 22, request.expected := some 0 }
  let .pending ← journal.prepare successor | throw (IO.userError "missing successor")
  refuse job "22"
  let stray := { a with operation := 23 }
  let .pending ← journal.prepare stray | throw (IO.userError "failed to prepare unenrolled offer")
  use (policy #[row.setObjVal! "operation" (toJson stray.operation)])
  let .error err ← (sweep none).toBaseIO | throw (IO.userError "unenrolled call retired")
  expect (err.toString.contains "exact original named enrollment" && (← retirement.observe stray).isNone)
    "caller binding alone authorized retirement"

def main (args : List String) : IO Unit := do
  let [scheduler, sqlite] := args | throw (IO.userError "expected scheduler and pinned sqlite3")
  for (early, paged, lost) in [(true, false, false), (false, false, false), (false, true, false), (false, true, true)] do
    IO.FS.withTempDir fun dir => study scheduler sqlite dir early paged lost
  IO.println "Checked deferral, prepared exclusion, named withdrawal, paged recovery and delayed SQLite grant"
