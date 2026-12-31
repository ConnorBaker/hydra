import HydraRegistryLaws.Protocol.JobsetRegistration
import HydraRegistryRpcLaws.JobsetRunRegistry.History
import HydraRegistryStorageLaws.JobsetTransfer
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistrySQLite.JobsetRunRegistry
import HydraFoundationProof.WP
import HydraTestSupport.Assertions

open Hydra.Controller Hydra.Controller.JobsetRunRegistry
open Hydra.WP (World)
open Hydra.TestSupport (require reject rejectWith)

private abbrev ByteRegistry := Registry ByteArray ByteArray ByteArray ByteArray
private abbrev OpenRange := Allocation → IO ByteRegistry

private def maximum := 9223372036854775807
private def ranges : Array InvocationRange := #[
  ⟨"postgres", maximum - 1, maximum⟩,
  ⟨"sqlite", maximum - 3, maximum - 2⟩,
  ⟨"other", 1, 1⟩]

private def scope := "shared scope".toUTF8
private def trigger := "shared trigger".toUTF8
private def request := "shared submission".toUTF8
private def binding := ByteArray.mk #[0, 255, 10, 58, 39]

private abbrev refused := @reject

private def assigned (owner : String) (plan := ranges) : IO Allocation :=
  IO.ofExcept (Allocation.reserve owner plan)

private def raceLast (registry peer : ByteRegistry) (limit : Nat) : IO Unit := do
  let gate ← IO.Promise.new (α := Unit)
  let run (client : ByteRegistry) (jobset : String) := IO.asTask (prio := .dedicated)
    (IO.wait gate.result! *> client.ensure jobset.toUTF8 trigger request binding)
  let a ← run registry "left"
  let b ← run peer "right"
  gate.resolve ()
  let left ← IO.wait a
  let right ← IO.wait b
  match ← IO.ofExcept left, ← IO.ofExcept right with
  | .accepted winner, .exhausted | .exhausted, .accepted winner =>
    require (winner.attempt == ⟨limit.toUInt64, 0⟩) "wrong last invocation"
  | _, _ => throw (IO.userError "two jobsets did not compete for exactly one remaining invocation")

-- Reject migration even when the original invocation happens to fit.
private def checkUsed (psql : String) : IO Unit := do
  let execute := Hydra.Sql.Postgres.transactionOn {
    cmd := psql, args := #["--dbname", "invocation_ranges_used"] }
  let legacy ← PostgresJobsetRunRegistry.openWith execute
  let .accepted _ ← legacy.ensure scope trigger request binding
    | throw (IO.userError "legacy registry could not register")
  refused (PostgresJobsetRunRegistry.openWithRange execute (← assigned "other"))
    "a used registry changed invocation owners"
  let .replayed _ ← legacy.ensure scope trigger request binding
    | throw (IO.userError "failed migration damaged legacy history")

-- Abort after the reservation statement, before the transaction commits.
-- The next genuine registration must still obtain the first available ID.
private def rollback (psql : String) (allocation : Allocation) : IO Unit := do
  let execute := Hydra.Sql.Postgres.transactionOn { cmd := psql }
  let inject ← IO.mkRef false
  let registry ← PostgresJobsetRunRegistry.openWithRange (fun sql readOnly => do
    let suffix := if ← inject.get then "SELECT 1/0;" else ""
    execute (sql ++ suffix) readOnly) allocation
  inject.set true
  refused (registry.ensure scope trigger request binding) "aborted transaction returned a receipt"

private def checkOwner (owner : String) (legacy : IO ByteRegistry) (openRange : OpenRange)
    (seed : Bool) (beforeFirst : Allocation → IO Unit := fun _ => pure ()) : IO Unit := do
  let allocation ← assigned owner
  if seed then
    let stale ← legacy
    let registry ← openRange allocation
    refused (stale.ensure scope trigger request binding) "old client issued from a pinned namespace"
    refused (stale.lookup scope trigger) "old client observed a pinned namespace"
    refused (stale.inventoryScopes #[scope]) "old client inventoried a pinned namespace"
    beforeFirst allocation
    let .accepted first ← registry.ensure scope trigger request binding
      | throw (IO.userError "fresh registration refused")
    require (first.attempt == ⟨allocation.first.toUInt64, 0⟩) "wrong first invocation"
    raceLast registry (← openRange allocation) allocation.last

  refused legacy "ordinary open discarded the range"
  refused (openRange (← assigned "other")) "changed owner accepted"
  let changed := ranges.set! 2 ⟨"other", 2, 2⟩
  refused (openRange (← assigned owner changed)) "changed peer assignment accepted"
  let reopened ← openRange (← assigned owner ranges.reverse)
  let .replayed first ← reopened.ensure scope trigger request (binding.push 1)
    | throw (IO.userError "exhausted registry lost exact trigger replay")
  require (first.binding == binding && first.request == request &&
    first.attempt == ⟨allocation.first.toUInt64, 0⟩) "retry replaced the original run"
  let .conflict ← reopened.ensure scope trigger (request.push 1) binding
    | throw (IO.userError "exhaustion hid a conflicting submission")
  let .exhausted ← reopened.ensure scope (trigger.push 1) request binding
    | throw (IO.userError "exhaustion did not persist")
  let left ← reopened.lookup "left".toUTF8 trigger
  let right ← reopened.lookup "right".toUTF8 trigger
  require (left.isSome != right.isSome) "last-slot decision lost"
  let winningScope := (if left.isSome then "left" else "right").toUTF8
  let .replayed last ← reopened.ensure winningScope trigger request ByteArray.empty
    | throw (IO.userError "last-slot replay refused")
  require (last.attempt == ⟨allocation.last.toUInt64, 0⟩ && last.binding == binding)
    "last-slot binding changed"
  let #[(_, paged)] ← reopened.page winningScope first.attempt.invocation 1
    | throw (IO.userError "last invocation missing from registration page")
  require (paged.attempt == last.attempt) "registration page crossed the assigned interval"

-- Run the same serial history in two isolated alternatives. Neither registry
-- serves a shared journal or takes over the other's database.
open Hydra.Protocol.JobsetRegistration

private abbrev Command := Service.Command (ByteArray × ByteArray) ByteArray ByteArray
private abbrev Receipt := Run ByteArray ByteArray

private def same (a b : Receipt) : Bool :=
  a.request == b.request && a.binding == b.binding && a.attempt == b.attempt

private def register (registry : ByteRegistry) (cmd : Command) : IO (Registration ByteArray ByteArray) :=
  registry.ensure cmd.call.address.1 cmd.call.address.2 cmd.call.submission cmd.candidate

private def checkLatest (registry : ByteRegistry) (key : ByteArray) (expected : Receipt) : IO Unit := do
  let some (actual, run) ← registry.latest scope | throw (IO.userError "empty latest")
  require (actual == key && same run expected) "wrong latest run"

-- Check both specializations across the SQL and RPC law packages without
-- introducing a dependency between implementations.
section
open Hydra.Controller.JobsetRunRegistry.GrpcObservation
open Hydra.Controller.PostgresJobsetRunRegistry.Transfer
open Hydra.Protocol.JobsetRegistration Hydra.Protocol.JobsetRegistration.AllocationHistory

example {execute : Hydra.Sql.Postgres.Transaction} {port : ByteRegistry} {pin : Assignment} {s t u : World}
    {cmd : Command} {prior : List Command} (opened : PostgresJobsetRunRegistry.recoverAssigned execute pin s = .ok port t)
    (provider : ∀ answer w, execute (write pin cmd) false u = .ok answer w →
      Decision pin prior cmd answer) :
    Corresponds port u (registry pin.allocation (recover pin.allocation prior)) cmd :=
  compared opened provider

example {execute : Hydra.Sql.Postgres.Transaction} {port : ByteRegistry} {pin : Assignment} {s t u v x y : World}
    {h : History pin.binding pin.allocation} {cut : h.Cut} {scope trigger : ByteArray}
    {endpoint resolve}
    (opened : PostgresJobsetRunRegistry.recoverAssigned execute pin s = .ok port t)
    (provider : ∀ answer w, execute (read pin scope trigger) true u = .ok answer w →
      Point pin (cut.events.map (·.call)) scope trigger answer)
    (exchange : Grpc.Exchange pin.binding scope (.lookup trigger) port endpoint resolve u v x y) :
    (Grpc.client pin.binding endpoint resolve).lookup scope trigger x =
      .ok (Hydra.Protocol.JobsetRegistryRead.observe cut.view (.lookup scope trigger)) y :=
  (cut.lookup exchange (applied opened provider)).1

-- A successful exchange on the checked scope has the cut's exact slice.
-- The provider assumption concerns raw SQL fields, not a decoded page.
example {execute : Hydra.Sql.Postgres.Transaction} {port : ByteRegistry} {pin : Assignment}
    {s t u v x y : World} {h : History pin.binding pin.allocation} {cut : h.Cut}
    {scope : ByteArray} {plan : ScopeOwners} {after : UInt64} {limit : Nat}
    {endpoint resolve found}
    (localScope : plan.allows scope)
    (opened : PostgresJobsetRunRegistry.recoverAssigned execute pin s = .ok port t)
    (provider : 0 < min limit Grpc.maxPageSize → after < 9223372036854775807 →
      ∀ answer w, execute (pageQuery pin scope after (min limit Grpc.maxPageSize)) true u = .ok answer w →
        PageFields pin (cut.events.map (·.call)) scope after (min limit Grpc.maxPageSize) answer)
    (exchange : Page.Exchange pin.binding scope after limit
      (Grpc.restrictScopes plan.allows port) endpoint resolve u v x)
    (visible : (Grpc.client pin.binding endpoint resolve).page scope after limit x = .ok found y) :
    found = Hydra.Protocol.JobsetRegistryRead.observe cut.view (.page scope after (min limit Grpc.maxPageSize)) ∧
      ∀ row ∈ found, h.Origin cut.events scope row.1 row.2 := by
  have result := cut.page exchange visible (by
    intro rows ok
    have localPage := Scoped.delegated localScope port (.page after (min limit Grpc.maxPageSize))
    have same := page_applied opened provider rows ((congrFun localPage u).symm.trans ok)
    have cap : min (min limit Grpc.maxPageSize) JobsetRunRegistrySql.maxPageSize =
        min limit Grpc.maxPageSize := Nat.min_eq_left (Nat.min_le_right _ _)
    rw [cap] at same
    exact same)
  exact ⟨result.1, result.2.2⟩
end

open Hydra.Controller.JobsetRunRegistry.Grpc (encodeCommand)
private abbrev encodeReply := Hydra.Controller.JobsetRunRegistry.Grpc.encodeReply

private def registerBody (authority : ByteArray) (cmd : Command) :=
  encodeCommand authority cmd.call.address.1
    (Grpc.Command.register cmd.call.address.2 cmd.call.submission cmd.candidate)

-- Invoke the installed callbacks across process restart. No transport
-- delivery is inferred from equality of the observed reply bodies.
private def checkLookup (registry : ByteRegistry) (authority : ByteArray) (cmd : Command)
    (expected : Option Receipt) : IO Unit := do
  let (jobset, key) := cmd.call.address
  let (body, status) ← Grpc.methodCallback authority registry .lookup
    #[encodeCommand authority jobset (.lookup key)]
  let encoded ← IO.ofExcept (encodeReply authority jobset .observed (expected.toArray.map (key, ·)))
  require (status.code == .ok && body == encoded) "listener lookup disagreed with the applied prefix"

private def compareHistory (registry : ByteRegistry) (authority : ByteArray) (allocation : Allocation)
    (seed : Bool) (save resume : System.FilePath) : IO Unit := do
  let peer := scope.push 0
  let next := trigger.push 0
  let fresh := trigger.push 1
  let initial : Command := ⟨⟨(scope, trigger), request⟩, binding⟩
  let remaining : List Command := [
    ⟨⟨(peer, trigger), request⟩, binding.push 1⟩,
    ⟨⟨(scope, next), request⟩, binding.push 2⟩]
  let before := AllocationHistory.recover allocation (initial :: remaining)
  let some original := before.history (scope, trigger) | throw (IO.userError "missing model seed")
  let some second := before.history (scope, next) | throw (IO.userError "missing model successor")
  if seed then
    -- Inject reply loss after the provider has actually accepted the first call.
    let unreliable := { registry with
      ensure := fun s t r b => do
        let reply ← registry.ensure s t r b
        if let .accepted _ := reply then throw (IO.userError "dropped acceptance")
        return reply }
    let (body, status) ← Grpc.registerHandler authority unreliable (registerBody authority initial)
    require (body.isEmpty && status.code == .unavailable) "dropped acceptance became a receipt"
    checkLookup registry authority initial (some original)
    for cmd in remaining do
      let .accepted run ← register registry cmd | throw (IO.userError "expected fresh registration")
      require ((before.history cmd.call.address).any (same run)) "wrong fresh receipt"
    let #[(key, run)] ← registry.page scope 0 1 | throw (IO.userError "missing first recovery page")
    require (key == trigger && same original run && run.attempt.invocation.toNat == allocation.first)
      "first page changed the assigned invocation"
    IO.FS.writeFile save (toString run.attempt.invocation)
    return
  let some cursor := (← IO.FS.readFile resume).toNat? | throw (IO.userError "bad saved cursor")
  require (cursor == allocation.first) "wrong cursor from the alternative provider"
  -- Read before any retry could repair an incomplete index.
  for cmd in initial :: remaining do
    let (jobset, key) := cmd.call.address
    checkLookup registry authority cmd (before.history (jobset, key))
    let some actual ← registry.lookup jobset key | throw (IO.userError "lost retained trigger")
    require ((before.history (jobset, key)).any (same actual)) "lookup changed the protected run"
  require (← (registry.lookup scope fresh).map Option.isNone) "invented a fresh registration"
  let #[(key, tailRun)] ← registry.page scope cursor.toUInt64 2
    | throw (IO.userError "resumed page crossed the peer scope")
  require (key == next && same second tailRun) "resumed page lost the second trigger"
  checkLatest registry next second
  -- Reverse SQL scope order, include a miss, and request one ordered history twice.
  let scopes := #[peer, ByteArray.mk #[255], scope, scope]
  let inventory ← registry.inventoryScopes scopes
  require (inventory.map Prod.fst == scopes) "multi-scope inventory changed the requested scope order"
  for (key, rows) in inventory do
    let expected := AllocationHistory.rows allocation (initial :: remaining) key
    require (rows.toList.isEqv expected fun (t, r) (k, v) => t == k && same r v)
      "multi-scope inventory changed the scoped history"
  let mut model := before
  let continuation : List Command := [
    ⟨⟨(scope, trigger), request⟩, binding.push 3⟩,
    ⟨⟨(scope, trigger), request.push 1⟩, binding⟩,
    ⟨⟨(scope, fresh), request⟩, binding.push 3⟩,
    ⟨⟨(peer, fresh), request⟩, binding⟩]
  for cmd in continuation do
    let (expected, after) := AllocationHistory.register allocation model cmd
    let call := Grpc.registerHandler authority registry
    let (_, rejected) ← call (registerBody (authority.push 0) cmd)
    require (rejected.code == .failedPrecondition) "wrong listener identity was admitted"
    let (body, status) ← call (registerBody authority cmd)
    -- Keep the wire oracle independent of the callback's method interpretation.
    let encode := encodeReply authority cmd.call.address.1
    let encoded ← IO.ofExcept (match expected with
      | .accepted run => encode .accepted #[(cmd.call.address.2, run)]
      | .replayed run => encode .replayed #[(cmd.call.address.2, run)]
      | .conflict => encode .conflict #[]
      | .exhausted => encode .exhausted #[])
    require (status.code == .ok && body == encoded) "listener reply diverged from reserved history"
    checkLookup registry authority cmd (after.history cmd.call.address)
    match expected, ← register registry cmd with
    | .accepted a, .replayed b | .replayed a, .replayed b =>
      require (same a b) "changed registration receipt"
    | .exhausted, .exhausted | .conflict, .conflict => pure ()
    | _, _ => throw (IO.userError "retry diverged from reserved history")
    if cmd.call.address == (scope, trigger) then checkLatest registry next second
    model := after
  let some last := model.history (scope, fresh) | throw (IO.userError "missing fresh model run")
  checkLatest registry fresh last
  require (← (registry.lookup peer fresh).map Option.isNone) "exhausted trigger became visible"
  let rows ← registry.inventory scope
  require (rows.size == 3 && [(trigger, original), (next, second), (fresh, last)].all
    (fun (t, r) => rows.any (fun (k, v) => k == t && same r v))) "inventory changed the scoped history"
  let #[(k, a), (l, b)] ← registry.page scope cursor.toUInt64 3
    | throw (IO.userError "fresh trigger did not extend the resumed page")
  require (k == next && same second a && l == fresh && same last b) "wrong exclusive suffix"

-- Exercise the assigned callback against an actual SQL read. An interrupted
-- transaction and a foreign scope must not masquerade as empty pages.
private def checkAssignedPage (execute : Hydra.Sql.Postgres.Transaction) (pin : Assignment)
    (seed : Bool) : IO Unit := do
  let calls ← IO.mkRef (#[] : Array (String × Bool))
  let failRead ← IO.mkRef false
  let registry ← PostgresJobsetRunRegistry.recoverAssigned (fun sql ro => do
    calls.modify (·.push (sql, ro))
    execute (if ← failRead.get then sql ++ "SELECT 1/0;" else sql) ro) pin
  calls.set #[]
  let page := Grpc.methodCallback pin.binding (Grpc.restrictScopes (· == scope) registry) .page
  let read := fun job after limit =>
    page #[encodeCommand pin.binding job (.page after limit)]
  let cursor := pin.allocation.first.toUInt64
  let query := PostgresJobsetRunRegistry.Transfer.pageQuery pin scope
  let encode := fun rows => IO.ofExcept (encodeReply pin.binding scope Grpc.Result.observed rows)
  let second : Receipt := ⟨request, binding.push 2, ⟨cursor + 2, 0⟩⟩
  let last : Receipt := ⟨request, binding.push 3, ⟨cursor + 3, 0⟩⟩
  let prefixRows := #[(trigger.push 0, second)]
  let suffixRows := if seed then #[] else #[(trigger.push 1, last)]
  let check := fun after width expected => do
    let (body, status) ← read scope after width
    require ((← calls.get) == #[(query after (min width Grpc.maxPageSize), true)])
      "assigned page changed the policy, scope, cursor, read mode or effective cap"
    require (status.code == .ok && body == (← encode expected))
      "assigned page omitted or changed a row in the ordered slice"
    calls.set #[]
  check cursor 900 (prefixRows ++ suffixRows)
  check cursor 1 prefixRows
  -- The same cursor observes the empty suffix and then its extension.
  check (cursor + 2) 1 suffixRows
  failRead.set true
  for (after, width) in [(cursor, 0), (maximum.toUInt64, 1), ((maximum + 1).toUInt64, 900)] do
    let (blank, status) ← read scope after width
    require (status.code == .ok && blank == (← encode #[])) "wrong static empty page"
  for width in [0, 900] do
    let (foreign, status) ← read (scope.push 0) cursor width
    require (foreign.isEmpty && status.code == .unavailable) "foreign page bypassed the scope guard"
  require (← calls.get).isEmpty "a foreign or statically empty read queried the backend"
  let (lost, status) ← read scope cursor 900
  require (lost.isEmpty && status.code == .unavailable && (← calls.get) == #[(query cursor Grpc.maxPageSize, true)])
    "an aborted page looked like an exhausted cursor"

-- Check row boundaries and the first diagnostic even for an unrequested scope.
private def checkBatchRows : IO Unit := do
  let parse := JobsetRunRegistrySql.parseMultiScopeInventory "SQLite" #[ByteArray.empty]
  let #[(_, #[(key, run)])] ← parse " :1::\n \nff " | throw (IO.userError "empty payload changed the inventory")
  require (key.isEmpty && run.attempt == ⟨1, 0⟩) "wrong empty trigger or attempt"
  for (raw, expected) in [("FF \nbad", "invalid scope hex from SQLite"),
      ("gg  bad", "invalid multi-scope inventory row from SQLite"),
      ("ff 00:x:ZZ:00\nbad", "invalid blob from SQL jobset run registry"),
      (" :1::\n", "invalid multi-scope inventory row from SQLite")] do
    rejectWith (parse raw) (fun e => e.toString == expected) "wrong inventory diagnostic"

private def alternatives (seed : Bool) (psql sqlite database : String) : IO Unit := do
  let allocation ← assigned "test" #[⟨"test", maximum - 3, maximum⟩]
  let execute := Hydra.Sql.Postgres.transactionOn {
    cmd := psql, args := #["--dbname", "trigger_alternative"] }
  let db := database ++ ".alternative"
  let ledger := String.ofList (List.replicate 64 'a')
  let policy := fun slots => (⟨ledger, Lean.Json.mkObj [("pool", Lean.toJson "shared"),
    ("authority", Lean.toJson "worker"), ("slots", Lean.toJson (slots : Nat))]⟩ : AdmissionPolicy)
  let assigned ← IO.ofExcept (Assignment.qualified allocation (policy 1))
  let changed ← IO.ofExcept (Assignment.qualified allocation (policy 2))
  if seed then
    refused (PostgresJobsetRunRegistry.recoverAssigned execute assigned) "bootstrapped missing history"
    discard (PostgresJobsetRunRegistry.openAssigned execute assigned)
    discard (SQLiteJobsetRunRegistry.openAssigned sqlite db assigned)
  let pg ← PostgresJobsetRunRegistry.recoverAssigned execute assigned
  let localDb ← SQLiteJobsetRunRegistry.recoverAssigned sqlite db assigned
  -- A failed backend read must not be encoded as a missing trigger.
  let broken := { pg with lookup := fun _ _ => throw (IO.userError "interrupted lookup") }
  let (body, status) ← Grpc.methodCallback assigned.binding broken .lookup
    #[encodeCommand assigned.binding scope (.lookup trigger)]
  require (body.isEmpty && status.code == .unavailable) "an interrupted lookup returned absence"
  let p := database ++ ".pg-cursor"
  let s := database ++ ".sqlite-cursor"
  compareHistory pg assigned.binding allocation seed p s
  checkAssignedPage execute assigned seed
  compareHistory localDb assigned.binding allocation seed s p
  refused (PostgresJobsetRunRegistry.openAssigned execute changed) "PostgreSQL changed quota on active work"
  refused (SQLiteJobsetRunRegistry.openAssigned sqlite db changed) "SQLite changed quota on active work"
  refused (PostgresJobsetRunRegistry.openWithRange execute allocation) "PostgreSQL dropped admission policy"
  refused (SQLiteJobsetRunRegistry.openWithRange sqlite db allocation) "SQLite dropped admission policy"

def main (args : List String) : IO Unit := do
  let [phase, psql, sqlite, database] := args
    | throw (IO.userError "expected seed|recover PSQL SQLITE DATABASE")
  require (phase == "seed" || phase == "recover") "unknown phase"
  checkBatchRows
  if phase == "seed" then checkUsed psql
  let tx := Hydra.Sql.Postgres.transactionOn { cmd := psql }
  checkOwner "postgres" (PostgresJobsetRunRegistry.openWith tx)
    (PostgresJobsetRunRegistry.openWithRange tx) (phase == "seed") (rollback psql)
  checkOwner "sqlite" (SQLiteJobsetRunRegistry.openRegistry sqlite database)
    (SQLiteJobsetRunRegistry.openWithRange sqlite database) (phase == "seed")
  alternatives (phase == "seed") psql sqlite database
  IO.println s!"{phase}: reserved trigger alternatives agreed with the same serial history"
  IO.println s!"{phase}: independent PostgreSQL and SQLite invocation ranges retained exact exhausted retries"
