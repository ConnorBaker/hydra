import HydraRegistryLaws.Protocol.JobsetRegistration.AllocationHistory
import HydraRegistryPostgres.JobsetRunRegistry
import HydraRegistrySQLite.JobsetRunRegistry

open Hydra.Controller Hydra.Controller.JobsetRunRegistry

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

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def refused {α : Type} (call : IO α) (message : String) : IO Unit := do
  require (!(← call.toBaseIO).isOk) message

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
  let execute := Hydra.Completion.Postgres.transactionOn {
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
  let execute := Hydra.Completion.Postgres.transactionOn { cmd := psql }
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

private def compareHistory (registry : ByteRegistry) (allocation : Allocation)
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
    let .error (.userError "dropped acceptance") ← (register unreliable initial).toBaseIO
      | throw (IO.userError "expected a dropped acceptance")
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
    let some actual ← registry.lookup jobset key | throw (IO.userError "lost retained trigger")
    require ((before.history (jobset, key)).any (same actual)) "lookup changed the protected run"
  require (← (registry.lookup scope fresh).map Option.isNone) "invented a fresh registration"
  let #[(key, tailRun)] ← registry.page scope cursor.toUInt64 2
    | throw (IO.userError "resumed page crossed the peer scope")
  require (key == next && same second tailRun) "resumed page lost the second trigger"
  checkLatest registry next second
  let mut model := before
  let continuation : List Command := [
    ⟨⟨(scope, trigger), request⟩, binding.push 3⟩,
    ⟨⟨(scope, trigger), request.push 1⟩, binding⟩,
    ⟨⟨(scope, fresh), request⟩, binding.push 3⟩,
    ⟨⟨(peer, fresh), request⟩, binding⟩]
  for cmd in continuation do
    let (expected, after) := AllocationHistory.register allocation model cmd
    match expected, ← register registry cmd with
    | .accepted a, .accepted b | .replayed a, .replayed b =>
      require (same a b) "changed registration receipt"
    | .exhausted, .exhausted | .conflict, .conflict => pure ()
    | _, _ => throw (IO.userError "registration diverged from reserved history")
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

private def alternatives (seed : Bool) (psql sqlite database : String) : IO Unit := do
  let allocation ← assigned "test" #[⟨"test", maximum - 3, maximum⟩]
  let execute := Hydra.Completion.Postgres.transactionOn {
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
  let p := database ++ ".pg-cursor"
  let s := database ++ ".sqlite-cursor"
  compareHistory pg allocation seed p s
  compareHistory localDb allocation seed s p
  refused (PostgresJobsetRunRegistry.openAssigned execute changed) "PostgreSQL changed quota on active work"
  refused (SQLiteJobsetRunRegistry.openAssigned sqlite db changed) "SQLite changed quota on active work"
  refused (PostgresJobsetRunRegistry.openWithRange execute allocation) "PostgreSQL dropped admission policy"
  refused (SQLiteJobsetRunRegistry.openWithRange sqlite db allocation) "SQLite dropped admission policy"

def main (args : List String) : IO Unit := do
  let [phase, psql, sqlite, database] := args
    | throw (IO.userError "expected seed|recover PSQL SQLITE DATABASE")
  require (phase == "seed" || phase == "recover") "unknown phase"
  if phase == "seed" then checkUsed psql
  checkOwner "postgres" (PostgresJobsetRunRegistry.openRegistry psql)
    (PostgresJobsetRunRegistry.openRegistryWithRange psql) (phase == "seed") (rollback psql)
  checkOwner "sqlite" (SQLiteJobsetRunRegistry.openRegistry sqlite database)
    (SQLiteJobsetRunRegistry.openWithRange sqlite database) (phase == "seed")
  alternatives (phase == "seed") psql sqlite database
  IO.println s!"{phase}: reserved trigger alternatives agreed with the same serial history"
  IO.println s!"{phase}: independent PostgreSQL and SQLite invocation ranges retained exact exhausted retries"
