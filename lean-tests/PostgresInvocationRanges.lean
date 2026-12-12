import Hydra.Controller.PostgresJobsetRunRegistry
import Hydra.Controller.SQLiteJobsetRunRegistry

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

def main (args : List String) : IO Unit := do
  let [phase, psql, sqlite, database] := args
    | throw (IO.userError "expected seed|recover PSQL SQLITE DATABASE")
  require (phase == "seed" || phase == "recover") "unknown phase"
  if phase == "seed" then checkUsed psql
  checkOwner "postgres" (PostgresJobsetRunRegistry.openRegistry psql)
    (PostgresJobsetRunRegistry.openRegistryWithRange psql) (phase == "seed") (rollback psql)
  checkOwner "sqlite" (SQLiteJobsetRunRegistry.openRegistry sqlite database)
    (SQLiteJobsetRunRegistry.openWithRange sqlite database) (phase == "seed")
  IO.println s!"{phase}: independent PostgreSQL and SQLite invocation ranges retained exact exhausted retries"
