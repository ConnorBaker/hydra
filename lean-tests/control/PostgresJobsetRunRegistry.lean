import HydraRegistryPostgres.JobsetRunRegistry

open Hydra.Controller Hydra.Controller.JobsetRunRegistry

private abbrev BytesRun := Run ByteArray ByteArray
private abbrev BytesRegistry := Registry ByteArray ByteArray ByteArray ByteArray

private def scope := ByteArray.mk (Array.replicate 8192 255)
private def peerScope := scope.push 0
private def trigger := ByteArray.mk (Array.replicate 8192 0)
private def request := "original request".toUTF8
private def alternative := "different request".toUTF8
private def firstBinding := ByteArray.mk #[0, 255, 10, 58, 39]
private def secondBinding := "a different candidate after input resolution".toUTF8

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def sameRun (left right : BytesRun) : Bool :=
  left.attempt == right.attempt && left.request.data == right.request.data && left.binding.data == right.binding.data

private def concurrently {A B : Type} (first : IO A) (second : IO B) : IO (A × B) := do
  let firstTask ← IO.asTask (prio := .dedicated) first
  let secondTask ← IO.asTask (prio := .dedicated) second
  let firstResult ← IO.wait firstTask
  let secondResult ← IO.wait secondTask
  return (← IO.ofExcept firstResult, ← IO.ofExcept secondResult)

private def verifyExactReplay (left right : BytesRegistry) : IO BytesRun := do
  let (one, two) ← concurrently (left.ensure scope trigger request firstBinding)
    (right.ensure scope trigger request secondBinding)
  let accepted ← match one, two with
    | .accepted run, .replayed recovered => do
      require (run.binding.data == firstBinding.data && sameRun run recovered) "missed the first caller's binding"
      pure run
    | .replayed recovered, .accepted run => do
      require (run.binding.data == secondBinding.data && sameRun run recovered) "missed the second caller's binding"
      pure run
    | _, _ => throw (IO.userError "expected one new registration and one exact replay")
  let some (storedTrigger, latest) ← right.latest scope
    | throw (IO.userError "expected the accepted trigger in the latest observation")
  require (storedTrigger.data == trigger.data && sameRun latest accepted) "latest changed the original registration"
  return accepted

private def verifyConflict (left right : BytesRegistry) : IO Unit := do
  let competing := "competing request identity".toUTF8
  let (one, two) ← concurrently (left.ensure scope competing request firstBinding)
    (right.ensure scope competing alternative secondBinding)
  let winner ← match one, two with
    | .accepted run, .conflict => pure run
    | .conflict, .accepted run => pure run
    | _, _ => throw (IO.userError "same trigger with different requests must admit exactly one")
  let some observed ← right.lookup scope competing | throw (IO.userError "missing the race winner")
  require (sameRun winner observed) "the conflicting request changed the accepted payload"

private def verifyFreshOrder (left right : BytesRegistry) (previous : BytesRun) : IO Unit := do
  let a := "fresh A".toUTF8
  let b := "fresh B".toUTF8
  let (first, second) ← concurrently (left.ensure scope a request firstBinding)
    (right.ensure scope b request firstBinding)
  let (.accepted first, .accepted second) := (first, second)
    | throw (IO.userError "independent fresh trigger identities were not both accepted")
  require (first.attempt != second.attempt) "independent triggers received the same invocation"
  let .replayed recovered ← right.ensure scope trigger request (ByteArray.mk #[111])
    | throw (IO.userError "could not replay the oldest trigger after accepting newer ones")
  require (sameRun recovered previous) "old trigger lost its original binding"
  let some (storedTrigger, latest) ← left.latest scope | throw (IO.userError "latest observation is missing")
  let (expectedTrigger, expected) := if first.attempt.invocation < second.attempt.invocation
    then (b, second) else (a, first)
  require (storedTrigger.data == expectedTrigger.data && sameRun latest expected)
    "latest disagreed with the order of committed fresh registrations"
  let entries ← right.inventory scope
  require (entries.size == 4 && entries.any fun (token, run) => token.data == trigger.data && sameRun run previous)
    "scoped inventory omitted duplicate-free registrations or changed their data"
  let .accepted peer ← right.ensure peerScope trigger request firstBinding
    | throw (IO.userError "another scope could not reuse the trigger identity")
  require (peer.attempt != previous.attempt) "scopes reused an evaluator invocation"
  let some (peerTrigger, peerLatest) ← left.latest peerScope | throw (IO.userError "missing peer scope")
  require (peerTrigger.data == trigger.data && sameRun peerLatest peer) "latest selection leaked across jobset scopes"
  let #[(firstTrigger, firstPage)] ← left.page scope 0 1
    | throw (IO.userError "expected one earliest retained run")
  require (firstTrigger.data == trigger.data && sameRun firstPage previous) "first page changed the oldest receipt"
  let tail ← right.page scope firstPage.attempt.invocation 3
  require (tail.size == 3 && (tail.map (·.2.attempt)) == ((entries.extract 1 4).map (·.2.attempt)))
    "exclusive pages changed the committed scoped order"
  require (← (right.page scope latest.attempt.invocation 1).map Array.isEmpty)
    "the tail crossed into the peer scope"
  require (← (right.page scope 0 0).map Array.isEmpty) "zero limit returned a run"

private def runRaces (psql : System.FilePath) : IO Unit := do
  let tx := Hydra.Sql.Postgres.transactionOn { cmd := psql.toString }
  let (left, right) ← concurrently (PostgresJobsetRunRegistry.openWith tx)
    (PostgresJobsetRunRegistry.openWith tx)
  require (← (left.latest scope).map Option.isNone) "an empty registry reported a latest run"
  let previous ← verifyExactReplay left right
  verifyConflict left right
  verifyFreshOrder left right previous
  IO.println "PostgreSQL controllers preserved exact and conflicting registrations, independent IDs, and latest order"

private def verifyExhaustion (psql : System.FilePath) : IO Unit := do
  let registry ← PostgresJobsetRunRegistry.openWith (Hydra.Sql.Postgres.transactionOn { cmd := psql.toString })
  let .exhausted ← registry.ensure scope "last ID consumed".toUTF8 request firstBinding
    | throw (IO.userError "exhaustion did not preserve the invocation namespace")
  let some stored ← registry.lookup scope trigger | throw (IO.userError "exhaustion lost an existing trigger")
  let .replayed recovered ← registry.ensure scope trigger request secondBinding
    | throw (IO.userError "exhaustion prevented an exact retry")
  require (sameRun stored recovered) "exhaustion changed the original receipt"

def main : List String → IO Unit
  | ["races", psql] => runRaces psql
  | ["exhausted", psql] => verifyExhaustion psql
  | _ => throw (IO.userError "expected races|exhausted PSQL")
