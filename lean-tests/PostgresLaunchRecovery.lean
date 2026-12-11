import Hydra.Agent.ExecutionAuthority
import Hydra.Agent.RecoveryPostgres
import Hydra.Completion.ReservedPostgres

open Hydra.Agent.ExecutionAuthority Hydra.Agent.Recovery Hydra.Completion

private abbrev Attempt := Handle UInt64 UInt64 String
private abbrev Managed := ManagedJournal UInt64 UInt64 String

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def pool := "hosted:launches"
private def slots : UInt64 := 3
private def descriptor := "exact 'request':\n|\x00"
private def boundary := "shared 'execution':\n|\x00"

private def original : Attempt := ⟨⟨1, 1⟩, ⟨1, 9, 0, descriptor⟩⟩
private def racing : Attempt := ⟨⟨2, 1⟩, original.dispatch⟩
private def abandoned : Attempt := ⟨⟨3, 1⟩, original.dispatch⟩

private def identity (attempt : Attempt) : ExecutionIdentity :=
  ⟨boundary, s!"{attempt.key.request}:{attempt.key.generation}:{attempt.dispatch.assignment}"⟩

private def managed (journal : Hydra.Agent.Recovery.Journal UInt64 UInt64 String) : IO Managed :=
  match journal.managed with
  | some managed => pure managed
  | none => throw (IO.userError "expected a managed PostgreSQL journal")

private def grant (store : ReservedStore) (attempt : Attempt)
    (expected : Option Authorized.Assignment := none) : IO Unit := do
  let dispatch := attempt.dispatch
  store.reserve attempt.key
  require ((← store.grant attempt.key dispatch.operation ⟨dispatch.claimant, expected, dispatch.descriptor⟩) =
    .grant (.recorded (.granted dispatch.assignment))) "expected an exact held grant"

private def race (store : ReservedStore) (journal : Hydra.Agent.Recovery.Journal UInt64 UInt64 String) :
    IO Unit := do
  let journal' ← managed journal
  grant store racing
  let start ← IO.Promise.new (α := Unit)
  let first ← IO.asTask (prio := .dedicated)
    (IO.wait start.result! *> journal'.claim racing.key racing.dispatch (identity racing))
  let second ← IO.asTask (prio := .dedicated)
    (IO.wait start.result! *> journal'.claim racing.key racing.dispatch (identity racing))
  start.resolve ()
  let replies ← (·, ·) <$> IO.ofExcept (← IO.wait first) <*> IO.ofExcept (← IO.wait second)
  require (replies = (.acquired, .alreadyClaimed) ∨ replies = (.alreadyClaimed, .acquired))
    "two independent transactions did not consume the permission exactly once"
  let current ← journal'.retireUnsettled racing.key racing.dispatch (identity racing)
  require (current = false) "background recovery retired a current unrevoked grant"

private def seed (executable : System.FilePath) : IO Unit := do
  let (store, journal) ← Hydra.Agent.RecoveryPostgres.openStore executable pool slots
  let plain ← ReservedPostgres.openStore executable pool slots
  grant store original
  require ((← plain.read original.key) = .unknown) "ordinary reserved store accessed launch history"
  let closed ← (store.release original.key original.dispatch.assignment).toBaseIO
  require (!closed.isOk) "release bypassed durable launch closure"
  require ((← journal.claim original.key original.dispatch) = .refused)
    "an unmanaged call consumed a permission without a recoverable occurrence"
  let journal' ← managed journal
  let wrong := { original.dispatch with descriptor := "other descriptor" }
  require ((← journal'.claim original.key wrong (identity original)) = .refused)
    "mismatched work descriptor acquired the held slot"
  race store journal
  grant store abandoned
  let conflict ← (journal'.claim abandoned.key abandoned.dispatch (identity racing)).toBaseIO
  require (!conflict.isOk) "another grant acquired the same physical occurrence"
  require ((← journal.read abandoned.key abandoned.dispatch) = .unrecorded)
    "a failed occurrence claim consumed another slot's permission"
  require ((← journal.retire abandoned.key abandoned.dispatch) = .unused)
    "unused retirement did not close the launch permission"
  require ((← journal'.claim abandoned.key abandoned.dispatch (identity abandoned)) = .refused)
    "a delayed claim stepped around the retirement tombstone"
  require (← store.release abandoned.key abandoned.dispatch.assignment) "unused hold did not settle"

private def loseReply (executable : System.FilePath) : IO Unit := do
  let (_, journal) ← Hydra.Agent.RecoveryPostgres.openStore executable pool slots
  let journal' ← managed journal
  let unobserved ← (journal'.claim original.key original.dispatch (identity original)).toBaseIO
  require (!unobserved.isOk) "fixture did not lose the committed claim reply"

private def recover (executable : System.FilePath) : IO Unit := do
  let (store, journal) ← Hydra.Agent.RecoveryPostgres.openStore executable pool slots
  let journal' ← managed journal
  let exact := identity original
  let receipt : Quiescence := ⟨exact, "checked closed and drained:\n|\x00"⟩
  require ((← journal'.claim original.key original.dispatch exact) = .alreadyClaimed)
    "restart or lost reply reissued launch permission"
  let current ← journal'.unsettled boundary
  require (current.size = 2 ∧ current.any (·.occurrence == exact.occurrence))
    "a cold process could not reconstruct the held managed occurrences"
  let installed ← journal'.recordQuiet original.key original.dispatch receipt
  require (installed = false) "evidence was accepted before retirement"
  let replacement : Attempt := {
    original with dispatch := { original.dispatch with operation := 2, assignment := 1 } }
  grant store replacement (some original.dispatch.assignment)
  require (← journal'.retireUnsettled original.key original.dispatch exact)
    "authority could not retire the superseded exact claim"
  require ((← journal'.claim original.key original.dispatch exact) = .refused)
    "superseded and retired grant rearmed launch permission"
  let ambiguous ← (store.release original.key original.dispatch.assignment).toBaseIO
  require (!ambiguous.isOk) "retiring an uncertain claim released capacity without evidence"
  let wrong ← journal'.recordQuiet original.key original.dispatch { receipt with identity := identity racing }
  require (wrong = false) "evidence for another occurrence closed the original claim"
  require (← journal'.recordQuiet original.key original.dispatch receipt)
    "exact positive evidence was refused"
  let contradictory ← journal'.recordQuiet original.key original.dispatch { receipt with evidence := "changed" }
  require (contradictory = false) "a different receipt replaced the first settlement evidence"
  let backend : ManagedExecution UInt64 UInt64 String Unit := {
    scope := boundary
    occurrence := fun attempt => (identity attempt).occurrence
    execute := fun _ _ => throw (IO.userError "a recovering worker launched again")
    quiesce := fun _ _ => throw (IO.userError "a recovering worker repeated retained evidence")
  }
  let worker ← openManagedWorker store journal backend
  require ((← worker.bind original) = .bound) "cold worker could not recover the exact occurrence"
  require ((← worker.settle original) = .settled true) "retained evidence did not settle the exact hold"
  require ((← worker.settle original) = .settled false) "replayed settlement changed capacity"
  let held ← store.held
  require (held.contains (replacement.key, replacement.dispatch.assignment) &&
    held.contains (racing.key, racing.dispatch.assignment) && held.size = 2)
    "settlement disturbed another assignment"
  IO.println "PostgreSQL launch claims, retirement, and exact settlement survived writer restart."

def main (args : List String) : IO Unit := do
  let [phase, executable] := args | throw (IO.userError "expected seed|lose-reply|recover PSQL")
  let executable := System.FilePath.mk executable
  match phase with
  | "seed" => seed executable
  | "lose-reply" => loseReply executable
  | "recover" => recover executable
  | _ => throw (IO.userError "unknown PostgreSQL launch fixture phase")
