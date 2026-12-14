import HydraEvaluationShards.ShardAuthority.SQLite
import HydraRegistrySql.SQLiteRealizationRegistration

open Hydra.Controller.ShardAuthority.SQLite

private def parent : Parent :=
  ⟨"evaluation after accepting a request", "immutable input + evaluation context",
    ⟨"root", "early,left,right"⟩⟩

private def assignment : Assignment := ⟨1, "original worker"⟩

private def successors : Array Obligation := #[⟨"left", "left"⟩, ⟨"right", "right"⟩]

private def settle : Command :=
  .settle parent.root.id assignment "early" "drained and certified early" successors

private def verify : CheckSettlement := fun bound original claim covered evidence children =>
  pure (bound == parent && original == parent.root && claim == assignment && covered == "early" &&
    evidence == "drained and certified early" && children == successors)

private abbrev Intent :=
  Hydra.Realization.Registration.Intent Hydra.Evaluator.Journal.Attempt (List String) String ByteArray

private abbrev EarlyRegistry :=
  Hydra.Controller.RealizationHandoff.Registry Hydra.Evaluator.Journal.Attempt (List String) String ByteArray

-- The earlier registration uses the parent run as its logical identity.
-- Its evidence keeps the child and ordinal that supplied the early report.
private def early : Intent :=
  ⟨⟨⟨77, 0⟩, ["early"], "debug"⟩, 4, "origin worker / exact child attempt and report".toUTF8⟩

private def getRegistry (sqlite database : String) : IO Registry :=
  openRegistry ⟨sqlite⟩ ⟨database⟩ verify

private def getEarlyRegistry (sqlite database : String) : IO EarlyRegistry :=
  Hydra.Controller.SQLiteRealizationRegistration.openRegistration ⟨sqlite⟩ ⟨database⟩ 850 900

private def checkEarly (registry : EarlyRegistry) : IO Unit := do
  let #[(recorded, key)] ← registry.observe
    | throw (IO.userError "expected exactly one already accepted early output")
  unless key == ⟨850, 0⟩ && recorded.origin == early.origin && recorded.ordinal == early.ordinal &&
      recorded.evidence.data == early.evidence.data do
    throw (IO.userError "the early output's logical key or original attribution changed")

private def checkOldFrontier (registry : Registry) : IO Unit := do
  let some observed ← registry.snapshot parent.id
    | throw (IO.userError "parent disappeared while settlement was uncommitted")
  let expected : Entry := ⟨parent.root, none, assignment.epoch, some assignment.worker, none⟩
  unless observed.parent == parent && observed.entries == #[expected] do
    throw (IO.userError s!"reader saw a partial or uncommitted settlement: {repr observed}")

private def seed (sqlite database : String) : IO Unit := do
  let registry ← getRegistry sqlite database
  unless (← registry.ensure parent) == .created do
    throw (IO.userError "fresh parent did not register")
  unless (← registry.submit parent.id "claim-root" (.claim parent.root.id 0 assignment.worker))
      == .recorded (.assigned assignment) do
    throw (IO.userError "fresh shard did not receive the expected assignment")
  let registered ← getEarlyRegistry sqlite database
  unless (← registered.ensure early) == .registered ⟨850, 0⟩ do
    throw (IO.userError "early selected work was not registered")

private def observe (sqlite database ready gate : String) : IO Unit := do
  let registry ← getRegistry sqlite database
  let registered ← getEarlyRegistry sqlite database
  IO.FS.writeFile ⟨ready⟩ "ready\n"
  let gate : System.FilePath := ⟨gate⟩
  for _ in [0:2500] do
    if ← gate.pathExists then
      checkOldFrontier registry
      checkEarly registered
      return
    IO.sleep 10
  throw (IO.userError "timed out waiting for the transaction cut")

private def recover (sqlite database operation : String) : IO Unit := do
  let registry ← getRegistry sqlite database
  let registered ← getEarlyRegistry sqlite database
  checkOldFrontier registry
  checkEarly registered
  unless (← registry.submit parent.id operation settle) == .recorded .settled do
    throw (IO.userError "a receipt survived rollback or the exact retry did not commit")
  unless (← registry.submit parent.id operation settle) == .replayed .settled do
    throw (IO.userError "the committed settlement did not replay")
  unless (← registry.submit parent.id operation
      (.settle parent.root.id assignment "early" "different evidence" successors)) == .conflict do
    throw (IO.userError "a changed request replayed a historical settlement")
  let some observed ← registry.snapshot parent.id
    | throw (IO.userError "parent disappeared after settlement commit")
  let root : Entry := ⟨parent.root, none, assignment.epoch, some assignment.worker, some settle⟩
  let expected := successors.map fun child => (⟨child, some parent.root.id, 0, none, none⟩ : Entry)
  unless observed.parent == parent && observed.entries.size == expected.size + 1 &&
      observed.entries.contains root && expected.all observed.entries.contains do
    throw (IO.userError s!"expected the retired predecessor and every exact successor: {repr observed}")
  checkEarly registered
  unless (← registered.ensure early) == .registered ⟨850, 0⟩ do
    throw (IO.userError "replaying the earlier report acquired a different work identity")
  IO.println "Pre-commit controller loss preserved the original frontier and early intent. Exact retry committed both successors once."

def main : List String → IO Unit
  | ["seed", sqlite, database] => seed sqlite database
  | ["observe", sqlite, database, ready, gate] => observe sqlite database ready gate
  | ["settle", sqlite, database, operation] => do
    let registry ← getRegistry sqlite database
    discard (registry.submit parent.id operation settle)
    throw (IO.userError "expected the supervisor to interrupt settlement before COMMIT")
  | ["recover", sqlite, database, operation] => recover sqlite database operation
  | _ => throw (IO.userError "expected seed, observe, settle, or recover")
