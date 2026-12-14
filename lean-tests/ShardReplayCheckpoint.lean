import HydraEvaluationShards.ShardAuthority.Sealing
import HydraEvaluationSQLite.Journal

open Hydra.Controller.ShardAuthority
open Hydra.Evaluator

private def parent : SQLite.Parent := ⟨"checked parent", "immutable input", ⟨"scope", "a,z"⟩⟩
private def attempt : Journal.Attempt := ⟨70, 12⟩
private def source : ByteArray := "exact settled profile".toUTF8
private def identity := JournalBinding.Identity.ofAttempt "journal" attempt "origin" source
private def assignment : SQLite.Assignment := ⟨1, identity.worker⟩
private def settlement : SQLite.Command := .settle parent.root.id assignment "a,z" "terminal" #[]
private def request : ReplayCheckpoint.Request := ⟨parent, parent.root, assignment, settlement, "projection v1"⟩
private def terminal : ByteArray := "completed".toUTF8
private def events := #["a".toUTF8, "unrelated advisory".toUTF8, "z".toUTF8]

private def marker (value : ByteArray) : Option String :=
  if value == terminal then some "completed" else none

private def inspect (value : ByteArray) : Option (Option (List String × String)) := do
  let name ← String.fromUTF8? value
  if name == "unrelated advisory" then some none else
    if name == "a" || name == "z" then some (some ([name], s!"fact-{name}")) else none

private abbrev Producer := Journal.Store ByteArray ByteArray ByteArray
private abbrev Reader := Journal.Reader ByteArray ByteArray ByteArray

private def resolve (reader : Reader) (requested : JournalBinding.Identity) : IO (Option Reader) :=
  pure (if identity == requested then some reader else none)

private def check (condition : Bool) (failure : String) : IO Unit := do
  unless condition do throw (IO.userError failure)

private def openAuthority (sqlite database : System.FilePath) : IO SQLite.Registry :=
  SQLite.openRegistry sqlite database (fun _ _ _ _ _ _ => pure true) (some fun _ _ => pure true)

private def recordReads (reader : Reader) (reads : IO.Ref (Array (Nat × Nat))) : Reader :=
  ⟨fun requested ordinal limit => do
    reads.modify (·.push (ordinal, limit))
    reader.readPage requested ordinal limit⟩

private def seed (sqlite database : System.FilePath) : IO Unit := do
  let authority ← openAuthority sqlite database
  let producer : Producer ← SQLiteJournal.openJournal sqlite database
  check ((← authority.ensure parent) == .created) "could not create the exact parent"
  check ((← authority.submit parent.id "claim" (.claim parent.root.id 0 assignment.worker)) ==
      .recorded (.assigned assignment)) "could not claim the checkpoint producer"
  check ((← producer.begin attempt source) == .created) "could not bind the exact journal"
  for (event, ordinal) in events.zipIdx do
    check ((← producer.append attempt ordinal event) == .appended) "could not append the report"
    if let some (some (name, fact)) := inspect event then
      let report := ⟨parent, parent.root.id, assignment, ordinal, name, fact⟩
      check ((← authority.acceptReport report) == .recorded report) "could not retain the positive"
  check ((← producer.«seal» attempt ⟨events.size, terminal⟩) == .sealed) "could not seal the producer"
  check ((← authority.submit parent.id "settle" settlement) == .recorded .settled) "could not retire the scope"
  let store ← ReplayCheckpoint.openSQLite sqlite database
  let .paused progress ← store.verify request (resolve producer.reader) marker inspect 1 1
    | throw (IO.userError "the first bounded prefix was not checkpointed")
  check (progress == ⟨1, 3⟩) "the first checkpoint changed the journal extent"

private def resume (sqlite database : System.FilePath) : IO Unit := do
  let producer : Producer ← SQLiteJournal.openJournal sqlite database
  let store ← ReplayCheckpoint.openSQLite sqlite database
  let wrong := ⟨fun key ordinal limit => do
    let .page page ← producer.reader.readPage key ordinal limit | return .unknown
    return .page { page with source := "another source".toUTF8 }⟩
  let .unavailable ← store.verify request (resolve wrong) marker inspect 1 1
    | throw (IO.userError "a changed source resumed the checkpoint")
  let wrongMarker := ⟨fun key ordinal limit => do
    let .page page ← producer.reader.readPage key ordinal limit | return .unknown
    return .page { page with terminal := some ⟨4, terminal⟩ }⟩
  let .unavailable ← store.verify request (resolve wrongMarker) marker inspect 1 1
    | throw (IO.userError "a changed terminal count resumed the checkpoint")
  let .unavailable ← store.verify { request with policy := "another policy" }
      (resolve producer.reader) marker inspect 1 1
    | throw (IO.userError "a changed policy resumed the checkpoint")
  let .unavailable ← store.verify request (resolve producer.reader) marker
      (fun _ => some (some (["invented"], "missing from ledger"))) 1 1
    | throw (IO.userError "a positive missing from the frozen ledger advanced the checkpoint")
  let seen ← IO.mkRef (#[] : Array (Nat × Nat))
  let .paused progress ← store.verify request (resolve (recordReads producer.reader seen)) marker inspect 1 1
    | throw (IO.userError "the second bounded prefix was not checkpointed")
  check (progress == ⟨2, 3⟩ && (← seen.get) == #[(0, 1), (1, 1)])
    "the reopened checkpoint rescanned its prefix or skipped its next ordinal"

private def finish (sqlite database : System.FilePath) : IO Unit := do
  let producer : Producer ← SQLiteJournal.openJournal sqlite database
  let checkpoints ← ReplayCheckpoint.openSQLite sqlite database
  let .unavailable ← checkpoints.verify request (resolve producer.reader) marker (fun _ => some none) 1 1
    | throw (IO.userError "omitting a frozen positive advanced the checkpoint")
  let seen ← IO.mkRef (#[] : Array (Nat × Nat))
  let .verified done ← checkpoints.verify request (resolve (recordReads producer.reader seen)) marker inspect 1 1
    | throw (IO.userError "the last prefix did not produce exact child evidence")
  check ((← seen.get) == #[(0, 1), (2, 1)]) "the final bounded replay was not resumed"
  let compacted := ⟨fun key ordinal limit =>
    if ordinal == 0 then pure (.expired 1) else producer.reader.readPage key ordinal limit⟩
  let .unavailable ← checkpoints.verify request (resolve compacted) marker inspect 1 1
    | throw (IO.userError "a completed checkpoint survived an observed compacted prefix")
  let .unavailable ← checkpoints.verify request (fun _ => pure none) marker inspect 1 1
    | throw (IO.userError "a completed checkpoint supplied evidence while its route was unavailable")
  let some whole ← Sealing.replay (resolve producer.reader) parent parent.root assignment 2
      (fun rows observed => (marker observed).isSome && rows.all (fun row => (inspect row).isSome))
      (fun event => (inspect event).join)
    | throw (IO.userError "the original whole replay could not read the same journal")
  let sealer ← Sealing.openStore sqlite database fun observation => do
    let some child := observation.checkpointReplay done
      | throw (IO.userError "the completed checkpoint lost its exact parent")
    check (child.citation == whole.citation && child.positives == whole.positives)
      "bounded checkpointing disagrees with whole replay"
    return some ⟨"original root coverage", #[child]⟩
  let .sealed ⟨_, .succeeded coverage⟩ ← sealer.seal parent
    | throw (IO.userError "the checkpoint witness could not close the parent")
  check (coverage.children == #[whole.citation]) "the parent changed its exact checkpoint citation"
  IO.println "Three processes checked disjoint bounded page ranges and recovered the whole replay citation"

def main : List String → IO Unit
  | ["seed", sqlite, database] => seed ⟨sqlite⟩ ⟨database⟩
  | ["resume", sqlite, database] => resume ⟨sqlite⟩ ⟨database⟩
  | ["finish", sqlite, database] => finish ⟨sqlite⟩ ⟨database⟩
  | _ => throw (IO.userError "expected seed, resume, or finish followed by SQLite and database paths")
