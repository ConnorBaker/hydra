import HydraEvaluationShardSQLite.Sealing
import HydraEvaluationSQLite.Journal

open Hydra.Controller.ShardAuthority
open Hydra.Evaluator

private def parent : SQLite.Parent := ⟨"checked parent", "immutable input", ⟨"scope", "a,z"⟩⟩
private def attempt : Journal.Attempt := ⟨70, 12⟩
private def source : ByteArray := "exact settled profile".toUTF8
private def identity (id : JournalAuthority.Id) := JournalBinding.Identity.ofAttempt id.val attempt "origin" source
private def assignment (id : JournalAuthority.Id) : SQLite.Assignment := ⟨1, (identity id).worker⟩
private def settlement (id : JournalAuthority.Id) : SQLite.Command :=
  .settle parent.root.id (assignment id) "a,z" "terminal" #[]
private def request (id : JournalAuthority.Id) : ReplayCheckpoint.Request :=
  ⟨parent, parent.root, assignment id, settlement id, "projection v1"⟩
private def terminal : ByteArray := "completed".toUTF8
private def events := #["a".toUTF8, "unrelated advisory".toUTF8, "z".toUTF8]

private def marker (value : ByteArray) : Option String :=
  if value == terminal then some "completed" else none

private def inspect (value : ByteArray) : Option (Option (List String × String)) := do
  let name ← String.fromUTF8? value
  if name == "also a" then some (some (["a"], "fact-a")) else
  if name == "changed fact" then some (some (["a"], "changed")) else
  if name == "unrelated advisory" then some none else
    if name == "a" || name == "z" then some (some ([name], s!"fact-{name}")) else none

private abbrev Producer := Journal.Store ByteArray ByteArray ByteArray
private abbrev Reader := Journal.Reader ByteArray ByteArray ByteArray

private def resolve (id : JournalAuthority.Id) (reader : Reader)
    (requested : JournalBinding.Identity) : IO (Option Reader) :=
  pure (if identity id == requested then some reader else none)

private def check (condition : Bool) (failure : String) : IO Unit := do
  unless condition do throw (IO.userError failure)

private def openAuthority (sqlite database : System.FilePath) : IO SQLite.Registry :=
  SQLite.openRegistry sqlite database (fun _ _ _ _ _ _ => pure true) (some fun _ _ => pure true)

private def recordReads (reader : Reader) (reads : IO.Ref (Array (Nat × Nat))) : Reader :=
  ⟨fun requested ordinal limit => do
    reads.modify (·.push (ordinal, limit))
    reader.readPage requested ordinal limit⟩

-- A fork can serve a contradictory probe and then serve the original
-- journal again. Later pages must not erase the observed conflict.
private def rejectProbe (id : JournalAuthority.Id) (store : ReplayCheckpoint.Store)
    (reader : Reader) (budget : Nat) : IO Unit := do
  for value in ["changed fact", "z", "unrelated advisory", "invalid"] do
    let seen ← IO.mkRef false
    let fork : Reader := ⟨fun key ordinal limit => do
      let result ← reader.readPage key ordinal limit
      let .page page := result | return result
      if ← seen.get then return result
      seen.set true
      return .page { page with reports := #[⟨0, value.toUTF8⟩] }⟩
    let .unavailable ← store.verify (request id) (resolve id fork) marker inspect 1 budget
      | throw (IO.userError s!"accepted a contradictory first probe: {value}")

-- Retain the provisioned route independently from the producer database.
-- Reopening with an unrelated authority must fail before any probe.
private def reopen (sqlite database : System.FilePath) :
    IO ((id : JournalAuthority.Id) × SQLiteJournal.Protected id) := do
  let id ← IO.ofExcept (JournalAuthority.parse (← IO.FS.readFile (database.addExtension "authority")))
  let journal := database.addExtension "journal"
  let .error _ ← (SQLiteJournal.openProtected sqlite journal (← JournalAuthority.fresh)).toBaseIO
    | throw (IO.userError "a different authority reopened the checkpoint producer")
  return ⟨id, ← SQLiteJournal.openProtected sqlite journal id⟩

-- A zero count still requires the parent's exact settlement. No ledger
-- positive can distinguish the changed input in this case.
private def emptyPass (sqlite database : System.FilePath) (fresh : Bool) : IO Unit := do
  let database := database.addExtension "empty"
  let authority ← openAuthority sqlite database
  if fresh then
    let id ← JournalAuthority.SQLite.provision sqlite (database.addExtension "journal")
    IO.FS.writeFile (database.addExtension "authority") id.val
  let ⟨id, handle⟩ ← reopen sqlite database
  let producer := handle.store
  let store ← ReplayCheckpoint.openSQLite sqlite database
  let seen ← IO.mkRef (#[] : Array (Nat × Nat))
  let reader := resolve id (recordReads producer.reader seen)
  let request := request id
  let changed := { request with parent := { parent with input := "other input" } }
  let refuse := fun candidate => do
    let .unavailable ← store.verify candidate reader marker inspect 1 0
      | throw (IO.userError "an unbound empty journal supplied child evidence")
  if fresh then
    check ((← producer.begin attempt source) == .created) "could not open empty journal"
    check ((← producer.«seal» attempt ⟨0, terminal⟩) == .sealed) "could not seal empty journal"
    refuse request
    check ((← authority.ensure parent) == .created) "missing empty parent"
    check ((← authority.submit parent.id "claim" (.claim parent.root.id 0 request.assignment.worker)) ==
      .recorded (.assigned request.assignment)) "missing empty assignment"
    refuse request
    check ((← authority.submit parent.id "settle" request.settlement) == .recorded .settled)
      "missing empty settlement"
  refuse changed
  seen.set #[]
  let .verified witness ← store.verify request reader marker inspect 1 0
    | throw (IO.userError "the exact empty journal did not verify")
  check (witness.request == request && witness.count == 0 && witness.positives.isEmpty &&
    (← seen.get) == #[(0, 1)]) "empty verification changed the witness or skipped the probe"
  let .unavailable ← store.verify request (fun _ => pure none) marker inspect 1 0
    | throw (IO.userError "a retained empty checkpoint replaced the missing journal")

private def seed (sqlite database : System.FilePath) : IO Unit := do
  emptyPass sqlite database true
  let authority ← openAuthority sqlite database
  let id ← JournalAuthority.SQLite.provision sqlite (database.addExtension "journal")
  IO.FS.writeFile (database.addExtension "authority") id.val
  let producer := (← SQLiteJournal.openProtected sqlite (database.addExtension "journal") id).store
  let request := request id
  let assignment := assignment id
  let resolve := resolve id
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
  check ((← authority.submit parent.id "settle" (settlement id)) == .recorded .settled) "could not retire the scope"
  let store ← ReplayCheckpoint.openSQLite sqlite database
  rejectProbe id store producer.reader 1
  let .paused progress ← store.verify request (resolve producer.reader) marker inspect 1 1
    | throw (IO.userError "the first bounded prefix was not checkpointed")
  check (progress == ⟨1, 3⟩) "the first checkpoint changed the journal extent"

private def resume (sqlite database : System.FilePath) : IO Unit := do
  let ⟨id, handle⟩ ← reopen sqlite database
  let producer := handle.store
  let request := request id
  let resolve := resolve id
  let store ← ReplayCheckpoint.openSQLite sqlite database
  rejectProbe id store producer.reader 1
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
      (fun value => if value == events[1]! then some (some (["invented"], "missing from ledger")) else inspect value) 1 1
    | throw (IO.userError "a positive missing from the frozen ledger advanced the checkpoint")
  let seen ← IO.mkRef (#[] : Array (Nat × Nat))
  let .paused progress ← store.verify request (resolve (recordReads producer.reader seen)) marker inspect 1 1
    | throw (IO.userError "the second bounded prefix was not checkpointed")
  check (progress == ⟨2, 3⟩ && (← seen.get) == #[(0, 1), (1, 1)])
    "the reopened checkpoint rescanned its prefix or skipped its next ordinal"

private def finish (sqlite database : System.FilePath) : IO Unit := do
  emptyPass sqlite database false
  let ⟨id, handle⟩ ← reopen sqlite database
  let producer := handle.store
  let request := request id
  let resolve := resolve id
  let checkpoints ← ReplayCheckpoint.openSQLite sqlite database
  let .unavailable ← checkpoints.verify request (resolve producer.reader) marker
      (fun value => if value == events[2]! then some none else inspect value) 1 1
    | throw (IO.userError "omitting a frozen positive advanced the checkpoint")
  let seen ← IO.mkRef (#[] : Array (Nat × Nat))
  -- A separate journal can match the first projection and still disagree
  -- at the last ordinal. At cursor two, that ordinal is checked.
  let fork : Producer ← SQLiteJournal.openJournal sqlite (database.withExtension "fork")
  let alternate := "also a".toUTF8
  check (alternate != events[0]! && inspect alternate == inspect events[0]!) "expected equal first projections"
  check ((← fork.begin attempt source) == .created) "could not bind the second journal"
  for (event, ordinal) in #[alternate, events[1]!, "changed fact".toUTF8].zipIdx do
    check ((← fork.append attempt ordinal event) == .appended) "could not append to the second journal"
  check ((← fork.seal attempt ⟨3, terminal⟩) == .sealed) "could not seal the second journal"
  let changed := resolve (recordReads fork.reader seen)
  let .unavailable ← checkpoints.verify request changed marker inspect 1 3
    | throw (IO.userError "the changed final projection passed verification")
  check ((← seen.get) == #[(0, 1), (2, 1)]) "the fork failed before the final ordinal"
  seen.set #[]
  let .verified done ← checkpoints.verify request (resolve (recordReads producer.reader seen)) marker inspect 1 1
    | throw (IO.userError "the last prefix did not produce exact child evidence")
  check ((← seen.get) == #[(0, 1), (2, 1)]) "the final bounded replay was not resumed"
  -- At cursor three, the same fork passes the probe alone. The original
  -- evidence is reusable only under the caller's history guarantee.
  seen.set #[]
  let .verified reused ← checkpoints.verify request changed marker inspect 1 3
    | throw (IO.userError "the completed lookup lost the matching first projection")
  check ((← seen.get) == #[(0, 1)] && reused.request == done.request && reused.count == done.count &&
    reused.positives == done.positives) "unexpected completed checkpoint observation"
  rejectProbe id checkpoints producer.reader 0
  let compacted := ⟨fun key ordinal limit =>
    if ordinal == 0 then pure (.expired 1) else producer.reader.readPage key ordinal limit⟩
  let .unavailable ← checkpoints.verify request (resolve compacted) marker inspect 1 1
    | throw (IO.userError "a completed checkpoint survived an observed compacted prefix")
  let .unavailable ← checkpoints.verify request (fun _ => pure none) marker inspect 1 1
    | throw (IO.userError "a completed checkpoint supplied evidence while its route was unavailable")
  let some whole ← Sealing.replay (resolve producer.reader) parent parent.root (assignment id) 2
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
