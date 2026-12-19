import Std.Async.TCP
import HydraCompletionSql.Codec
import HydraEvaluationNixCache.DerivationPublication.Repair
import HydraEvaluationSQLite.JournalAuthority
import HydraEvaluationSQLite.Journal
import HydraCompletionSqlLaws.Codec

open Lean Hydra.Evaluator Hydra.Evaluator.Journal Hydra.Evaluator.DerivationPublication

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def rejected (action : IO Unit) (label : String) : IO Unit := do
  if let .ok _ ← action.toBaseIO then throw (IO.userError s!"accepted {label}")

private def citationJson (id : JournalAuthority.Id) (attempt : Attempt) (binding : ByteArray)
    (name : List String) (job : Iets.Job) : Json :=
  Json.mkObj [
    ("authority", toJson id.val),
    ("invocation", toJson (toString attempt.invocation)),
    ("attempt", toJson (toString attempt.number)),
    ("binding", toJson (Hydra.Completion.Sql.encodeBlob binding)),
    ("ordinal", toJson "1"),
    ("name", toJson name), ("output", toJson "out"),
    ("derivation", toJson job.drvPath), ("outputs", toJson job.outputs)]

private def checkPage {id : JournalAuthority.Id} (reader : JournalAuthority.Reader id) (c : Repair.Citation id)
    (diagnostic raw : ByteArray) (terminal : Option (Terminal ByteArray)) : IO Unit := do
  let .page page ← reader.reader.readPage c.attempt 0 3 | throw (IO.userError "missing journal")
  let #[first, second] := page.reports | throw (IO.userError "changed report count")
  require (page.source == c.binding && first.ordinal == 0 && first.report == diagnostic &&
    second.ordinal == 1 && second.report == raw && page.terminal == terminal) "repair changed history"

-- Start the evaluator with no producer or launch helper available.
-- The sweep must finish even if an earlier report cannot be decoded.
private def restart (evaluator sqlite root : System.FilePath) (id : JournalAuthority.Id)
    (publication : Config) (profile : Profiles.Profile) (executable : String) : IO String := do
  let file := root / "restart.json"
  let settings := Json.mkObj [
    ("journal", toJson (root / "journal")), ("prelaunchAuthority", toJson id.val),
    ("profiles", toJson #[profile]), ("iets", toJson executable), ("sqlite", toJson sqlite),
    ("managedIets", Json.mkObj [("directory", toJson root), ("systemdRun", toJson "/never-run-systemd")]),
    ("derivationPublication", toJson publication), ("repairPublicationOnStartup", toJson true)]
  IO.FS.writeFile file settings.compress
  let listener ← Std.Async.TCP.Socket.Server.mk
  let port ← try
      listener.bind (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, 0⟩)
      pure (← listener.getSockName).port
    finally listener.close
  let child ← IO.Process.spawn {
    cmd := evaluator.toString, args := #[file.toString, s!"127.0.0.1:{port}"]
    stdin := .null, stdout := .null, stderr := .piped }
  try
    let output ← IO.asTask (prio := .dedicated) do
      let mut log := ""
      repeat
        let line ← child.stderr.getLine
        if line.isEmpty then throw (IO.userError s!"evaluator exited during startup repair: {log}")
        if line.trimAscii.toString == "startup publication sweep complete" then break
        log := log ++ line
      return log
    let deadline := (← IO.monoMsNow) + 20000
    while !(← IO.hasFinished output) do
      if (← IO.monoMsNow) ≥ deadline then throw (IO.userError "startup sweep timed out")
      IO.sleep 20
    return ← IO.ofExcept (← IO.wait output)
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

def main (args : List String) : IO Unit := do
  let [nix, nixStore, system, sqlite, root, evaluator] := args
    | throw (IO.userError "expected NIX NIX-STORE SYSTEM SQLITE DIRECTORY EVALUATOR")
  let root ← IO.FS.realPath root
  let store := s!"local?root={root / "origin"}"
  let cache := root / "cache"
  IO.FS.createDirAll cache
  let config : Config := {
    nix, originStore := store, storeDir := "/nix/store", cacheDirectory := cache
    secretKey := root / "key", signer := "repair-1"
    profile := "jobs", selections := #[⟨["ci", "job"], "out"⟩] }
  let expression := r#"
    let job = derivation {
      name = "repair";
      builder = "/bin/sh";
      system = "# ++ (toJson system).compress ++ r#";
      input = builtins.toFile "repair-input" "fixture";
    }; in { attrPath = [ "ci" "job" ]; inherit (job) drvPath; outputs.out = job.outPath; }
  "#
  let raw ← IO.Process.run {
    cmd := nix
    args := #["--store", store, "eval", "--eval-store", store, "--json", "--expr", expression] }
  let report ← IO.ofExcept (Iets.parseLine raw)
  let .ok job := report.result | throw (IO.userError "expected a positive report")
  let database := root / "journal"
  let authority ← JournalAuthority.SQLite.provision sqlite database
  let journal := (← SQLiteJournal.openProtected sqlite database authority).store
  let profile : Profiles.Profile := {
    key := config.profile, source := "/source.nix", bindingDescriptor := some ManagedIets.profileDescriptor }
  let executable := "/never-run-iets"
  let token : ByteArray := ⟨Array.replicate 32 7⟩
  let binding := Profiles.journalBinding (profile.binding executable) (some token)
  let attempt : Attempt := ⟨99, 4⟩
  let json := citationJson authority attempt binding report.name job
  let c ← IO.ofExcept (Repair.Citation.decode authority json)
  let diagnostic := r#"{"attrPath":["ci","job"],"error":"fixture","fatal":false}"#.toUTF8
  -- The selected row lies beyond the first batch. Neither an unattributed
  -- report nor one under another profile binding may acquire publication.
  let legacy : Attempt := ⟨101, 0⟩
  let .created ← journal.begin legacy (profile.binding executable) | throw (IO.userError "legacy begin")
  for ordinal in [:63] do
    let .appended ← journal.append legacy ordinal raw.toUTF8 | throw (IO.userError "legacy append")
  let invalid : Attempt := ⟨100, 0⟩
  let .created ← journal.begin invalid binding | throw (IO.userError "invalid row begin")
  let .appended ← journal.append invalid 0 "not a report".toUTF8 | throw (IO.userError "invalid row append")
  let .created ← journal.begin attempt binding | throw (IO.userError "begin failed")
  let .appended ← journal.append attempt 0 diagnostic | throw (IO.userError "diagnostic failed")
  let .appended ← (onAppend config profile.key journal).append attempt 1 raw.toUTF8
    | throw (IO.userError "missing signing key interrupted capture")
  let reader ← SQLiteJournal.openReader sqlite database authority
  let repair := Repair.run config executable profile reader
  rejected (repair c) "missing signer"
  discard <| IO.Process.run { cmd := nixStore, args := #["--store", store, "--generate-binary-cache-key",
    config.signer, config.secretKey.toString, (root / "public").toString] }
  rejected (Repair.run config "/other" profile reader c) "other executable"
  rejected (Repair.run config executable { profile with source := "/other" } reader c) "other source"
  let page : Page ByteArray (Iets.Report × String) IetsJournal.TerminalOutcome :=
    ⟨attempt, binding, 1, #[⟨1, (report, raw)⟩], none⟩
  let check := fun value => discard (IO.ofExcept (c.checkPage value))
  check page
  rejected (check { page with reports := #[⟨2, (report, raw)⟩] }) "spliced ordinal"
  rejected (check { page with reports := page.reports ++ page.reports }) "extra report"
  rejected (check { page with terminal := some ⟨1, .completed⟩ }) "short seal"
  -- Give a second authority identical bytes at the same position. A stale
  -- reader must fail even if the database is replaced after it was opened.
  let other := root / "other"
  let otherId ← JournalAuthority.SQLite.provision sqlite other
  let otherJournal := (← SQLiteJournal.openProtected sqlite other otherId).store
  let .created ← otherJournal.begin attempt binding | throw (IO.userError "other begin failed")
  let .appended ← otherJournal.append attempt 0 diagnostic | throw (IO.userError "other diagnostic failed")
  let .appended ← otherJournal.append attempt 1 raw.toUTF8 | throw (IO.userError "other append failed")
  IO.FS.rename database (root / "saved")
  IO.FS.rename other database
  rejected (repair c) "replaced database"
  IO.FS.rename database other
  IO.FS.rename (root / "saved") database
  let file := root / "citation.json"
  let cli := Repair.runFile config executable profile reader file
  let different := Profiles.journalBinding (profile.binding executable) (some (token.set! 0 8))
  let encode := fun bytes => toJson (Hydra.Completion.Sql.encodeBlob bytes)
  for (field, value) in [
      ("authority", toJson otherId.val), ("attempt", toJson "5"),
      ("ordinal", toJson "0"), ("ordinal", toJson "2"), ("output", toJson "dev"),
      ("outputs", Json.arr #[]), ("derivation", toJson "/other.drv"),
      ("binding", encode different), ("binding", encode (profile.binding executable)),
      ("originStore", toJson "override"), ("attempt", toJson "18446744073709551620"),
      ("ordinal", toJson "01")] do
    IO.FS.writeFile file (Json.obj ((← IO.ofExcept json.getObj?).insert field value)).compress
    rejected cli s!"invalid citation field {field}"
  require (← (·.isEmpty) <$> cache.readDir) "unauthorized publication"
  let history ← IO.FS.readBinFile database
  let startup := restart evaluator sqlite root authority config
  let drifted ← startup { profile with source := "/different.nix" } executable
  require (!(drifted.contains "verified derivation publication") && (← cache.readDir).isEmpty)
    "a changed profile authorized historical publication"
  let recovered ← startup profile executable
  let confirmations := (recovered.splitOn "\n").filter (·.startsWith "verified derivation publication")
  require (confirmations == ["verified derivation publication for 99/4 report 1"] &&
      recovered.contains "unconfirmed derivation publication for 100/0 report 0")
    s!"startup did not recover only the eligible retained report: {recovered}"
  require ((← IO.FS.readBinFile database) == history) "startup changed journal history"
  require (((← cache.readDir).filter (·.fileName.endsWith ".narinfo")).size == 2)
    "startup missed the cold closure"
  IO.FS.writeFile file json.compress
  cli
  let infos := (← cache.readDir).filter (·.fileName.endsWith ".narinfo")
  require (infos.size == 2) "missing published closure"
  let bytes ← infos.mapM (IO.FS.readFile ·.path)
  require (bytes.all (·.contains "Sig: repair-1:")) "unsigned publication"
  checkPage reader c diagnostic raw.toUTF8 none
  let terminal : Terminal ByteArray := ⟨2, IetsJournal.encodeTerminal (.commandFailed 1 "later failure")⟩
  let .sealed ← journal.seal attempt terminal | throw (IO.userError "seal failed after repair")
  cli
  require ((← infos.mapM (IO.FS.readFile ·.path)) == bytes) "replay changed signed metadata"
  checkPage reader c diagnostic raw.toUTF8 (some terminal)
  IO.println "Repaired one retained positive report before seal and verified replay after producer failure."
