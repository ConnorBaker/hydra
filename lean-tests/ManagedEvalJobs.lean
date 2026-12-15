import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationSQLite.Journal
import HydraWeb.Jobsets.IetsDurableEvaluator

open Lean Hydra.Evaluator Hydra.Evaluator.Journal Hydra.Web.Jobsets

private def expect (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

-- Exercise both worker entry points without a system manager. Return
-- immediately for detached capture, wait for the inner command.
private def manager := r#"
set -u
dir=${0%/*}
while [[ $1 != -- ]]; do shift; done
shift
if [[ $2 == --capture-managed-iets ]]; then
  ( "$@"; echo "$?" > "$dir/status"; : > "$dir/finished" ) > "$dir/log" 2>&1 &
else
  exec "$@"
fi
"#

-- Record every argument before delegating the retained expression to stock
-- Nix in an isolated store. The Iets arm supplies a nonzero command control.
private def producer := r#"
set -u
dir=${0%/*}
store="local?root=$dir/origin"
printf '%s\n' "$@" >> "$dir/argv"
if [[ $1 == eval-jobs ]]; then
  echo 'fixture exit' >&2
  exit 23
fi
exec "$nix" --extra-experimental-features nix-command --store "$store" eval \
  --eval-store "$store" --json --file "${!#}"
"#

private def awaitCapture (root : System.FilePath) : IO Unit := do
  let deadline := (← IO.monoMsNow) + 20000
  while !(← (root / "finished").pathExists) do
    if (← IO.monoMsNow) ≥ deadline then
      throw (IO.userError "detached capture did not finish")
    IO.sleep 20
  expect ((← IO.FS.readFile (root / "status")) == "0\n") (← IO.FS.readFile (root / "log"))
  IO.FS.removeFile (root / "finished")

-- The worker runs normally. An untrusted wrapper can change the receipt
-- before the collector reads it, or replace a line while preserving count.
private def wrapper := r#"
set -eu
while [[ $1 != -- ]]; do shift; done
shift
[[ $3 == *.command.json ]]
unset changed
receipt=${3%.command.json}.exit.json
dir=${3%/*}
mode=$(<"$dir/mode")
"$@" > "$dir/original"
line=$(<"$dir/original")
record=$(<"$receipt")
case $mode in
  provider) changed=${record/'"provider":"iets"'/'"provider":"nixEvalJobs"'} ;;
  count) changed=${record/'"reports":1'/'"reports":0'} ;;
  attempt) changed=${record/'"attempt":"9"'/'"attempt":"8"'} ;;
  swapped) line=${line/first/other} ;;
esac
if [[ -v changed ]]; then
  [[ "$changed" != "$record" ]]
  printf '%s' "$changed" > "$receipt"
fi
printf '%s\n' "$line"
if [[ $mode == unconfirmed ]]; then exit 7; fi
"#

private def oneJob := r#"
printf '%s\n' '{"attrPath":["first"],"drvPath":"job.drv","outputs":{"out":null}}'
exit 23
"#

private def checkReceipts (root : System.FilePath) (worker sqlite manager job : String) : IO Unit := do
  -- Both providers can issue this argv with different configured options.
  expect (ManagedIets.Provider.iets.argv #[] "input" ==
    ManagedIets.Provider.nixEvalJobs.argv #["eval-jobs"] "input") "provider control lost its argv alias"
  for mode in ["control", "provider", "count", "attempt", "swapped", "unconfirmed"] do
    let dir := root / "controls" / mode
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "mode") mode
    let cfg : ManagedIets.Configuration := ⟨dir, manager, worker⟩
    cfg.validate
    let journal ← SQLiteJournal.openJournal sqlite (dir / "journal.sqlite")
    let attempt : Attempt := ⟨72, 9⟩
    let source := "op".toUTF8
    let .ok outcome ← ManagedIets.capture cfg journal attempt source job #["input"]
      | throw (IO.userError s!"capture failed for {mode}")
    let .page page ← journal.reader.readPage attempt 0 2 | throw (IO.userError s!"missing page for {mode}")
    let #[row] := page.reports | throw (IO.userError s!"missing positive for {mode}")
    let (report, _) ← IO.ofExcept (IetsJournal.decodeReport row.report)
    expect (page.source == source && report.name == [if mode == "swapped" then "other" else "first"] &&
      (← IO.FS.readFile (dir / "original")).contains "first") s!"wrong observation for {mode}"
    if ["provider", "count", "attempt"].contains mode then
      let .unsealed 1 (.error (.processFailed _)) := outcome
        | throw (IO.userError s!"accepted rival receipt for {mode}")
      expect page.terminal.isNone s!"sealed despite rival receipt for {mode}"
    else
      let some marker := page.terminal | throw (IO.userError s!"missing command outcome for {mode}")
      let seen ← IO.ofExcept (IetsJournal.decodeObservedTerminal attempt source marker.outcome)
      let .commandFailed 23 _ := seen.outcome | throw (IO.userError s!"wrong command exit for {mode}")
      expect (seen.joined.isSome == (mode != "unconfirmed") && marker.reportCount == 1)
        s!"wrong manager evidence for {mode}"

private def fixture (worker sqlite bash chmod nix nixStore system : String)
    (directory : System.FilePath) : IO Unit := do
  let root ← IO.FS.realPath directory
  let source := root / "scheduled.nix"
  let store := s!"local?root={root / "origin"}"
  IO.FS.writeFile source (r#"
    let job = derivation {
      name = "scheduled";
      builder = "/bin/sh";
      system = "# ++ (toJson system).compress ++ r#";
    }; in { attrPath = [ "literal.job" ]; inherit (job) drvPath; outputs.out = job.outPath; }
  "#)
  let script (name body : String) : IO String := do
    let file := root / name
    IO.FS.writeFile file (s!"#!{bash}\n" ++ body)
    discard <| IO.Process.run { cmd := chmod, args := #["755", file.toString] }
    return file.toString
  checkReceipts root worker sqlite (← script "wrapper" wrapper) (← script "oneJob" oneJob)
  let systemd ← script "manager" manager
  let exe ← script "provider" (s!"nix='{nix}'\n" ++ producer)
  let publication : DerivationPublication.Config := {
    nix, originStore := store, storeDir := "/nix/store", cacheDirectory := root / "cache"
    secretKey := root / "key", signer := "provider-1", profile := "jobs"
    selections := #[⟨["literal.job"], "out"⟩] }
  IO.FS.createDirAll publication.cacheDirectory
  discard <| IO.Process.run { cmd := nixStore, args := #["--store", store, "--generate-binary-cache-key",
    publication.signer, publication.secretKey.toString, (root / "public").toString] }
  let owner : ManagedIets.Detached.Authority := ⟨⟨root, systemd, worker⟩, sqlite, root / "journal.sqlite"⟩
  owner.validate
  let journal ← SQLiteJournal.openJournal owner.sqlite owner.database
  let start := owner.start (some publication)
  let args := #["--workers", "2"]
  let profile : Profiles.Profile := ⟨"jobs", source.toString, args,
    ← IetsDurableEvaluator.bindingDescriptor true (some exe)⟩
  let iets := { profile with bindingDescriptor := ← IetsDurableEvaluator.bindingDescriptor true none }
  let direct := { profile with bindingDescriptor := ← IetsDurableEvaluator.bindingDescriptor false (some exe) }
  let token : ByteArray := ⟨Array.replicate 32 7⟩
  let request : Profiles.Request := ⟨⟨4, 0⟩, "jobs"⟩
  let service := fun executable p => Profiles.openService journal executable #[p] (managedIets := some start)
  let worker ← service "/unused/iets" profile
  let binding ← IetsDurableEvaluator.binding profile "/unused/iets"
  expect (binding == profile.binding exe && (← IO.ofExcept (worker.profileBinding? "jobs")) == some binding &&
    !(← (Profiles.openService journal exe #[profile]).toBaseIO).isOk)
    "worker and controller disagree on managed executable or permit an unmanaged fallback"
  let .error .invalidOperation ← worker.start request (some binding)
    | throw (IO.userError "managed capture accepted an unattributed request")
  let changed := { profile with evaluationArgs := #["--workers", "1"] }
  for wrong in [profile.binding "/wrong/executable", changed.binding exe, direct.binding exe, iets.binding exe] do
    let .error .bindingMismatch ← worker.start request (some wrong) (some token)
      | throw (IO.userError "wrong executable, arguments or provider reached managed start")
  let .unknown ← journal.reader.readPage request.attempt 0 1
    | throw (IO.userError "refusal changed the journal")
  let .ok .admitted ← worker.start request (some binding) (some token)
    | throw (IO.userError "matching managed start refused")
  awaitCapture root
  let .page page ← journal.reader.readPage request.attempt 0 2
    | throw (IO.userError "missing positive capture")
  let some terminal := page.terminal | throw (IO.userError (← IO.FS.readFile (root / "log")))
  let observed ← IO.ofExcept (IetsJournal.decodeObservedTerminal page.attempt page.source terminal.outcome)
  expect (page.source == Profiles.journalBinding binding (some token) && terminal.reportCount == 1 &&
    observed.outcome == .completed && observed.joined.isSome) (← IO.FS.readFile (root / "log"))
  let #[row] := page.reports | throw (IO.userError "missing selected report")
  let (report, _) ← IO.ofExcept (IetsJournal.decodeReport row.report)
  let .ok job := report.result | throw (IO.userError "missing scheduled derivation")
  let #[info] := (← publication.cacheDirectory.readDir).filter (·.fileName.endsWith ".narinfo")
    | throw (IO.userError (← IO.FS.readFile (root / "log")))
  let body ← IO.FS.readFile info.path
  expect (report.name == ["literal.job"] && body.contains ("StorePath: " ++ job.drvPath ++ "\n") &&
    body.contains "Sig: provider-1:") "the selected derivation did not reach the signed cache"
  -- Only the default Iets path changes. Exact replay must not run again.
  let reopened ← service "/different/iets" profile
  let .ok .existing ← reopened.start request (some binding) (some token)
    | throw (IO.userError "reopening a managed nix-eval-jobs profile lost the exact receipt")
  for swapped in [changed, iets] do
    let rotated ← service exe swapped
    let .error .bindingConflict ← rotated.start request (some (swapped.binding exe)) (some token)
      | throw (IO.userError "rotated profile reopened the original attempt")
  let expected := args ++ #["--eval-store", "daemon", "--option", "allow-import-from-derivation",
    "false", "--max-jobs", "0", source.toString]
  let lines := String.join (expected.toList.map (· ++ "\n"))
  expect ((← IO.FS.readFile (root / "argv")) == lines) "wrong managed nix-eval-jobs arguments or duplicate producer"

  -- Use the identical executable as Iets on a fresh attempt. The manager
  -- still joins successfully when the command itself exits nonzero.
  let fresh := { request with attempt := ⟨4, 1⟩ }
  let old ← service exe iets
  let .ok .admitted ← old.start fresh (some (iets.binding exe)) (some token)
    | throw (IO.userError "managed Iets control refused")
  awaitCapture root
  let .page failed ← journal.reader.readPage fresh.attempt 0 1 | throw (IO.userError "missing Iets capture")
  let some marker := failed.terminal | throw (IO.userError "missing command exit")
  let exit ← IO.ofExcept (IetsJournal.decodeObservedTerminal fresh.attempt failed.source marker.outcome)
  let .commandFailed 23 _ := exit.outcome | throw (IO.userError "lost nonzero command status")
  expect (failed.source == Profiles.journalBinding (iets.binding exe) (some token) &&
    exit.joined.isSome && marker.reportCount == 0 &&
    (← IO.FS.readFile (root / "argv")) == lines ++ "eval-jobs\n" ++ lines)
    "managed Iets lost its subcommand or its distinct execution evidence"

def main (args : List String) : IO Unit := do
  let [worker, sqlite, bash, chmod, nix, nixStore, system] := args
    | throw (IO.userError "expected worker, SQLite, Bash, chmod, Nix, nix-store and system")
  IO.FS.withTempDir (fixture worker sqlite bash chmod nix nixStore system)
