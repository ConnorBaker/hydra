import HydraEvaluation.IetsInventoryProfile
import HydraAdmissionRpc.RemoteEvaluationWork.Grpc
import HydraAdmission.RemoteEvaluationWork.NamedCapacity
import HydraAdmission.RemoteEvaluationWork.Quiescence
import HydraCompletionSQLite.ResourceReserved
import HydraEvaluationRpc.Grpc
import HydraEvaluationRpc.Grpc.Start
import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Observation
import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Telemetry.Usage
import HydraEvaluationLinuxLaws.Runtime.ManagedIets.Telemetry.Report
import HydraEvaluationLinux.ManagedIets.Detached
import HydraEvaluationSQLite.Journal
import HydraEvaluationSQLite.JournalAuthority
import HydraMetering.PhaseRecording
import HydraMeteringLinux.SystemdTelemetry
import HydraWeb.Jobsets.IetsDurableEvaluator
import HydraMeteringLinuxLaws.SystemdTelemetry
import HydraWebGatewayLaws.Jobsets.IetsDurableEvaluator

open Hydra.Evaluator.IetsInventoryProfile (executionDecoder)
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

-- Keep the winning owner between begin and command execution. The caller
-- loses its acknowledgement because the staging file already exists.
private def duplicateManager := r#"
set -eu
dir=${0%/*}
while [[ $1 != -- ]]; do shift; done
shift
if [[ $2 == --capture-managed-iets ]]; then
  "$tools/cp" "$3" "$dir/saved"
  : > "${3%.capture.json}.begin.pending"
  ( "$@" && echo 0 > "$dir/status" || echo 1 > "$dir/status"; : > "$dir/finished" ) > "$dir/log" 2>&1 &
else
  echo command >> "$dir/commands"
  for ((i=0; i<600; i++)); do
    if [[ -f $dir/release ]]; then exec "$@"; fi
    "$tools/sleep" .05
  done
  exit 1
fi
"#

private def checkDuplicate (root : System.FilePath) (worker sqlite manager job : String) : IO Unit := do
  let owner : ManagedIets.Detached.Authority := ⟨⟨root, manager, worker⟩, sqlite, root / "duplicate.sqlite"⟩
  owner.validate
  let id ← JournalAuthority.SQLite.provision sqlite owner.database
  let start := owner.start none (some id)
  let attempt : Attempt := ⟨71, 5⟩
  let profile : Profiles.Profile := ⟨"jobs", "input", #[], ← IetsDurableEvaluator.bindingDescriptor true none⟩
  let token : ByteArray := ⟨Array.replicate 32 1⟩
  let source := Profiles.journalBinding (profile.binding job) (some token)
  try
    let .error cause ← (start attempt profile job token).toBaseIO
      | throw (IO.userError "owner acknowledged a blocked begin receipt")
    expect (cause.toString.contains "begin remains unconfirmed") cause.toString
    let deadline := (← IO.monoMsNow) + 10000
    while !(← (root / "commands").pathExists) do
      if (← IO.monoMsNow) ≥ deadline then throw (IO.userError "missing first command")
      IO.sleep 20
    let .replayed ← start attempt profile job token | throw (IO.userError "lost protected begin")
    let saved ← IO.FS.readFile (root / "saved")
    let request ← IO.ofExcept (Json.parse saved)
    let nonce ← IO.ofExcept (request.getObjValAs? String "nonce")
    let handoff := root / s!"{nonce}.capture.json"
    let ack := root / s!"{nonce}.begin.json"
    let rival := (request.setObjVal! "operation" (toJson (Array.replicate 32 2))).compress
    expect (← (root / s!"{nonce}.begin.pending").pathExists) "missing acknowledgement blocker"
    for (wire, same) in [(saved, true), (rival, false)] do
      IO.FS.writeFile handoff wire
      let (seen, result) ← ManagedIets.Detached.execute handoff.toString
      expect (seen == attempt && !(← handoff.pathExists) && !(← ack.pathExists)) "unexpected detached receipt"
      match same, result with
      | true, .ok .existing | false, .error .beginConflict => pure ()
      | _, _ => throw (IO.userError "duplicate owner changed begin decision")
    let reader := (← SQLiteJournal.openProtected sqlite owner.database id).store.reader
    let .page page ← reader.readPage attempt 0 1 | throw (IO.userError "missing open begin")
    expect (page.source == source && page.reports.isEmpty && page.terminal.isNone)
      "duplicate owner changed the open journal"
  finally
    IO.FS.writeFile (root / "release") ""
  awaitCapture root
  expect ((← IO.FS.readFile (root / "log")).contains "unable to acknowledge managed capture")
    "winner did not attempt acknowledgement"
  let reader := (← SQLiteJournal.openProtected sqlite owner.database id).store.reader
  let .page final ← reader.readPage attempt 0 2 | throw (IO.userError "lost winner")
  let some marker := final.terminal | throw (IO.userError "winner did not seal")
  let observed ← IO.ofExcept (IetsJournal.decodeObservedTerminal attempt source marker.outcome)
  let .commandFailed 23 _ := observed.outcome | throw (IO.userError "wrong command outcome")
  expect (final.source == source && final.reports.size == 1 && marker.reportCount == 1 &&
    (← IO.FS.readFile (root / "commands")) == "command\n") "expected one winning command"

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
if [[ $mode == staleArchive ]]; then
  printf '%s' 'incomplete record' > "${3%.command.json}.joined.json"
fi
"#

private def oneJob := r#"
printf '%s\n' '{"attrPath":["first"],"drvPath":"job.drv","outputs":{"out":null}}'
exit 23
"#

private def checkReceipts (root : System.FilePath) (worker sqlite manager job : String) : IO Unit := do
  -- Both providers can issue this argv with different configured options.
  expect (ManagedIets.Provider.iets.argv #[] "input" ==
    ManagedIets.Provider.nixEvalJobs.argv #["eval-jobs"] "input") "provider control lost its argv alias"
  for mode in ["control", "provider", "count", "attempt", "swapped", "unconfirmed", "legacy", "staleArchive"] do
    let dir := root / "controls" / mode
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "mode") mode
    let cfg : ManagedIets.Configuration := ⟨dir, manager, worker⟩
    cfg.validate
    let database := dir / "journal.sqlite"
    let (journal, authority) ← if mode == "legacy" then
        pure (← SQLiteJournal.openJournal sqlite database, none)
      else do
        let id ← JournalAuthority.SQLite.provision sqlite database
        let handle ← SQLiteJournal.openProtected sqlite database id
        pure (handle.store, some id)
    let attempt : Attempt := ⟨72, 9⟩
    let source := "op".toUTF8
    let .ok outcome ← ManagedIets.capture cfg journal attempt source job #["input"] (identity := authority)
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

    let #[command] := (← dir.readDir).filter (·.fileName.endsWith ".exit.json")
      | throw (IO.userError "missing actual command receipt")
    let nonce := (command.fileName.dropEnd 10).toString
    let unit := ManagedIets.commandUnit nonce
    let foreign ← JournalAuthority.fresh
    let claim : ManagedIets.JoinReceipt.Claim := ⟨authority.getD foreign, attempt, source, .iets, unit, 1, 23⟩
    let archiveFile ← IO.ofExcept (claim.path dir)
    if mode == "control" || mode == "swapped" then
      expect (← claim.confirmed dir) "matching manager join archive missing"
      for crossed in [{claim with authority := foreign}, {claim with attempt.number := 10},
          {claim with source := "other source".toUTF8}, {claim with provider := .nixEvalJobs},
          {claim with reportCount := 2}, {claim with exitCode := 0},
          {claim with unit := ManagedIets.commandUnit "00000000000000000000000000000000"}] do
        expect (!(← crossed.confirmed dir)) "crossed claim recovered the manager join"
      let malformed := {claim with unit := "hydra-iets-../../not-an-authorized-unit.service"}
      let .error _ ← (malformed.confirmed dir).toBaseIO
        | throw (IO.userError "unvalidated unit reached the archive reader")
      let retained ← IO.FS.readFile archiveFile
      let other := { claim with unit := ManagedIets.commandUnit "00000000000000000000000000000000" }
      let otherFile ← IO.ofExcept (other.path dir)
      IO.FS.writeFile otherFile retained
      try expect (!(← other.confirmed dir)) "copied record qualified another command unit"
      finally IO.FS.removeFile otherFile
      try
        IO.FS.writeFile archiveFile "{"
        expect (!(← claim.confirmed dir)) "truncated archive confirmed"
        IO.FS.removeFile archiveFile
        expect (!(← claim.confirmed dir)) "missing archive confirmed"
      finally
        IO.FS.writeFile archiveFile retained
    else
      expect (!(← claim.confirmed dir)) s!"manager join archive unexpectedly qualified {mode}"
      if mode == "staleArchive" then
        expect ((← IO.FS.readFile archiveFile) == "incomplete record") "manager overwrote an existing archive"
      else
        expect (!(← archiveFile.pathExists)) s!"manager published an archive for {mode}"

-- A synthetic manager forwards the actual launch environment to the helper.
-- The child waits for a complete interval before returning.
private def meteredManager := r#"
set -eu
while [[ $1 != -- ]]; do
  case $1 in
    --setenv=*) export "${1#--setenv=}" ;;
    --unit=*) unit=${1#--unit=} ;;
  esac
  shift
done
shift
dir=${3%/*}
if [[ $2 == --capture-managed-iets ]]; then
  if [[ -f $dir/queue ]]; then
    printf '%s\n' "$3" >> "$dir/queue"
    exit 0
  fi
  ( "$@" && echo 0 > "$dir/status" || echo 1 > "$dir/status"; : > "$dir/finished" ) > "$dir/log" 2>&1 &
  exit 0
fi
group=$dir/$unit
"$tools/mkdir" "$group"
echo 'usage_usec 71' > "$group/cpu.stat"
echo 103 > "$group/memory.current"
export INVOCATION_ID=11111111111111111111111111111111
if [[ ! -f $dir/status-code ]]; then exec "$@"; fi
"$@"
: > "$dir/exited"
for ((i=0; i<600; i++)); do
  if [[ -f $dir/release ]]; then exit "$(<"$dir/status-code")"; fi
  "$tools/sleep" .05
done
exit 8
"#

private def meteredReport := r#"{"attrPath":["first"],"drvPath":"job.drv","outputs":{"out":null}}"#

private def meteredJob := r#"
dir=${!#}/..
if [[ -f $dir/queue ]]; then
  echo "$$" >> "$dir/children"
  for ((i=0; i<600; i++)); do
    if [[ -f $dir/proceed ]]; then break; fi
    "$tools/sleep" .05
  done
  [[ -f $dir/proceed ]] || exit 13
fi
for ((i=0; i<300; i++)); do
  files=("${!#}"/*.json)
  if [[ -f ${files[0]} ]]; then
    if [[ ${!#} == */samples ]]; then printf '%s\n' '"# ++ meteredReport ++ r#"'; fi
    exit 0
  fi
  "$tools/sleep" .02
done
exit 12
"#

private def showUnit := r#"
set -eu
root=${0%/*}
echo called >> "$root/queries"
if [[ -f $root/lose-meter ]]; then
  mapfile -t calls < "$root/queries"
  if (( ${#calls[@]} > 6 )); then exit 1; fi
fi
id=11111111111111111111111111111111
if [[ -d $root/replaced ]]; then id=22222222222222222222222222222222; fi
group=/${!#}
if [[ -f $root/attach-race ]]; then
  mapfile -t calls < "$root/queries"
  if (( ${#calls[@]} == 2 )); then
    case $(<"$root/attach-race") in
      invocation) id=22222222222222222222222222222222 ;;
      group) group=/other.slice/${!#} ;;
      unavailable) exit 1 ;;
    esac
  fi
fi
echo "InvocationID=$id"
echo "ControlGroup=$group"
"#

-- The manager and cpu.stat contents are simulated. Two pinned readers
-- use distinct handles to the same directory on the same monotonic clock.
open Hydra.Usage ManagedIets.Telemetry in
private def checkSeries (root : System.FilePath) (attachment : ManagedIets.Telemetry.Attachment)
    (target : PhaseTelemetry.Target) (meter replacement legacy : SystemdTelemetry.Attachment)
    (wire pin : String) (source other : ByteArray) : IO Unit := do
  let cfg := attachment.config
  let some side ← SystemdTelemetry.attachPinned cfg.systemctl root meter.unit target.incarnation cfg.stat
    | throw (IO.userError "missing independent reader")
  expect (acceptsBinding pin wire cfg side) "independent meter changed"
  let samples ← IO.mkRef (#[] : Array PhaseSampler.Reading)
  let bands ← IO.mkRef (#[] : Array CpuBand)
  let read := do
    let some cpu := [71, 73, 76][(← samples.get).size]? | return none
    IO.FS.writeFile (root / meter.cgroup / "cpu.stat") s!"usage_usec {cpu}\n"
    let some before ← side.read | return none
    let some sample ← meter.read | return none
    let some after ← side.read | return none
    let (some low, some high) := (before.cpuUsec, after.cpuUsec) | return none
    bands.modify (·.push ⟨before.clockUsec, after.clockUsec, low, high⟩)
    samples.modify (·.push sample)
    return some sample
  let reader := PhaseTelemetry.source target.execution meter.invocation cfg.worker cfg.workKey
    meter.scope .elapsed read
  let some r ← PhaseRecording.collectFrom reader .postSpawn target.startedUsec 2 (pure ())
    | throw (IO.userError "missing measured series")
  let #[first, mid, last] ← samples.get | throw (IO.userError "incomplete sample series")
  let #[a, b, c] ← bands.get | throw (IO.userError "incomplete bracket series")
  let trace : CpuTrace := ⟨pin, [a, b, c]⟩
  let seg : Segment := ⟨target, first.clockUsec, last.clockUsec, 7⟩
  let encode := fun (x : PhaseSampler.Reading) => Json.mkObj [
    ("incarnation", toJson x.incarnation), ("clockUsec", toJson x.clockUsec),
    ("cpuUsec", toJson x.cpuUsec), ("memoryBytes", toJson x.memoryBytes),
    ("runnableMilli", toJson x.runnableMilli)]
  let snapshot := fun (middle : PhaseSampler.Reading) (p : PhaseProfile.RetainedProfile) =>
    let json := (toJson { r with profile := p }).setObjVal! "unit" (toJson meter.unit)
    (⟨wire, (json.setObjVal! "readings" (toJson (#[first, middle, last].map encode))).compress⟩ : Snapshot)
  let snap := snapshot mid r.profile
  IO.FS.createDir cfg.directory
  IO.FS.writeFile (cfg.directory / s!"{target.execution.id}.json") snap.recording
  let audit := seg.auditCpu snap attachment meter source
  expect (audit trace == some 5 && (← seg.reopenCpu root snap attachment meter source trace) == some 5)
    "lost the two measured CPU increments"
  for changed in [[a, c], [a, b, b, c], [a, c, b], [a, { b with high := 77 }, c],
      [a, { b with beforeUsec := mid.clockUsec + 1 }, c]] do
    expect (audit ⟨pin, changed⟩ == none) "accepted missing, crossed or unordered brackets"
  for wrong in [legacy, replacement] do
    expect (seg.auditCpu snap attachment wrong source trace == none) "reused the pin at another epoch"
  let altered := { attachment with config.profile := "different" }
  let crossed := ((← IO.ofExcept (Json.parse pin)).setObjVal! "profile" (toJson altered.config.profile)).compress
  expect (acceptsBinding crossed wire altered.config meter && audit ⟨crossed, trace.bands⟩ == none &&
    seg.auditCpu snap { attachment with config.stat := none } meter source trace == none &&
    seg.auditCpu snap altered meter source trace == none &&
    seg.auditCpu snap attachment meter other trace == none &&
    audit { trace with pin := pin ++ "\n" } == none) "accepted a crossed source, profile or binding"
  for value in [some 75, none] do
    let changed := { mid with cpuUsec := value }
    let some p := PhaseSampler.interval first changed | throw (IO.userError "first interval")
    let some q := PhaseSampler.interval changed last | throw (IO.userError "last interval")
    let moved := snapshot changed { r.profile with points := #[p, q] }
    expect ((seg.verify moved).isSome &&
      seg.cpuWithin moved ⟨71, 71, 76, 76⟩ == value.map (fun _ => 5) &&
      seg.auditCpu moved attachment meter source trace == none)
      "overlooked a moved or missing interior counter"
  let path := root / s!"{target.execution.id}.meter.json"
  IO.FS.writeFile path crossed
  expect ((← seg.reopen root cfg.directory snap).isSome &&
    (← seg.reopenCpu root snap attachment meter source trace).isNone) "ignored a rewritten meter file"
  IO.FS.writeFile path pin

private def checkMarker (root stat : System.FilePath) (worker sqlite manager job ctl : String) : IO Unit := do
  let cfg : ManagedIets.Configuration := ⟨root, manager, worker⟩
  cfg.validate
  let db := root / "meter.sqlite"
  let id ← JournalAuthority.SQLite.provision sqlite db
  let store := (← SQLiteJournal.openProtected sqlite db id).store
  let attempt : Attempt := ⟨72, 9⟩
  let attachment := fun path authority =>
    (⟨⟨path, ctl, root, "worker", "kind", "jobs", 3, 1, some stat⟩, authority⟩ : ManagedIets.Telemetry.Attachment)
  let run := root / "recorded"
  IO.FS.createDirAll run
  let profile : Profiles.Profile := ⟨"jobs", run.toString, #[],
    ← IetsDurableEvaluator.bindingDescriptor true (some job)⟩
  let attributed := fun byte => Profiles.journalBinding (profile.binding job) (some ⟨Array.replicate 32 byte⟩)
  let source := attributed 7
  let .ok (.sealed 0 (.ok ())) ← ManagedIets.capture cfg store attempt source job
      #[run.toString] (some (attachment run id)) .nixEvalJobs
    | throw (IO.userError "metered capture failed")
  let #[entry] := (← run.readDir).filter (·.fileName.endsWith ".json")
    | throw (IO.userError "missing recording")
  let nonce := (entry.fileName.dropEnd 5).toString
  let wire ← IO.FS.readFile (root / s!"{nonce}.started.json")
  let execution : Usage.Execution := ⟨id.val, attempt, nonce⟩
  let some (invocation, started) := ManagedIets.Telemetry.readMarker execution wire
    | throw (IO.userError "missing bound start")
  let unit := ManagedIets.commandUnit nonce
  let attach := fun tool => Hydra.Usage.SystemdTelemetry.attachPinned ctl root unit invocation tool
  let some original ← attach (some stat) | throw (IO.userError "missing cgroup epoch")
  let target : PhaseTelemetry.Target :=
    ⟨execution, invocation, "worker", "kind", original.scope, started⟩
  let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile entry.path))
  let verify := ManagedIets.Telemetry.checked target wire
  let some (record, [before, after]) := verify raw
    | throw (IO.userError "cannot replay the two retained endpoints")
  expect (before.cpuUsec == some 71 && after.cpuUsec == some 71 &&
    before.clockUsec == started + record.offsetUsec && before.clockUsec < after.clockUsec)
    "wrong sample attribution or clock"
  let #[first, last] ← IO.ofExcept (raw.getObjValAs? (Array Json) "readings")
    | throw (IO.userError "wrong number of samples")
  let replace := fun (rows : Array Json) => raw.setObjVal! "readings" (toJson rows)
  for changed in [raw.setObjVal! "unit" (toJson "other.service"), replace #[], replace #[first],
      replace #[first, first], replace #[last, first],
      replace #[first, last.setObjVal! "cpuUsec" .null],
      replace #[first, last.setObjVal! "incarnation" (toJson "replacement")]] do
    expect (verify changed).isNone "accepted changed telemetry evidence"
  let mark ← IO.ofExcept (Json.parse wire)
  for changed in [mark.setObjVal! "invocationId" (toJson "replacement"),
      mark.setObjVal! "startedUsec" (toJson (started + 1))] do
    expect (ManagedIets.Telemetry.checked target changed.compress raw).isNone "accepted a crossed marker"
  for invalid in ["x", "00000000000000000000000000000000"] do
    let bad := mark.setObjVal! "invocationId" (toJson invalid)
    expect (ManagedIets.Telemetry.readMarker execution bad.compress).isNone "invalid invocation ID"
  let seg : ManagedIets.Telemetry.Segment := ⟨target, before.clockUsec, after.clockUsec, 7⟩
  let snap : ManagedIets.Telemetry.Snapshot := ⟨wire, ← IO.FS.readFile entry.path⟩
  expect (seg.verify snap).isSome "lost the exact interval"
  -- The simulated manager exposes a fixed cumulative count throughout.
  let fixed : ManagedIets.Telemetry.CpuBrackets := ⟨71, 71, 71, 71⟩
  expect (seg.cpuWithin snap fixed == some 0) "lost measured zero inside exact brackets"
  let shifted := replace #[first.setObjVal! "cpuUsec" (toJson 72), last.setObjVal! "cpuUsec" (toJson 72)]
  let moved := { snap with recording := shifted.compress }
  expect ((seg.verify moved).isSome && (seg.cpuWithin moved fixed).isNone &&
    seg.cpuWithin moved ⟨71, 72, 72, 73⟩ == some 0) "missed an absolute shift at unchanged charge"
  let gap := { record.profile with
    points := record.profile.points.map fun (p : Hydra.Usage.PhaseProfile.Point) =>
      { p with cpuUsec := none } }
  for final in [toJson 70, Json.null] do
    let lost := (replace #[first, last.setObjVal! "cpuUsec" final]).setObjVal! "profile" (toJson gap)
    let unavailable := { snap with recording := lost.compress }
    expect ((seg.verify unavailable).isSome && (seg.cpuWithin unavailable fixed).isNone)
      "treated a reset or unavailable endpoint as zero"
  let delegated := { seg with target.worker := "delegated" }
  expect (delegated.cpuWithin snap fixed).isNone "credited another worker at the same counters"
  for other in [{ seg with firstUsec := before.clockUsec + 1 },
      { seg with lastUsec := after.clockUsec + 1 }] do
    expect (other.verify snap).isNone "changed the billed interval"
  let replacement := { snap with recording := snap.recording ++ "\n" }
  let changedMarker := { snap with marker := wire ++ "\n" }
  for changed in [replacement, changedMarker] do
    expect ((seg.verify changed).isSome && (← seg.reopen root run changed).isNone)
      "accepted another valid text for a pinned revision"
  -- A new revision can correct the CPU and owner inside this same interval.
  let adjusted := { record.profile with
    points := record.profile.points.map fun (p : Hydra.Usage.PhaseProfile.Point) =>
      { p with cpuUsec := some 5 } }
  let corrected := (replace #[first, last.setObjVal! "cpuUsec" (toJson 76)]).setObjVal!
    "profile" (toJson adjusted)
  let revised := { snap with recording := corrected.compress }
  expect ((seg.verify revised).isSome && (← seg.reopen root run revised).isNone)
    "confused corrected CPU with the published text"
  expect (seg.cpuWithin revised ⟨70, 72, 75, 77⟩ == some 5 &&
    (seg.cpuWithin revised ⟨70, 72, 74, 75⟩).isNone &&
    (seg.cpuWithin revised ⟨70, 75, 74, 77⟩).isNone)
    "accepted an out-of-range final counter or unordered brackets"
  let cpu := ManagedIets.Telemetry.history (fun (_ : Nat) => seg)
    (fun rev _ => [snap, revised][rev]?) (fun rev _ => rev == 1)
  let cut : Hydra.UsageWindow.CpuCut Nat := ⟨0, ⟨7, {0}⟩⟩
  let next := { cut with revision := 1 }
  let bill := fun start steps => (cpu.run start steps).map fun state =>
    (state.2 false, state.2 true)
  expect (cpu.meter cut 0 == some 0 && bill cut [next, cut] == some (0, 5) &&
      bill next [cut] == some (0, 5)) "lost corrected CPU or billed stale evidence"
  -- Reopening the journal and replaying an existing begin needs no meter.
  IO.FS.writeFile (root / "queries") ""
  let reopened := (← SQLiteJournal.openProtected sqlite db id).store
  let .ok .existing ← ManagedIets.capture cfg reopened attempt source job
      #[run.toString] (some (attachment run id)) .nixEvalJobs
    | throw (IO.userError "replay submitted another launch")
  let retained ← IO.ofExcept (Json.parse (← IO.FS.readFile entry.path))
  expect (retained == raw && (verify retained).isSome && (← IO.FS.readFile (root / "queries")).isEmpty)
    "replay changed a recording or queried the manager"
  expect (← seg.reopen root run snap).isSome "lost the retained reading on journal replay"
  -- Simulate observation loss after the two complete, bracketed readings.
  let interrupted := root / "interrupted"
  IO.FS.createDirAll interrupted
  IO.FS.writeFile (root / "lose-meter") ""
  let observing := attachment interrupted id
  ManagedIets.Telemetry.observe { observing with config.intervals := 3 } root attempt nonce source
  let saved ← IO.ofExcept (Json.parse (← IO.FS.readFile (interrupted / entry.fileName)))
  let some (short, [_, _]) := verify saved | throw (IO.userError "lost complete interval on meter loss")
  expect (short.profile.points.size == 1 && short.stopped == .sourceUnavailable)
    "reported a partial interval or continued after loss"
  -- Start with just the marker. Lose the manager after one reading and
  -- before the first complete interval. Only the meter binding survives.
  let commands := root / "retry-commands"
  let dest := root / "retry-samples"
  IO.FS.createDir commands
  IO.FS.createDir dest
  let startFile := commands / s!"{nonce}.started.json"
  let pin := commands / s!"{nonce}.meter.json"
  -- Before any pin exists, labels alone would let another operation claim
  -- the first meter. Omitting the source or narrowing an invalid byte also fails.
  let retry := attachment dest id
  let legacy := Json.obj ((← IO.ofExcept mark.getObj?).erase "source")
  let oversized := mark.setObjVal! "source" (toJson (source.data.map fun byte => byte.toNat + 256))
  for (candidate, expected) in [(wire, attributed 8), (legacy.compress, source), (oversized.compress, source)] do
    IO.FS.writeFile startFile candidate
    IO.FS.writeFile (root / "queries") ""
    ManagedIets.Telemetry.observe retry commands attempt nonce expected
    expect ((← IO.FS.readFile (root / "queries")).isEmpty && !(← pin.pathExists) &&
      (← dest.readDir).isEmpty) "unattributed start queried or bound the first meter"
  expect (ManagedIets.Telemetry.checked target legacy.compress raw).isSome
    "legacy interval replay unexpectedly required a report attribution"
  IO.FS.writeFile startFile wire
  -- The attachment opens its counters between two manager observations.
  -- A crossed second answer must not consume the first binding, even
  -- though the original manager labels return on any later query.
  let race := root / "attach-race"
  for tool in [some stat, none] do
    for mode in ["invocation", "group", "unavailable"] do
      IO.FS.writeFile race mode
      IO.FS.writeFile (root / "queries") ""
      ManagedIets.Telemetry.observe { retry with config.stat := tool } commands attempt nonce source
      expect (!(← pin.pathExists) && (← dest.readDir).isEmpty &&
        (← IO.FS.readFile (root / "queries")) == "called\ncalled\n")
        s!"bound a meter after {mode} during attachment"
  IO.FS.removeFile race
  -- Leave four successful queries for attachment and the first read brackets.
  IO.FS.writeFile (root / "queries") "called\ncalled\n"
  let observe := fun cfg => ManagedIets.Telemetry.observe cfg commands attempt nonce source
  observe retry
  let saved ← IO.FS.readFile pin
  expect ((← dest.readDir).isEmpty &&
      (← IO.FS.readFile (root / "queries")) == String.join (List.replicate 7 "called\n") &&
      ManagedIets.Telemetry.acceptsBinding saved wire retry.config original &&
      saved == (← IO.FS.readFile (root / s!"{nonce}.meter.json")))
    "first observation failed to retain its meter before a complete interval"
  IO.FS.removeFile (root / "lose-meter")
  let #[point] := record.profile.points | throw (IO.userError "expected one interval")
  expect (point.cpuUsec == some 0 && point.memoryBytes == some 103 && point.runnableMilli.isNone &&
    record.reference == .postSpawn && record.profile.kind == .evaluation &&
    record.profile.execution == ⟨id.val, "72/9", nonce⟩) "misattributed managed interval"
  -- Keep the manager labels and increasing counters while replacing the directory.
  expect (← attach (some (root / "absent-stat"))).isNone "downgraded missing stat to path-only"
  let some legacy ← attach none | throw (IO.userError "no path-only meter")
  let prior := root / "original"
  IO.FS.rename (root / unit) prior
  IO.FS.createDir (root / unit)
  IO.FS.writeFile (root / unit / "cpu.stat") "usage_usec 106\n"
  IO.FS.writeFile (root / unit / "memory.current") "140\n"
  expect (← original.read).isNone "accepted a replacement cgroup under unchanged manager labels"
  let some old ← legacy.read | throw (IO.userError "lost pinned test handles")
  expect (old.cpuUsec == some 71 && old.memoryBytes == some 103) "followed replacement counter paths"
  let some current ← attach (some stat) | throw (IO.userError "replacement inaccessible")
  let some fresh ← current.read | throw (IO.userError "missing replacement readings")
  expect (fresh.cpuUsec == some 106 && fresh.memoryBytes == some 140) "wrong replacement counters"
  for scope in [current.scope, legacy.scope] do
    let changed := { seg with target.scope := scope }
    expect (← changed.reopen root run snap).isNone "reopened a retained reading under another epoch"
  expect (← seg.reopen root run snap).isSome "replay improperly required a live directory"
  let refuse := fun cfg => do
    IO.FS.writeFile (root / "queries") ""
    observe cfg
    expect ((← dest.readDir).isEmpty && (← IO.FS.readFile pin) == saved &&
        (← IO.FS.readFile (root / "queries")) == "called\ncalled\n")
      "observer retry sampled a changed binding or replaced its pin"
  refuse retry
  IO.FS.rename (root / unit) (root / "replacement")
  IO.FS.rename prior (root / unit)
  refuse { retry with config.stat := none }
  refuse { retry with config.workKey := "changed" }
  IO.FS.writeFile startFile (wire ++ "\n")
  refuse retry
  IO.FS.writeFile startFile wire
  let resumed := root / "resumed"
  IO.FS.createDir resumed
  observe (attachment resumed id)
  let again ← IO.ofExcept (Json.parse (← IO.FS.readFile (resumed / entry.fileName)))
  expect ((verify again).isSome && (← IO.FS.readFile pin) == saved)
    "the original binding failed to resume into a fresh recording directory"
  checkSeries root (attachment (root / "series") id) target original current legacy
    wire saved source (attributed 8)
  let other ← JournalAuthority.fresh
  for (label, authority, key) in [("wrong-owner", other, attempt), ("wrong-run", id, ⟨73, 9⟩),
      ("wrong-number", id, ⟨72, 10⟩), ("replaced", id, attempt)] do
    let dest := root / label
    IO.FS.createDirAll dest
    IO.FS.writeFile (root / "queries") ""
    ManagedIets.Telemetry.observe (attachment dest authority) root key nonce source
    expect ((← dest.readDir).isEmpty && (← IO.FS.readFile (root / "queries")) ==
      (if label == "replaced" then "called\n" else "")) s!"marker reuse at {label}"

private inductive Mode where
  | joined | unconfirmed | retired | consumed | competing | fenced
  deriving BEq

open Hydra.Completion Hydra.Controller.RemoteEvaluationWork in
-- Delay submission across retirement or consume begin before an uncertain
-- spawn. For launched commands, withhold the manager reply after exit.
private def checkMeteredGrant (dir : System.FilePath) (worker sqlite manager job ctl : String)
    (mode : Mode) : IO Unit := do
  let racing := mode == .competing || mode == .fenced
  let joined := mode == .joined || mode == .competing
  let delayed := mode == .retired || mode == .consumed
  let manager := if delayed then (dir / "absent-manager").toString else manager
  let samples := dir / "samples"
  IO.FS.createDirAll samples
  IO.FS.writeFile (dir / "status-code") (if joined then "0" else "7")
  let owner : ManagedIets.Detached.Authority := ⟨⟨dir, manager, worker⟩, sqlite, dir / "journal.sqlite"⟩
  owner.validate
  let id ← JournalAuthority.SQLite.provision sqlite owner.database
  let handle ← SQLiteJournal.openProtected sqlite owner.database id
  let meter : ManagedIets.Telemetry.Config := ⟨samples, ctl, dir, "worker", "kind", "jobs", 3, 1, none⟩
  let profile : Profiles.Profile := ⟨"jobs", samples.toString, #[],
    ← IetsDurableEvaluator.bindingDescriptor true (some job)⟩
  let start := owner.start none (some id) (some meter)
  let service ← Profiles.openService handle.store job #[profile] (managedIets := some start)
  let ledger ← ResourceReservedSQLite.openStore sqlite (dir / "ledger.sqlite") "meter" #[⟨"cpu", 2⟩]
  let some pin := ledger.authority.lineage | throw (IO.userError "missing original history")
  let reopen := ResourceReservedSQLite.openPinnedStore sqlite (dir / "ledger.sqlite") "meter" #[⟨"cpu", 2⟩] pin
  let prepare := fun (number : UInt64) (expected : Option Nat) => do
    let work ← IO.ofExcept (Descriptor.create ⟨72, number⟩ id.val profile.key (profile.binding job)
      ⟨Array.replicate 32 number.toUInt8⟩ (requiresAuthority := true))
    let charged ← IO.ofExcept (ResourceReservation.Binding.encode ⟨work.encode, #[⟨"cpu", 1⟩]⟩)
    let call : GrantCall := ⟨⟨72, 0⟩, number, ⟨17, expected, charged⟩⟩
    return (call, work)
  let grant := fun (number : UInt64) (expected : Option Nat) => do
    let (call, work) ← prepare number expected
    ledger.authority.reserve call.key
    let .grant (.recorded (.granted n)) ← ledger.authority.grant call.key call.operation call.request
      | throw (IO.userError "metered grant failed")
    expect (n == number.toNat - 9) "wrong metered assignment"
    return (call, work)
  let (call, work) ← grant 9 none
  let serveOnce := fun (pool : ResourceReservation.Store) (request : GrantCall) timeout (handler : _root_.Grpc.Server) => do
    let socket ← Std.Async.TCP.Socket.Server.mk
    try
      socket.bind (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, 0⟩)
      socket.listen 1
      let .v4 address ← socket.getSockName | throw (IO.userError "expected IPv4")
      let serverTask ← IO.asTask (prio := .dedicated) (do
        let connection ← socket.accept
        try
          H2.serveTransportAsync (H2.tcpTransportAsync connection) (Grpc.Start.handlerFor handler)
        finally
          connection.close : Std.Async.Async Unit).block
      let route := Endpoint.grpcProtected id 17 ⟨"127.0.0.1", address.port, timeout⟩
      return (← NamedCapacity.begin pool route request, serverTask)
    finally
      socket.close
  let queue := dir / "queue"
  if racing then
    -- Preserve both service submissions without delivering either owner.
    IO.FS.writeFile queue ""
    let (result, task) ← serveOnce ledger call 10000 (Grpc.Start.register _root_.Grpc.Server.empty
      service (some (id, handle.prelaunch)))
    IO.ofExcept (← IO.wait task)
    let .error (.start _) := result | throw (IO.userError "queued owner acknowledged Start")
    expect (((← IO.FS.readFile queue).splitOn "\n").length == 2) "first Start did not queue one owner"
  let current ← SQLiteJournal.openProtected sqlite owner.database id
  let active ← Profiles.openService current.store job #[profile] (managedIets := some start)
  let listener ← Std.Async.TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, 0⟩)
    listener.listen 8
    let .v4 addr ← listener.getSockName | throw (IO.userError "expected IPv4")
    let endpoint := Endpoint.grpcProtected id 17 ⟨"127.0.0.1", addr.port, 10000⟩
    let pages := Grpc.registerBounded _root_.Grpc.Server.empty
      (SQLiteJournal.readBounded sqlite owner.database (some id)) (some id)
    let server := Grpc.Start.register pages active (some (id, current.prelaunch))
    let peer ← IO.asTask (prio := .dedicated) (do
      let calls := if racing || mode == .retired then 4 else if delayed then 2 else 3
      for _ in [:calls] do
        let socket ← listener.accept
        try
          H2.serveTransportAsync (H2.tcpTransportAsync socket) (Grpc.Start.handlerFor server)
        finally
          socket.close : Std.Async.Async Unit).block
    let submitted ← NamedCapacity.begin (← reopen) endpoint call
    let (next, replacementWork) ← grant 10 (some 0)
    let (third, _) ← prepare 11 (some 1)
    let .reservationRefused ← ledger.authority.grant third.key third.operation third.request
      | throw (IO.userError "overlap exceeded the two available slots")
    let #[load] ← ledger.capacity | throw (IO.userError "missing capacity")
    expect (load.limit == 2 && load.held == 2 &&
      (← ledger.authority.lookupGrantReceipt third.key third.operation third.request).isNone)
      "capacity refusal displaced an assignment or left a grant receipt"
    if mode == .retired || mode == .joined then
      -- Admit just the successor's journal permission. No command uses it.
      let create ← Profiles.openService handle.store job #[profile] (managedIets := some fun key p exe token =>
        handle.store.begin key (Profiles.journalBinding (p.binding exe) (some token)))
      let release ← IO.Promise.new (α := Unit)
      let hidden ← IO.mkRef (none : Option ByteArray)
      let first := _root_.Grpc.Server.empty.registerClientStream Grpc.Start.Wire.serviceName
        Grpc.Start.Wire.authorityMethod fun frames => do
          let reply ← Grpc.Start.Authority.handle create id frames
          if reply.2.code == .ok then hidden.set (some reply.1)
          IO.wait release.result!
          return reply
      let ((lost, task), raw) ← try
        let result ← serveOnce ledger next 2000 first
        pure (result, ← hidden.get)
      finally release.resolve ()
      discard (IO.wait task)
      let .error (.start (.transport (.timeExpired ..))) := lost | throw (IO.userError "expected lost reply")
      let some bytes := raw | throw (IO.userError "replacement was never admitted")
      let .ok receipt := Grpc.Start.Authority.decodeReply id
        ⟨replacementWork.attempt, profile.key, profile.binding job, replacementWork.operation⟩ bytes
        | throw (IO.userError "hidden reply mismatched the replacement")
      let .admitted := receipt.value | throw (IO.userError "replacement was already admitted")
      let journal ← SQLiteJournal.openProtected sqlite owner.database id
      let retry ← Profiles.openService journal.store job #[profile] (managedIets := some start)
      let pool ← reopen
      let (result, task) ← serveOnce pool next 10000 (Grpc.Start.register _root_.Grpc.Server.empty
        retry (some (id, journal.prelaunch)))
      IO.ofExcept (← IO.wait task)
      let .ok .existing := result | throw (IO.userError "replacement reacquired permission")
      let .page observed ← journal.store.reader.readPage replacementWork.attempt 0 1
        | throw (IO.userError "replacement missing")
      expect (observed.source == replacementWork.source && observed.terminal.isNone &&
        observed.reports.isEmpty && (← pool.authority.held).size == 2) "lost overlap after restart"
    let checkCharges := fun (released : Bool) => do
      let pool ← reopen
      let held ← pool.authority.held
      let #[load] ← pool.capacity | throw (IO.userError "missing reopened capacity")
      expect (held.contains (call.key, 1) && held.contains (call.key, 0) == !released &&
        held.size == (if released then 1 else 2) && load.held == held.size &&
        (← pool.authority.lookupGrantReceipt call.key call.operation call.request) ==
          some (.recorded (.granted 0))) "wrong retained charges or original receipt"
    let settle := NamedCapacity.settleSuperseded executionDecoder ledger endpoint call 0 (·.quiescent true)
    if racing then
      let .error (.start _) := submitted | throw (IO.userError "second queued Start confirmed")
      let [first, second, ""] := (← IO.FS.readFile queue).splitOn "\n"
        | throw (IO.userError "expected two submitted owners")
      let read := fun (path : String) => do
        let wire ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
        return (← IO.ofExcept (wire.getObjValAs? String "nonce"), wire.setObjVal! "nonce" .null)
      let (a, left) ← read first
      let (b, right) ← read second
      expect (first != second && a != b && left == right &&
        (← SQLiteJournal.readBeginSource sqlite owner.database (some id) work.attempt).isNone)
        "a queued owner changed the request or consumed permission"
      checkCharges false
      let request : Prelaunch.Request :=
        ⟨work.attempt, work.profile, work.profileBinding.toUTF8, work.operation⟩
      let replay := fun (path : String) => do
        let (key, .ok .existing) ← ManagedIets.Detached.execute path
          | throw (IO.userError "late owner reacquired launch permission")
        expect (key == work.attempt) "wrong delayed attempt"
      let children := dir / "children"
      if mode == .fenced then
        let .ok (.settled e .stale true) ← settle | throw (IO.userError "lost prelaunch race")
        expect (e.descriptor == work && e.assignment == 0 && e.terminal.reportCount == 0 &&
          e.terminal.outcome == Prelaunch.outcome && e.joined.isNone) "wrong prelaunch seal"
        checkCharges true
        replay second
        replay first
        let reopened ← SQLiteJournal.openProtected sqlite owner.database id
        let .replayed ← Prelaunch.apply reopened.prelaunch request | throw (IO.userError "lost refusal")
        expect (!(← children.pathExists) && !(← dir.readDir).any (·.fileName.endsWith ".command.json"))
          "retired owner ran"
      else
        let task ← IO.asTask (prio := .dedicated) (ManagedIets.Detached.execute second)
        try
          let awaitFile := fun (path : System.FilePath) => do
            let deadline := (← IO.monoMsNow) + 15000
            while !(← path.pathExists) do
              if (← IO.monoMsNow) ≥ deadline then throw (IO.userError s!"missing {path}")
              IO.sleep 20
          awaitFile children
          replay first
          let reopened ← SQLiteJournal.openProtected sqlite owner.database id
          let .occupied ← Prelaunch.apply reopened.prelaunch request | throw (IO.userError "retired live child")
          let .page page ← reopened.store.reader.readPage work.attempt 0 1
            | throw (IO.userError "missing running owner")
          expect (page.source == work.source && page.terminal.isNone && page.reports.isEmpty)
            "wrong source or premature report"
          IO.FS.writeFile (dir / "proceed") ""
          awaitFile (dir / "exited")
          let .ok .open ← settle | throw (IO.userError "child exit released the charge")
          checkCharges false
        finally
          IO.FS.writeFile (dir / "proceed") ""
          IO.FS.writeFile (dir / "release") ""
        let (key, .ok (.sealed 1 (.ok ()))) ← IO.ofExcept (← IO.wait task)
          | throw (IO.userError "second owner failed to seal")
        let [pid, ""] := (← IO.FS.readFile children).splitOn "\n"
          | throw (IO.userError "expected exactly one evaluator child")
        expect (key == work.attempt && pid.toNat?.isSome) "unknown child"
        let .ok (.awaitingQuiescence _) ← NamedCapacity.settleSuperseded executionDecoder
          (← reopen) endpoint call 0 (fun _ => pure false) | throw (IO.userError "ignored quiescence")
        checkCharges false
        let .ok (.settled e .stale true) ← settle | throw (IO.userError "missing release")
        let #[sample] := (← samples.readDir).filter (·.fileName.endsWith ".json")
          | throw (IO.userError "missing unique command recording")
        let command := (sample.fileName.dropEnd 5).toString
        expect (e.descriptor == work && e.assignment == 0 && e.terminal.reportCount == 1 &&
          e.terminal.outcome == .completed && e.joined.map (·.unit) == some (ManagedIets.commandUnit command))
          "wrong owner settled"
      checkCharges true
      IO.ofExcept (← IO.wait peer)
      return
    if delayed then
      let .error (.start _) := submitted | throw (IO.userError "absent manager acknowledged Start")
      let #[file] := (← dir.readDir).filter (·.fileName.endsWith ".capture.json")
        | throw (IO.userError "no delayed capture")
      let saved ← IO.ofExcept (Json.parse (← IO.FS.readFile file.path))
      let nonce ← IO.ofExcept (saved.getObjValAs? String "nonce")
      let request : Prelaunch.Request :=
        ⟨work.attempt, work.profile, work.profileBinding.toUTF8, work.operation⟩
      expect ((← ledger.authority.held).size == 2) "uncertain Start lost a charge"
      if mode == .retired then
        let .ok (.settled evidence .stale true) ← settle
          | throw (IO.userError "unused superseded grant did not retire")
        expect (evidence.descriptor == work && evidence.assignment == 0 &&
          evidence.terminal.reportCount == 0 && evidence.terminal.outcome == Prelaunch.outcome &&
          evidence.joined.isNone) "wrong retirement evidence"
        let reopened ← SQLiteJournal.openProtected sqlite owner.database id
        let .replayed ← Prelaunch.apply reopened.prelaunch request | throw (IO.userError "lost retirement")
        let (_, .ok .existing) ← ManagedIets.Detached.execute file.path.toString
          | throw (IO.userError "delayed handoff reacquired launch permission")
        IO.FS.removeFile (dir / s!"{nonce}.begin.json")
        IO.FS.writeFile file.path (saved.setObjVal! "operation" (toJson (Array.replicate 32 8))).compress
        let (_, .error .beginConflict) ← ManagedIets.Detached.execute file.path.toString
          | throw (IO.userError "changed token acquired launch permission")
        let .page page ← reopened.store.reader.readPage work.attempt 0 1
          | throw (IO.userError "missing protected record")
        expect (page.source == work.source && page.reports.isEmpty &&
          page.terminal.map (·.outcome) == some Prelaunch.encodedOutcome &&
          !(← dir.readDir).any (·.fileName.endsWith ".command.json")) "retired producer ran"
      else
        let (_, .ok (.unsealed 0 (.error (.processFailed _)))) ← ManagedIets.Detached.execute file.path.toString
          | throw (IO.userError "expected uncertain command submission after begin")
        let .ok .open ← settle | throw (IO.userError "unsealed attempt was released")
        let .occupied ← Prelaunch.apply handle.prelaunch request | throw (IO.userError "retired a consumed grant")
      let .replayed ← start work.attempt profile job work.operation | throw (IO.userError "restart lost binding")
      let held ← ledger.authority.held
      expect (held.contains (call.key, 1) && held.contains (call.key, 0) == (mode == .consumed))
        "settlement changed the wrong hold"
      checkCharges (mode == .retired)
      IO.ofExcept (← IO.wait peer)
      return
    let .ok .admitted := submitted | throw (IO.userError "metered Start failed")
    let deadline := (← IO.monoMsNow) + 15000
    while !(← (dir / "exited").pathExists) do
      if (← IO.monoMsNow) ≥ deadline then throw (IO.userError "missing metered exit")
      IO.sleep 20
    let #[file] := (← samples.readDir).filter (·.fileName.endsWith ".json")
      | throw (IO.userError "missing metered recording")
    let nonce := (file.fileName.dropEnd 5).toString
    let wire ← IO.FS.readFile (dir / s!"{nonce}.started.json")
    let execution : Usage.Execution := ⟨id.val, work.attempt, nonce⟩
    let some (invocation, started) := ManagedIets.Telemetry.readMarker execution wire
      | throw (IO.userError "wrong producer marker")
    let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile file.path))
    let unit := ManagedIets.commandUnit nonce
    let target : PhaseTelemetry.Target := ⟨execution, invocation, meter.worker, meter.workKey,
      ⟨"linux-cgroup-v2", unit, .resourceGroup, some .charged⟩, started⟩
    let some (record, [first, last]) := ManagedIets.Telemetry.checked target wire raw
      | throw (IO.userError "metered command recording does not replay")
    let claim : ManagedIets.ExitClaim := ⟨work.attempt, work.source, .nixEvalJobs, job, #[], samples.toString, dir, nonce⟩
    expect (record.reference == .postSpawn && record.profile.kind == .evaluation && record.profile.points.size == 1 &&
      record.profile.execution == ⟨id.val, "72/9", nonce⟩ && record.profile.citation.build == invocation &&
      (← IO.ofExcept (raw.getObjValAs? String "unit")) == unit && (← claim.observe 1) == 0)
      "metered command identity changed"
    expect ((← claim.completion 1 7) == (0, none) && (← claim.completion 1 0) == (0, some unit))
      "logical command exit was confused with manager confirmation"
    let seg : ManagedIets.Telemetry.Segment := ⟨target, first.clockUsec, last.clockUsec, 7⟩
    let snap : ManagedIets.Telemetry.Snapshot := ⟨wire, ← IO.FS.readFile file.path⟩
    let expected := meteredReport ++ "\n"
    expect (← claim.reportSample handle 0 expected.toUTF8 seg samples snap).isNone
      "sample without a joined report"
    let .ok .open ← settle | throw (IO.userError "command exit supplied a premature seal")
    expect ((← ledger.authority.held).size == 2) "sampling released a hold"
    IO.FS.writeFile (dir / "release") ""
    awaitCapture dir
    let evidence ← match ← settle with
      | .ok (.settled e .stale true) => do
        expect (joined && e.joined.map (·.unit) == some unit) "wrong stale release"
        pure e
      | .ok (.awaitingQuiescence e) => do
        expect (!joined && e.joined.isNone) "missing command join"
        pure e
      | _ => throw (IO.userError "wrong metered settlement")
    IO.ofExcept (← IO.wait peer)
    let reopened ← SQLiteJournal.openProtected sqlite owner.database id
    let sample := fun (c : ManagedIets.ExitClaim) ordinal (line : String) =>
      c.reportSample reopened ordinal line.toUTF8 seg samples snap
    expect ((← sample claim 0 expected).isSome == joined)
      "report and command join did not identify the retained sample"
    if joined then
      -- Substitute the same crossed marker on disk and in the supplied
      -- snapshot. Independent interval checks alone still accept both files.
      let mark ← IO.ofExcept (Json.parse wire)
      let other := mark.setObjVal! "source" (toJson (replacementWork.source.data.map UInt8.toNat))
      let crossed := {snap with marker := other.compress}
      let path := dir / s!"{nonce}.started.json"
      IO.FS.writeFile path crossed.marker
      try
        expect ((← seg.reopen dir samples crossed).isSome &&
          (← claim.reportSample reopened 0 expected.toUTF8 seg samples crossed).isNone)
          "report accepted a sample labelled by another operation"
      finally IO.FS.writeFile path wire
      expect (← sample claim 0 expected).isSome "restoring the marked source lost the joined sample"
    expect ((← sample claim 0 (expected.replace "first" "other")).isNone &&
      (← sample claim 1 expected).isNone &&
      (← sample { claim with source := replacementWork.source } 0 expected).isNone)
      "accepted a different report, ordinal or source"
    let some live ← ledger.authority.dispatch next.key | throw (IO.userError "successor displaced")
    let held ← ledger.authority.held
    expect (evidence.descriptor == work && evidence.assignment == 0 &&
      evidence.terminal.outcome == .completed && evidence.terminal.reportCount == 1 &&
      live.descriptor == next.request.descriptor && live.assignment == 1 &&
      held.contains (call.key, 1) && held.contains (call.key, 0) == !joined)
      "old settlement affected the wrong hold"
    checkCharges joined
  finally
    listener.close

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
  let some tools := (System.FilePath.mk chmod).parent | throw (IO.userError "expected coreutils path")
  let prelude := s!"tools='{tools}'\n"
  let meter ← script "metered" (prelude ++ meteredManager)
  let sampling ← script "waitForSample" (prelude ++ meteredJob)
  let ctl ← script "show" showUnit
  for (label, mode) in [("joined", Mode.joined), ("unconfirmed", .unconfirmed),
      ("retired", .retired), ("consumed", .consumed), ("competing", .competing), ("fenced", .fenced)] do
    checkMeteredGrant (root / label) worker sqlite meter sampling ctl mode
  checkMarker root (tools / "stat") worker sqlite meter sampling ctl
  let job ← script "oneJob" oneJob
  checkReceipts root worker sqlite (← script "wrapper" wrapper) job
  checkDuplicate root worker sqlite (← script "duplicate" (prelude ++ duplicateManager)) job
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
