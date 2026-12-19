import HydraEvaluationRpc.Grpc.Client
import HydraEvaluationRpc.Grpc.Start.Client
import HydraEvaluationNixCache.ManagedIets.JoinReceipt
import HydraEvaluation.ManagedIets.Descriptor
import HydraEvaluationNixCache.IetsJournal
import HydraEvaluationNixCacheLaws.ManagedIets.JoinReceipt

/-! Replace an evaluator listener without copying any worker state. Only
the PostgreSQL journal and fixture controls are shared. The test manager
models a detached owner and a synchronous command, without testing cgroups. -/

open Lean Hydra.Evaluator Hydra.Evaluator.Journal Std.Async Std.Net

private def expect (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

private def await (test : IO Bool) (why : String) : IO Unit := do
  for _ in [:400] do
    if ← test then return
    IO.sleep 50
  throw (IO.userError why)

private def unusedPort : IO UInt16 := do
  let listener ← TCP.Socket.Server.mk
  try
    listener.bind (.v4 ⟨IPv4Addr.ofParts 127 0 0 1, 0⟩)
    let .v4 address ← listener.getSockName | throw (IO.userError "expected IPv4")
    pure address.port
  finally
    listener.close

private def manager := r#"
set -eu
dir=${0%/*}
while [[ $1 != -- ]]; do shift; done
shift
case $2 in
  --capture-managed-iets-postgres)
    if [[ -f $dir/drop ]]; then
      "$tools/cp" "$3" "$dir/saved"
      : > "${3%.capture.json}.begin.pending"
    fi
    ( "$@" && echo 0 > "$dir/status" || echo 1 > "$dir/status"; : > "$dir/done" ) > "$dir/log" 2>&1 &
    ;;
  --execute-managed-iets)
    "$@"
    if [[ -f $dir/no-join ]]; then exit 1; fi
    ;;
  *) exit 2 ;;
esac
"#

private def producer := r#"
set -eu
dir=${0%/*}
echo command >> "$dir/commands"
printf '%s\n' '{"attrPath":["first"],"drvPath":"job.drv","outputs":{"out":null}}'
for ((i=0; i<1200; i++)); do
  if [[ -f $dir/release ]]; then exit 23; fi
  "$tools/sleep" .05
done
exit 1
"#

private def profile : Profiles.Profile := ⟨"jobs", "input", #[], some ManagedIets.profileDescriptor⟩
private def token : ByteArray := ⟨Array.replicate 32 1⟩

-- No SQLite fallback through wrapper variables or the search path.
private def command (worker : String) (args : Array String) : IO.Process.SpawnArgs :=
  { cmd := worker, args, env := #[("PATH", some ""), ("HYDRA_EVALUATOR_SQLITE", none)] }

private def listen (worker file : String) (id : JournalAuthority.Id)
    (body : Grpc.Endpoint → IO Unit) : IO Unit := do
  let ep : Grpc.Endpoint := ⟨"127.0.0.1", ← unusedPort, 10000⟩
  let child ← IO.Process.spawn (command worker #[file, s!"{ep.host}:{ep.port}"])
  try
    await (do
      if (← child.tryWait).isSome then throw (IO.userError "listener exited")
      return (← ((Grpc.readerAtAuthority ep id).reader.readPage ⟨1, 1⟩ 0 1).toBaseIO).isOk)
      "listener unavailable"
    body ep
  finally
    if (← child.tryWait).isNone then child.kill
    discard child.wait

-- Redeliver directly to the detached owner, bypassing the preliminary
-- listener lookup. The losing begin must acknowledge replay or conflict.
private def redeliver (root : System.FilePath) (worker : String) : IO Unit := do
  let saved ← IO.FS.readFile (root / "saved")
  let request ← IO.ofExcept (Json.parse saved)
  let nonce ← IO.ofExcept (request.getObjValAs? String "nonce")
  let handoff := root / "first" / s!"{nonce}.capture.json"
  let ack := root / "first" / s!"{nonce}.begin.json"
  -- A deliberately ambiguous target must fail both decoders before
  -- consumption. No SQLite executable or database exists at either path.
  let target ← IO.ofExcept (request.getObjVal? "authority")
  let mixed := (target.setObjVal! "sqlite" (toJson (root / "absent-tool"))).setObjVal! "database"
    (toJson (root / "absent-db"))
  let ambiguous := (request.setObjVal! "authority" mixed).compress
  for role in ["--capture-managed-iets", "--capture-managed-iets-postgres"] do
    IO.FS.writeFile handoff ambiguous
    let result ← IO.Process.output (command worker #[role, handoff.toString])
    expect (result.exitCode != 0 && (← handoff.pathExists)) "mixed journal handoff consumed"
  IO.FS.removeFile (ack.withExtension "pending")
  let other := (request.setObjVal! "operation" (toJson (Array.replicate 32 2))).compress
  for (wire, expected) in [(saved, "replayed"), (other, "conflict")] do
    IO.FS.writeFile handoff wire
    discard <| IO.Process.run (command worker #["--capture-managed-iets-postgres", handoff.toString])
    let reply ← IO.ofExcept (Json.parse (← IO.FS.readFile ack))
    expect (reply == Json.mkObj [("handoff", toJson wire), ("admission", toJson expected)]) "wrong begin"
    IO.FS.removeFile ack

def main (args : List String) : IO Unit := do
  let [path, worker, psql, bash, tools] := args | throw (IO.userError "expected root worker psql bash tools")
  let root : System.FilePath := ⟨path⟩
  let job := (root / "producer").toString
  for (name, script) in [("manager", manager), ("producer", producer)] do
    IO.FS.writeFile (root / name) s!"#!{bash}\ntools={tools}\n{script}"
    discard <| IO.Process.run {cmd := tools ++ "/chmod", args := #["+x", (root / name).toString]}
  let configure := fun (name : String) (epoch : Nat) (identity : Option JournalAuthority.Id) => do
    let directory := root / name
    IO.FS.createDir directory
    let config := Json.mkObj [
      ("postgresJournal", .mkObj [("service", "capture"), ("serviceFile", toJson (root / "service.conf")),
        ("epoch", toJson epoch)]), ("psql", toJson psql), ("profiles", toJson #[profile]), ("iets", toJson job),
      ("reportAdmissionBytes", toJson 65536), ("reportReconstructionBytes", toJson 65536),
      ("managedIets", .mkObj [("directory", toJson directory), ("systemdRun", toJson (root / "manager"))]),
      ("prelaunchAuthority", toJson (identity.map (·.val)))]
    let file := (root / s!"{name}.json").toString
    IO.FS.writeFile file config.compress
    pure file
  let initial ← configure "provision" 0 none
  let raw ← IO.Process.run (command worker #["--provision-journal", initial])
  let id ← IO.ofExcept (JournalAuthority.parse raw.trimAscii.toString)
  let binding := profile.binding job
  let source := Profiles.journalBinding binding (some token)
  let start := fun ep attempt => Grpc.Start.startAtAuthorityOn ep id ⟨attempt, profile.key⟩ binding token
  let prelaunch := fun ep attempt => Grpc.Start.prelaunchOn ep id ⟨attempt, profile.key, binding, token⟩
  let existing := fun ep attempt => do
    let .ok receipt ← start ep attempt | throw (IO.userError "replay failed")
    expect (decide (receipt.value = .existing)) "replacement restarted producer"
    let .ok stopped ← prelaunch ep attempt | throw (IO.userError "prelaunch failed")
    expect (decide (stopped.value = .occupied)) "prelaunch claimed a producer's attempt"
  let read := fun ep attempt => (Grpc.readerAtAuthority ep id 65536).reader.readPage attempt 0 2
  let openPrefix := fun ep attempt => do
    let .page page ← read ep attempt | return false
    return page.source == source && page.reports.size == 1 && page.terminal.isNone
  -- A slow independent owner can outlive the bounded acknowledgement
  -- even without a blocker. Confirm the committed prefix before release.
  let launch := fun ep attempt => do
    let decision ← start ep attempt
    await (openPrefix ep attempt) "missing open report after start"
    match decision with
    | .ok receipt => expect (decide (receipt.value = .admitted)) "fresh start replayed"
    | .error _ => existing ep attempt
  let finish := fun (sealed : Bool) => do
    IO.FS.writeFile (root / "release") ""
    await (root / "done").pathExists "owner did not finish"
    let log ← IO.FS.readFile (root / "log")
    expect ((← IO.FS.readFile (root / "status")) == "0\n") log
    unless sealed do expect (log.contains "terminal marker at 1 unconfirmed") log
    IO.FS.removeFile (root / "done")
    IO.FS.removeFile (root / "release")
  let attempt : Attempt := ⟨71, 1⟩
  let stale : Attempt := ⟨71, 2⟩
  let lost : Attempt := ⟨71, 3⟩
  try
    listen worker (← configure "first" 0 (some id)) id fun ep => do
      let .ok stopped ← prelaunch ep ⟨71, 0⟩ | throw (IO.userError "prelaunch rejected")
      expect (decide (stopped.value = .created)) "missing prelaunch decision"
      IO.FS.writeFile (root / "drop") ""
      let .error _ ← start ep attempt | throw (IO.userError "lost begin acknowledged")
      await (openPrefix ep attempt) "missing open report"
      IO.FS.removeFile (root / "drop")
      redeliver root worker
    let second ← configure "second" 0 (some id)
    listen worker second id fun ep => do
      let .ok rejected ← start ep ⟨71, 0⟩ | throw (IO.userError "missing prelaunch row")
      expect (decide (rejected.value = .existing)) "started prelaunch refusal"
      existing ep attempt
      expect (← openPrefix ep attempt) "replacement lost open report"
      let .error _ ← Grpc.Start.startAtAuthorityOn ep id ⟨attempt, profile.key⟩ binding ⟨Array.replicate 32 2⟩
        | throw (IO.userError "crossed operation accepted")
      finish true
      let .page page ← read ep attempt | throw (IO.userError "missing sealed attempt")
      let some terminal := page.terminal | throw (IO.userError "missing seal")
      let observed ← IO.ofExcept (IetsJournal.decodeObservedTerminal attempt source terminal.outcome)
      let .commandFailed 23 _ := observed.outcome | throw (IO.userError "lost exit code")
      let some joined := observed.joined | throw (IO.userError "missing join")
      let claim : ManagedIets.JoinReceipt.Claim := ⟨id, attempt, source, .iets, joined.unit, 1, 23⟩
      expect (terminal.reportCount == 1 && (← claim.confirmed (root / "first")) &&
        !(← claim.confirmed (root / "second"))) "replacement inherited local join archive"
      IO.FS.writeFile (root / "no-join") ""
      launch ep lost
      finish true
      let .page page ← read ep lost | throw (IO.userError "missing lost-manager attempt")
      let some marker := page.terminal | throw (IO.userError "missing command receipt")
      let result ← IO.ofExcept (IetsJournal.decodeObservedTerminal lost source marker.outcome)
      expect result.joined.isNone "command receipt became manager join"
      IO.FS.removeFile (root / "no-join")
      launch ep stale
      discard <| IO.Process.run (command worker #["--advance-journal-epoch", second])
    listen worker (← configure "third" 1 (some id)) id fun ep => do
      existing ep stale
      finish false
      existing ep stale
      expect (← openPrefix ep stale) "stale owner sealed after epoch cut"
      expect ((← IO.FS.readFile (root / "commands")) == "command\ncommand\ncommand\n") "duplicate launch"
    -- This positive cannot be exported. Only a before-append policy
    -- carried through to the independent owner blocks its journal row.
    let file ← configure "publishing" 1 (some id)
    let base ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
    let publication := Json.mkObj [
      ("nix", toJson (root / "missing-nix")), ("originStore", "daemon"), ("storeDir", "/nix/store"),
      ("cacheDirectory", toJson (root / "cache")), ("secretKey", toJson (root / "key")),
      ("signer", "fixture"), ("profile", toJson profile.key), ("timeoutMs", toJson 30000),
      ("selections", toJson #[Json.mkObj [("name", toJson #["first"]), ("output", "out")]])]
    let configured := base.setObjVal! "derivationPublication" publication
    let enabled := configured.setObjVal! "publishBeforeAppend" (toJson true)
    for invalid in [configured, base.setObjVal! "publishBeforeAppend" (toJson true)] do
      IO.FS.writeFile file invalid.compress
      let refusal ← IO.Process.output (command worker #["--estimate-input", file, profile.key])
      expect (refusal.exitCode != 0 && refusal.stderr.contains "requires derivationPublication and publishBeforeAppend")
        "accepted a partial publication policy"
    IO.FS.writeFile file enabled.compress
    IO.FS.writeFile (root / "release") ""
    let blocked : Attempt := ⟨71, 4⟩
    listen worker file id fun ep => do
      let decision ← start ep blocked
      await (root / "done").pathExists "publication owner did not finish"
      if let .ok receipt := decision then
        expect (decide (receipt.value = .admitted)) "fresh blocked attempt replayed"
      let log ← IO.FS.readFile (root / "log")
      expect (log.contains "report 0 unconfirmed" && (← IO.FS.readFile (root / "status")) == "0\n") log
      let .page page ← read ep blocked | throw (IO.userError "lost blocked begin")
      expect (page.source == source && page.reports.isEmpty && page.terminal.isNone)
        "failed export appended or sealed a report"
      existing ep blocked
      expect ((← IO.FS.readFile (root / "commands")) == "command\ncommand\ncommand\ncommand\n")
        "replay retried a failed export"
  finally
    IO.FS.writeFile (root / "release") ""
