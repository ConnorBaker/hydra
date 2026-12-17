import HydraEvaluationRpc.Grpc.Client
import HydraEvaluationRpc.Grpc.Start.Client
import HydraEvaluation.ManagedIets.JoinReceipt
import HydraEvaluation.IetsJournal

/-! Authority-qualified observations for the managed PostgreSQL guest.
The client keeps the first report as an independent byte witness. -/

open Lean Hydra.Evaluator

private def expect (ok : Bool) (message : String) : IO Unit :=
  unless ok do throw (IO.userError message)

def main (args : List String) : IO Unit := do
  let [phase, config, host, port, witness, owner, other] := args
    | throw (IO.userError "expected PHASE CONFIG HOST PORT WITNESS OWNER OTHER")
  let some port := port.toNat? | throw (IO.userError "expected a port")
  let endpoint : Grpc.Endpoint := ⟨host, port.toUInt16, 15000⟩
  let settings ← IO.ofExcept (Json.parse (← IO.FS.readFile config))
  let id ← IO.ofExcept ((settings.getObjValAs? String "prelaunchAuthority").bind JournalAuthority.parse)
  let profiles ← IO.ofExcept (settings.getObjValAs? (Array Profiles.Profile) "profiles")
  let fresh := phase == "fresh"
  let some profile := profiles.find? (·.key == if fresh then "fresh" else "gated")
    | throw (IO.userError "missing managed profile")
  let executable ← IO.ofExcept (settings.getObjValAs? String "iets")
  let attempt : Journal.Attempt := ⟨89, if fresh then 2 else 1⟩
  let request : Profiles.Request := ⟨attempt, profile.key⟩
  let operation : ByteArray := ⟨Array.replicate 32 (if fresh then 20 else 19)⟩
  let binding := profile.binding executable
  let source := Profiles.journalBinding binding (some operation)
  let start := fun authority token => Grpc.Start.startAtAuthorityOn endpoint authority request binding token
  if phase == "replay" then
    let .error (.status wrong) ← start (← JournalAuthority.fresh) operation
      | throw (IO.userError "missing journal refusal")
    expect (wrong.code == .failedPrecondition && wrong.message == "wrong evaluator authority")
      "wrong journal refusal"
    let .error (.status crossed) ← start id ⟨Array.replicate 32 21⟩
      | throw (IO.userError "missing operation refusal")
    expect (crossed.code == .failedPrecondition) "wrong operation refusal"
  let replay := phase == "replay" || phase == "sealed"
  let .ok receipt ← start id operation | throw (IO.userError s!"{phase} start unconfirmed")
  let expected : Profiles.Admission := if replay then .existing else .admitted
  expect (decide (receipt.value = expected)) "unexpected admission"
  let reader := (Grpc.readerAtAuthority endpoint id 65536).reader
  for _ in [:200] do
    let .page page ← reader.readPage attempt 0 2 | throw (IO.userError "missing admitted attempt")
    expect (page.source == source) "crossed source"
    if page.reports.isEmpty && page.terminal.isNone then
      IO.sleep 100
      continue
    let #[row] := page.reports | throw (IO.userError "expected exactly one report")
    let (report, _) ← IO.ofExcept (IetsJournal.decodeReport row.report)
    let .ok job := report.result | throw (IO.userError "expected a positive job")
    let #[("out", some output)] := job.outputs | throw (IO.userError "expected one concrete output")
    let suffix := s!"-managed-{profile.key}"
    expect (report.name == ["job"] && job.drvPath.endsWith (suffix ++ ".drv") && output.endsWith suffix)
      "wrong derivation"
    if replay then
      expect ((← IO.FS.readBinFile witness) == row.report) "first report changed"
    if phase == "start" || phase == "replay" then
      expect page.terminal.isNone "sealed before gate"
      if phase == "start" then IO.FS.writeBinFile witness row.report
      return
    let some terminal := page.terminal | do
      IO.sleep 100
      continue
    let seen ← IO.ofExcept (IetsJournal.decodeObservedTerminal attempt source terminal.outcome)
    expect (terminal.reportCount == 1 && seen.outcome == .completed) "wrong terminal"
    let some joined := seen.joined | throw (IO.userError "missing manager join")
    let claim : ManagedIets.JoinReceipt.Claim := ⟨id, attempt, source, .iets, joined.unit, 1, 0⟩
    expect ((← claim.confirmed owner) && !(← claim.confirmed other)) "wrong archive scope"
    IO.println claim.encode
    return
  throw (IO.userError s!"timed out during {phase}")
