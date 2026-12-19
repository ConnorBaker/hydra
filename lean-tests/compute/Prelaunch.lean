import HydraEvaluationShards.ParallelEvaluation
import HydraEvaluationNixCache.Profiles
import HydraEvaluationApi.Prelaunch
import HydraEvaluationSQLite.Journal
import HydraEvaluationNixCacheLaws.Profiles

open Hydra.Evaluator Hydra.Evaluator.Journal

private def checkPage {Report : Type} (request : Prelaunch.Request)
    (reader : Reader ByteArray Report IetsJournal.ObservedTerminal) : IO Unit := do
  let .page page ← reader.readPage request.attempt 0 1
    | throw (IO.userError "no retained prelaunch observation")
  let some marker := page.terminal | throw (IO.userError "prelaunch left the attempt open")
  unless page.attempt == request.attempt && page.source == request.source && page.start == 0 &&
      page.reports.isEmpty && marker.reportCount == 0 && marker.outcome.joined.isNone &&
      marker.outcome.outcome == Prelaunch.outcome do
    throw (IO.userError "prelaunch changed the binding or supplied execution evidence")

def main (args : List String) : IO Unit := do
  let [sqlite, database] := args | throw (IO.userError "expected SQLITE DATABASE")
  let database : System.FilePath := ⟨database⟩
  let store ← SQLiteJournal.openJournal ⟨sqlite⟩ database
  let claim := SQLiteJournal.prelaunch ⟨sqlite⟩ database
  let executable := (database / "never-run").toString
  let profile : Profiles.Profile := { key := "jobs", source := "input.nix" }
  let token : ByteArray := ⟨Array.replicate 32 0⟩
  let request : Prelaunch.Request := ⟨⟨10, 0⟩, profile.key, profile.binding executable, token⟩
  for invalid in #[{ request with profile := "another" }, { request with operation := token.extract 0 31 },
      { request with profileBinding := "null".toUTF8 }, { request with profileBinding := ⟨#[255]⟩ }] do
    if (← (Prelaunch.apply claim invalid).toBaseIO).isOk then
      throw (IO.userError "an invalid request reached the journal")
    let .unknown ← store.reader.readPage request.attempt 0 1
      | throw (IO.userError "invalid request bound an attempt")

  let loseReply : Journal.Prelaunch ByteArray ByteArray := fun attempt source terminal => do
    let .created ← claim attempt source terminal | throw (IO.userError "unexpected initial receipt")
    throw (IO.userError "lost prelaunch reply")
  let .error failure ← (Prelaunch.apply loseReply request).toBaseIO
    | throw (IO.userError "uncertain prelaunch write returned success")
  unless failure.toString.contains "lost prelaunch reply" do throw failure
  let reopened ← SQLiteJournal.openJournal ⟨sqlite⟩ database
  let .replayed ← Prelaunch.apply claim request | throw (IO.userError "lost prelaunch receipt")
  let .conflict ← Prelaunch.apply claim { request with operation := ⟨Array.replicate 32 1⟩ }
    | throw (IO.userError "a changed token recovered the original receipt")
  let changed := { profile with source := "different.nix" }
  let .conflict ← Prelaunch.apply claim { request with profileBinding := changed.binding executable }
    | throw (IO.userError "a changed profile recovered the original receipt")

  let worker ← Profiles.openService reopened executable #[profile]
  let .ok .existing ← worker.start ⟨request.attempt, profile.key⟩ request.profileBinding token
    | throw (IO.userError "delayed Start admitted a producer after prelaunch")
  let launches ← IO.mkRef 0
  let .ok .existing ← Capture.runStream reopened request.attempt request.source
      (fun _ => launches.modify (· + 1)) (id : ByteArray → ByteArray) (fun _ => none)
    | throw (IO.userError "delayed capture did not observe the binding")
  unless (← launches.get) == 0 do throw (IO.userError "delayed capture entered the producer")
  checkPage request (IetsJournal.executionReader reopened.reader)

  -- Even an identical ordinary terminal cannot create prelaunch provenance.
  let ordinary := { request with attempt := ⟨10, 1⟩ }
  let .created ← reopened.begin ordinary.attempt ordinary.source
    | throw (IO.userError "could not establish a competing ordinary begin")
  let .occupied ← Prelaunch.apply claim ordinary | throw (IO.userError "prelaunch stole an open attempt")
  let .sealed ← reopened.seal ordinary.attempt ⟨0, IetsJournal.encodeTerminal Prelaunch.outcome⟩
    | throw (IO.userError "ordinary producer could not seal")
  checkPage ordinary (IetsJournal.executionReader reopened.reader)
  let .occupied ← Prelaunch.apply claim ordinary | throw (IO.userError "ordinary seal became prelaunch")

  let input : Hydra.Controller.ParallelEvaluation.Input := {
    invocation := "parent", snapshot := "snapshot".toUTF8, context := "context".toUTF8
    source := profile.source, executable, operation := some token, inventoryRowLimit := some 8 }
  let geometry ← IO.ofExcept (ShardPlanner.geometry 1 1 1)
  let some chunk := (List.finRange geometry.count).head? | throw (IO.userError "missing shard")
  let mixed := Hydra.Controller.ParallelEvaluation.profileFor input geometry chunk "mixed" "worker" "origin"
  let some mode ← IO.ofExcept (IetsInventoryProfile.ofDescriptor mixed.bindingDescriptor)
    | throw (IO.userError "missing mixed mode")
  let shard : Prelaunch.Request := ⟨⟨11, 0⟩, mixed.key, mixed.binding executable, token⟩
  let .created ← Prelaunch.apply claim shard | throw (IO.userError "mixed prelaunch failed")
  checkPage shard (mode.executionReader shard.attempt shard.source reopened.reader)
  IO.println "Attributed prelaunch replay, occupied attempts and delayed Start passed"
