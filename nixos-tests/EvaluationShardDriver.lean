import HydraEvaluationShards.ParallelEvaluation.Grpc
import Std.Sync.Mutex

open Lean
open Hydra.Controller.ParallelEvaluation
open Hydra.Evaluator

private def check (label : String) (condition : Bool) : IO Unit :=
  unless condition do throw (IO.userError label)

private def fixtureInput (source executable : String) : Input := {
    invocation := "native-shard-evaluation"
    snapshot := source.toUTF8
    context := "pure fixture with pinned Iets and no IFD".toUTF8
    source, executable
    args := #["--force-recurse", "--workers", "1", "--eval-store", "daemon"]
}

private def withChunks (use : (geometry : ShardPlanner.Geometry) → Fin geometry.count →
    Fin geometry.count → IO α) : IO α := do
  let geometry ← IO.ofExcept (ShardPlanner.geometry 2 2 1)
  let #[leftChunk, rightChunk] := geometry.chunks
    | throw (IO.userError "expected two Iets chunks")
  use geometry leftChunk rightChunk

private def profile (input : Input) (geometry : ShardPlanner.Geometry) (side : String)
    (chunk : Fin geometry.count) : Profiles.Profile :=
  profileFor input geometry chunk s!"native-{side}" s!"{side}-journal" s!"{side}-daemon"

private def encodeProfile (p : Profiles.Profile) : Json :=
  Json.mkObj [("key", toJson p.key), ("source", toJson p.source),
    ("evaluationArgs", toJson p.evaluationArgs), ("bindingDescriptor", toJson p.bindingDescriptor)]

private def printProfiles (input : Input) : IO Unit := withChunks fun geometry left right =>
  IO.println (Json.mkObj [("left", encodeProfile (profile input geometry "left" left)),
    ("right", encodeProfile (profile input geometry "right" right))]).compress

private def idleShard (input : Input) (geometry : ShardPlanner.Geometry) (side : String)
    (chunk : Fin geometry.count) (onRead : IO Unit) : Shard geometry Unit :=
  let configured := profile input geometry side chunk
  let binding := configured.binding input.executable
  { chunk, attempt := ⟨43, 1⟩, authority := s!"{side}-journal", originStore := s!"{side}-daemon"
    profile := configured.key
    calls := {
      openJournal := fun _ _ => pure (.ok (.admission .admitted))
      reader := ⟨fun attempt start _ => do
        onRead
        return .page ⟨attempt, binding, start, #[], none⟩⟩ } }

private def requireCancelled (result : Except PlanError (Result Unit)) : IO Unit := do
  let .ok result := result
    | throw (IO.userError "expected a valid cancellation fixture")
  let #[running, queued] := result.shards
    | throw (IO.userError "expected observations for both cancelled shards")
  check "only the running shard should have started" (running.started.isSome && queued.started.isNone)
  for shard in result.shards do
    let .error (.read .cancelled) := shard.outcome
      | throw (IO.userError "expected cancellation instead of another polling outcome")
    check "no reports should be consumed" (shard.cursor.next == 0)

private def checkCancellation (input : Input) : IO Unit := withChunks fun geometry left right => do
  let sharedFlag ← IO.Promise.new (α := Unit)
  let queued := idleShard input geometry "right" right (pure ())
  let noEvents := fun _ : Event => throw (IO.userError "idle shards cannot emit a report")
  let sharedPolling : Remote.Polling :=
    ⟨1, throw (IO.userError "a cancelled reader entered the idle wait"), sharedFlag.isResolved⟩
  let running := idleShard input geometry "left" left (sharedFlag.resolve ())
  requireCancelled (← run input geometry #[running, queued] 1 4 sharedPolling noEvents)

  let readStarted ← IO.Promise.new (α := Unit)
  let running := idleShard input geometry "left" left (readStarted.resolve ())
  let polling : Remote.Polling := { maxIdlePolls := 200, wait := IO.sleep 10 }
  let driver ← BaseIO.asTask (prio := .dedicated) do
    run input geometry #[running, queued] 1 4 polling noEvents
  let _ ← IO.wait readStarted.result?
  IO.cancel driver
  requireCancelled (← IO.wait driver)

private def drive (input : Input) (leftHost rightHost : String) (port : UInt16) :
    IO Unit := withChunks fun geometry leftChunk rightChunk => do
  let leftEndpoint : Grpc.Endpoint := { host := leftHost, port }
  let rightEndpoint : Grpc.Endpoint := { host := rightHost, port }
  let attempt : Journal.Attempt := ⟨43, 1⟩
  let left : Shard geometry Grpc.Start.Error := {
    chunk := leftChunk, attempt, authority := "left-journal", originStore := "left-daemon"
    profile := "native-left", calls := Calls.grpc leftEndpoint
  }
  let right : Shard geometry Grpc.Start.Error := {
    chunk := rightChunk, attempt, authority := "right-journal", originStore := "right-daemon"
    profile := "native-right", calls := Calls.grpc rightEndpoint
  }
  let events ← Std.Mutex.new (#[] : Array Event)
  let emit := fun event : Event => events.atomically (modify (·.push event))
  let polling : Remote.Polling := ⟨200, IO.sleep 50, pure false⟩
  let .ok result ← run input geometry #[left, right] 2 4 polling emit
    | throw (IO.userError "native driver rejected the fixture's two authorized chunks")
  check "native driver did not account for both successful report seals" result.allSuccessfulSeals
  check "native driver did not observe two new attempts" (result.shards.size == 2 &&
    result.shards.all fun observation => match observation.started with
      | some .admitted => observation.cursor.next == 1
      | _ => false)
  let rows ← events.atomically get
  check "expected one report per shard" (rows.size == 2)
  let observed ← #[left, right].mapM fun shard => do
    let some event := rows.find? (·.origin.chunk == shard.chunk.val)
      | throw (IO.userError "a shard did not emit its report")
    let side := if shard.chunk == left.chunk then "left" else "right"
    let binding := (profileFor input geometry shard.chunk shard.profile shard.authority
      shard.originStore).binding input.executable
    check "report attribution differs from its accepted shard binding"
      (event.origin.invocation == input.invocation && event.origin.snapshot == input.snapshot &&
        event.origin.context == input.context && event.origin.authority == shard.authority &&
        event.origin.originStore == shard.originStore && event.origin.binding == binding &&
        event.origin.attempt == attempt && event.ordinal == 0 && event.report.name == [side, "job"])
    let .ok job := event.report.result | throw (IO.userError s!"{side} produced a diagnostic")
    check "expected a derivation and its named debug output"
      (job.drvPath.startsWith "/nix/store/" && job.drvPath.endsWith ".drv" &&
        job.outputs.any fun (name, path) => name == "debug" && path.isSome)
    return (side, toJson job.drvPath)

  events.atomically (set (#[] : Array Event))
  let drift := { right with attempt := ⟨43, 2⟩, originStore := "changed-right-daemon" }
  let .ok replay ← run input geometry #[left, drift] 2 4 polling emit
    | throw (IO.userError "native driver rejected the complete inventory before checking the remote binding")
  let #[leftReplay, refused] := replay.shards
    | throw (IO.userError "native driver did not retain both drift-check outcomes")
  let some .existing := leftReplay.started
    | throw (IO.userError "unchanged shard did not replay its retained attempt")
  let .error (.opening (.status status)) := refused.outcome
    | throw (IO.userError "worker accepted or failed to interpret a changed origin binding")
  check "the changed binding must fail the worker's precondition" (status.code == .failedPrecondition)
  check "refused work must leave its cursor at zero and emit no reports"
    (refused.started.isNone && refused.cursor.next == 0 && !replay.allSuccessfulSeals &&
      (← events.atomically get).map (·.origin.chunk) == #[leftChunk.val])
  let .ok .unknown ← Grpc.readPage rightEndpoint drift.attempt 0 4
    | throw (IO.userError "the changed binding created a journal attempt")
  IO.println (Json.mkObj observed.toList).compress

def main : List String → IO Unit
  | ["profiles", source, executable] => printProfiles (fixtureInput source executable)
  | ["cancellation", source, executable] => checkCancellation (fixtureInput source executable)
  | ["drive", source, executable, leftHost, rightHost, port] => do
    let some number := port.toNat? | throw (IO.userError "expected a decimal evaluator port")
    let input := fixtureInput source executable
    checkCancellation input
    drive input leftHost rightHost number.toUInt16
  | _ => throw (IO.userError "expected profiles, cancellation, or drive and their arguments")
