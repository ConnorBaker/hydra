import HydraEvaluationShards.ParallelEvaluation
import HydraEvaluationNixCache.Profiles
import Std.Sync.Mutex
import HydraEvaluationNixCacheLaws.Profiles

/- Run with lake env lean --run lean-tests/compute/ParallelEvaluation.lean. -/

open Hydra.Controller.ParallelEvaluation
open Hydra.Evaluator
open Hydra.Evaluator.ShardPlanner (Geometry geometry)

private def check (message : String) (condition : Bool) : IO Unit := do
  unless condition do throw (IO.userError message)

private def input : Input := {
  invocation := "accepted request"
  snapshot := "locked input digest".toUTF8
  context := "resolved settings and dependencies".toUTF8
  source := "/nix/store/aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-snapshot/jobset.nix"
  executable := "/nix/store/test/bin/iets"
  args := #["--workers", "1"]
}

private def encodedJob (name : String) : ByteArray :=
  (Lean.Json.mkObj [("attrPath", Lean.toJson [name]), ("drvPath", Lean.toJson "example.drv"),
    ("outputs", Lean.Json.mkObj [("out", Lean.Json.null)])]).compress.toUTF8

private def encodedDiagnostic (name : String) : ByteArray :=
  (Lean.Json.mkObj [("attrPath", Lean.toJson [name]), ("error", Lean.toJson "bad"),
    ("fatal", Lean.toJson false)]).compress.toUTF8

private def labels (partition : Geometry) (owner : Fin partition.count) : IO String :=
  let names := ["alpha", "beta", "one", "two", "three", "four", "a", "b"]
  match names.find? (fun name => partition.owner [name] == owner) with
  | some name => pure name
  | none => throw (IO.userError "test labels did not cover both selected chunks")

private def checkProfileBinding (partition : Geometry) (left : Fin partition.count) : IO Unit := do
  let fields := [("profile", Lean.toJson "legacy"), ("source", Lean.toJson input.source),
    ("evaluationArgs", Lean.toJson input.args), ("executable", Lean.toJson input.executable)]
  let legacy : Profiles.Profile := { key := "legacy", source := input.source, evaluationArgs := input.args }
  check "a profile without the optional descriptor changed its journal binding"
    (legacy.binding input.executable == (Lean.Json.mkObj fields).compress.toUTF8)

  let journal : Journal.Store ByteArray ByteArray ByteArray := {
    begin := fun _ _ => throw (IO.userError "drifted request attempted to mutate the journal")
    append := fun _ _ _ => pure .unknown
    «seal» := fun _ _ => pure .unknown
    reader := ⟨fun _ _ _ => pure .unknown⟩
  }
  let profile := profileFor input partition left "left" "journal left" "grpc://left"
  let service ← Profiles.openService journal input.executable #[profile]
  let drifted := profileFor input partition left "left" "journal left" "grpc://other"
  let .error .bindingMismatch ← service.start ⟨⟨31, 7⟩, "left"⟩ (some (drifted.binding input.executable))
    | throw (IO.userError "the configured worker did not refuse the changed store attribution")

def main : IO Unit := do
  let .ok partition := geometry 2 2 1 | throw (IO.userError "failed to create a two-chunk partition")
  let some left := partition.chunks[0]? | throw (IO.userError "missing first chunk")
  let some right := partition.chunks[1]? | throw (IO.userError "missing second chunk")
  checkProfileBinding partition left
  let leftPath ← labels partition left
  let rightPath ← labels partition right
  let starts ← Std.Mutex.new (#[] : Array (String × ByteArray))
  let events ← Std.Mutex.new (#[] : Array Event)
  let leftWaiting ← IO.Promise.new (α := Unit)
  let releaseLeft ← IO.Promise.new (α := Unit)
  let attempt : Journal.Attempt := ⟨79, 3⟩
  let fakeWorker := fun (chunk : Fin partition.count) (authority store : String) (report : ByteArray) =>
    let expected := (profileFor input partition chunk "shared spelling" authority store).binding input.executable
    ({
      chunk := chunk
      attempt := attempt
      authority := authority
      originStore := store
      profile := "shared spelling"
      calls := {
        openJournal := fun requested binding => do
          unless requested == ⟨attempt, "shared spelling"⟩ && binding == expected do
            return .error "wrong start binding"
          starts.atomically (modify (·.push (authority, binding)))
          return .ok (.admission .admitted)
        reader := ⟨fun requested offset limit => do
          check "driver changed attempt identity or page limit" (requested == attempt && limit == 1)
          if offset == 0 then
            if chunk == left then
              leftWaiting.resolve ()
              let some () ← IO.wait releaseLeft.result?
                | throw (IO.userError "the early-report gate was abandoned")
            else
              let some () ← IO.wait leftWaiting.result?
                | throw (IO.userError "the first reader was abandoned")
            let terminal := if chunk == left then none else
              some ⟨1, IetsJournal.encodeTerminal .completed⟩
            return .page ⟨attempt, expected, 0, #[⟨0, report⟩], terminal⟩
          throw (IO.userError "the first evaluator became unavailable")⟩
      }
    } : Shard partition String)
  let first := fakeWorker left "left journal" "grpc://left" (encodedJob leftPath)
  let second := fakeWorker right "right journal" "grpc://right" (encodedJob rightPath)
  let polling : Remote.Polling := ⟨10, pure (), pure false⟩
  let emit := fun event : Event => do
    events.atomically (modify (·.push event))
    if event.origin.chunk == right.val then releaseLeft.resolve ()

  let .error (.duplicateChunk _) ← run input partition #[first, first] 2 1 polling emit
    | throw (IO.userError "accepted a duplicated chunk")
  let .error (.duplicateAttempt _) ←
      run input partition #[first, { second with authority := first.authority }] 2 1 polling emit
    | throw (IO.userError "shared an attempt inside one journal")
  for badArgs in #[#["--constituents"], #["--chunk=1"], #["--"], #["--arg-from-file", "payload", "local"],
      #["--eval-store", "unix:///run/private"], #["--workers", "3", "--workers", "5"]] do
    let .error .incompatibleArguments ←
        run { input with args := badArgs } partition #[first, second] 2 1 polling emit
      | throw (IO.userError s!"accepted unsupported independent evaluation arguments {repr badArgs}")
  let .error .invalidInput ← run { input with source := "./jobset.nix" } partition #[first, second] 2 1 polling emit
    | throw (IO.userError "accepted a worker-local source")
  check "attempted to start an invalid inventory" ((← starts.atomically get).isEmpty)

  let .ok drifted ← run { input with context := "different context".toUTF8 } partition
      #[first, second] 2 1 polling emit
    | throw (IO.userError "did not send both exact bound starts")
  check "bound starts accepted changed parent attribution"
    (!drifted.allSuccessfulSeals && drifted.shards.all fun shard =>
      match shard.outcome with
      | .error (.opening "wrong start binding") => shard.cursor.next == 0
      | _ => false)
  check "observed a start or report under a mismatched binding"
    ((← starts.atomically get).isEmpty && (← events.atomically get).isEmpty)

  let .ok result ← run input partition #[first, second] 2 1 polling emit
    | throw (IO.userError "refused the two distinct journal authorities")
  let #[leftResult, rightResult] := result.shards
    | throw (IO.userError "did not preserve one observation per shard")
  let .error (.readIO _) := leftResult.outcome
    | throw (IO.userError "reported a lost producer as terminated")
  let .ok .completed := rightResult.outcome
    | throw (IO.userError "a failed shard prevented another shard from completing")
  check "forgot the failed shard's confirmed prefix or inferred a completed inventory"
    (leftResult.cursor.next == 1 && rightResult.cursor.next == 1 && !result.allSuccessfulSeals)

  let #[early, late] ← events.atomically get | throw (IO.userError "changed the report count")
  check "did not emit the right report while the earlier shard remained gated"
    (early.report.name == [rightPath] && late.report.name == [leftPath])
  check "lost distinct store and journal provenance for the same attempt and ordinal"
    (early.origin.attempt == late.origin.attempt && early.ordinal == late.ordinal &&
      early.origin.authority == "right journal" && late.origin.authority == "left journal" &&
      early.origin.originStore == "grpc://right" && late.origin.originStore == "grpc://left" &&
      early.origin.snapshot == input.snapshot && late.origin.context == input.context)

  for report in #[encodedJob leftPath, encodedDiagnostic leftPath] do
    events.atomically (set (#[] : Array Event))
    let wrongBucket := fakeWorker right "right journal" "grpc://right" report
    let .ok wrongResult ← run input partition #[first, wrongBucket] 2 1 polling emit
      | throw (IO.userError "could not observe malformed worker reply")
    let some wrong := wrongResult.shards[1]? | throw (IO.userError "missing rejected worker reply")
    let .error (.misplacedReport 0 expected) := wrong.outcome
      | throw (IO.userError "accepted a named report in the wrong bucket")
    check "misattributed report was emitted or advanced the report cursor"
      (expected == left.val && wrong.cursor.next == 0 &&
        (← events.atomically get).all (·.origin.chunk == left.val))
  let moved : Shard partition String := { second with calls := { second.calls with openJournal := fun _ _ => pure (.ok .observed) } }
  let .ok replay ← runAssigned input partition #[moved] 1 1 polling (fun _ => pure ())
    | throw (IO.userError "refused a read-only shard opening")
  let #[seen] := replay.shards | throw (IO.userError "missing read-only observation")
  check "journal observation was reported as a Start receipt or lost its rows"
    (seen.opened == some Profiles.Opening.observed && seen.started.isNone && seen.cursor.next == 1 && replay.allSuccessfulSeals)
  IO.println "parallel evaluation preserved scoped observations"
