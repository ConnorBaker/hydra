import HydraEvaluationShards.ShardAuthority.SQLite
import HydraEvaluationShards.ShardAuthority.Sealing

open Hydra.Controller.ShardAuthority.SQLite
open Hydra.Controller.ShardAuthority

private def root : Obligation := ⟨"root:", "scope\nα"⟩
private def parent : Parent := ⟨"report parent", "immutable input", root⟩
private def first : Assignment := ⟨1, "journal:worker/attempt-1"⟩
private def replacement : Assignment := ⟨2, "journal:worker/attempt-2"⟩

private def report : Report :=
  ⟨parent, root.id, first, UInt64.size + 17, ["pkg", "a.b'\n"], "normalized:答案"⟩

private def check (condition : Prop) [Decidable condition] (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

private def verifySettlement : CheckSettlement := fun _ _ _ _ _ _ => pure false

private def verifyReport : CheckReport := fun obligation request => do
  check (obligation = root ∧ request.parent = parent) "wrong report binding reached the verifier"
  return request.name != ["outside scope"]

private def replaceDuringVerification (sqlite db : System.FilePath) (registry : Registry) : IO Unit := do
  let request := { report with ordinal := report.ordinal + 1, name := ["unseen"] }
  let entered ← IO.Promise.new (α := Bool)
  let resume ← IO.Promise.new (α := Unit)
  let verifier : CheckReport := fun scope candidate => do
    let valid ← verifyReport scope candidate
    entered.resolve true
    IO.wait resume.result!
    return valid
  let delayed ← openRegistry sqlite db verifySettlement (some verifier)
  let pending ← IO.asTask do
    try delayed.acceptReport request finally entered.resolve false
  try
    check ((← IO.wait entered.result!) = true) "report verifier did not begin"
    check ((← registry.submit parent.id "replace" (.claim root.id first.epoch replacement.worker)) =
      .recorded (.assigned replacement)) "could not replace the assignment while the verifier was running"
  finally resume.resolve ()
  check ((← IO.ofExcept (← IO.wait pending)) = .unauthorized)
    "a verified report from a superseded assignment became visible"
  check ((← registry.reports parent.id) = some #[report]) "the losing report changed the report inventory"

private def concurrentFirst (registry : Registry) : IO Unit := do
  let request := { report with assignment := replacement, ordinal := 7, name := ["pkg.a.b'\n"] }
  let competing := { request with ordinal := 8, fact := "a conflicting answer" }
  let left ← IO.asTask (registry.acceptReport request)
  let right ← IO.asTask (registry.acceptReport competing)
  let winning ← match ← IO.ofExcept (← IO.wait left), ← IO.ofExcept (← IO.wait right) with
    | .recorded winner, .conflict =>
      check (winner = request) "the admitted first report returned the wrong citation"
      pure winner
    | .conflict, .recorded winner =>
      check (winner = competing) "the admitted competing report returned the wrong citation"
      pure winner
    | _, _ => throw (IO.userError "competing facts did not yield exactly one accepted report")
  let some inventory ← registry.reports parent.id | throw (IO.userError "the parent disappeared")
  check (inventory.size = 2 ∧ inventory.contains report ∧ inventory.contains winning)
    "the inventory did not preserve both segmented names and their first citations"

private def concurrentRetry (sqlite db : System.FilePath) : IO Unit := do
  let request := { report with assignment := replacement, ordinal := 9, name := ["same receipt"] }
  let leftEntered ← IO.Promise.new (α := Bool)
  let rightEntered ← IO.Promise.new (α := Bool)
  let resume ← IO.Promise.new (α := Unit)
  let submit (entered : IO.Promise Bool) := do
    let verifier : CheckReport := fun scope candidate => do
      let valid ← verifyReport scope candidate
      entered.resolve true
      IO.wait resume.result!
      return valid
    try
      let registry ← openRegistry sqlite db verifySettlement (some verifier)
      registry.acceptReport request
    finally entered.resolve false
  let left ← IO.asTask (submit leftEntered)
  let right ← IO.asTask (submit rightEntered)
  try
    check ((← IO.wait leftEntered.result!) = true ∧ (← IO.wait rightEntered.result!) = true)
      "both exact attempts must observe no receipt before either reaches the transaction"
  finally resume.resolve ()
  let results := (← IO.ofExcept (← IO.wait left), ← IO.ofExcept (← IO.wait right))
  check (results = (.recorded request, .replayed request) ∨ results = (.replayed request, .recorded request))
    "concurrent exact operations did not preserve a single receipt"

private def largePayload (sqlite db : System.FilePath) : IO Unit := do
  let data := String.ofList (List.replicate (70 * 1024) 'λ')
  let parent := { parent with id := "large report parent", input := data ++ "/input" }
  let assignment := { first with worker := data ++ "/exact journal binding" }
  let request := { report with parent, assignment, fact := data ++ "/positive" }
  let competing := { request with ordinal := request.ordinal + 1, fact := data ++ "/conflict" }
  let verifier : CheckReport := fun scope candidate =>
    pure (scope == root && (candidate == request || candidate == competing))
  let registry ← openRegistry sqlite db verifySettlement (some verifier)
  check ((← registry.ensure parent) = .created) "a large exact parent input could not be bound"
  check ((← registry.submit parent.id "claim" (.claim root.id 0 assignment.worker)) =
    .recorded (.assigned assignment)) "a large execution binding could not be claimed"
  check ((← registry.acceptReport request) = .recorded request)
    "a large verified report did not retain its exact citation"
  check ((← registry.acceptReport competing) = .conflict) "large facts with different suffixes were equated"
  let observer ← openRegistry sqlite db verifySettlement
  check ((← observer.acceptReport request) = .replayed request) "large report replay lost binding or bytes"
  check ((← observer.reports parent.id) = some #[request]) "large report inventory lost its first citation"
  check ((← registry.submit parent.id "abandon" (.abandon root.id assignment)) = .recorded .abandoned)
    "the large assignment could not retire"
  let checkSuccess : Sealing.CheckSuccess := fun _ => throw (IO.userError "abandoned scope tried to certify coverage")
  let sealing ← Sealing.openStore sqlite db checkSuccess
  let receipt : Sealing.Receipt := ⟨parent, .partialFailure⟩
  check ((← sealing.seal parent) = .sealed receipt) "large seal did not retain its exact parent binding"
  let reopened ← Sealing.openStore sqlite db checkSuccess
  check ((← reopened.seal parent) = .replayed receipt) "large seal replay lost its original receipt"

private def accept (sqlite db : System.FilePath) : IO Unit := do
  let registry ← openRegistry sqlite db verifySettlement (some verifyReport)
  check ((← registry.acceptReport report) = .unauthorized) "an unknown parent admitted a report"
  check ((← registry.reports parent.id) = none) "a rejected report created a parent"
  check ((← registry.ensure parent) = .created) "could not create the report parent"
  check ((← registry.acceptReport report) = .unauthorized) "an unassigned obligation admitted a report"
  check ((← registry.submit parent.id "claim" (.claim root.id 0 first.worker)) =
    .recorded (.assigned first)) "could not claim the report obligation"
  check ((← registry.acceptReport { report with parent := { parent with input := "wrong input" } }) =
    .unauthorized) "an unrelated input admitted a report"
  check ((← registry.acceptReport { report with name := ["outside scope"] }) = .unauthorized)
    "a name outside the verifier's scope was admitted"
  check ((← registry.reports parent.id) = some #[]) "a refused report changed the inventory"
  check ((← registry.acceptReport report) = .recorded report) "the first positive report was not admitted"
  check ((← registry.acceptReport { report with name := ["another name"] }) = .conflict)
    "changing the name at an occupied position changed its meaning"
  check ((← registry.acceptReport { report with fact := "another answer" }) = .conflict)
    "changing the fact at an occupied position changed its meaning"
  replaceDuringVerification sqlite db registry
  let compatible := { report with assignment := replacement }
  check ((← registry.acceptReport compatible) = .recorded report)
    "a compatible report from a new assignment replaced the first producer"
  let observer ← openRegistry sqlite db verifySettlement
  check ((← observer.acceptReport report) = .replayed report)
    "the superseded journal lost an exact replay when the verifier was unavailable"
  check ((← observer.acceptReport compatible) = .replayed report)
    "the compatible report did not retain an independent physical receipt"
  check ((← observer.acceptReport { report with parent := { parent with input := "wrong input" } }) =
    .unauthorized) "an unrelated input recovered a historical receipt"
  check ((← observer.acceptReport { report with ordinal := report.ordinal + 2 }) = .unauthorized)
    "a superseded journal recorded a new physical receipt"
  concurrentFirst registry
  concurrentRetry sqlite db
  largePayload sqlite db
  IO.println "SQLite shard reports recover canonical citations and fence stale or conflicting admissions"

def main : List String → IO Unit
  | [sqlite, db] => accept sqlite db
  | _ => throw (IO.userError "expected SQLITE DATABASE")
