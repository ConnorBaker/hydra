import HydraExecutionLaws.Promotion.PartitionFence

open Hydra.Completion.Promotion
open Hydra.Completion.Promotion.PartitionFence

private def position (offset : Nat) : Position := ⟨"journal", offset⟩
private def request : Request := ⟨"promote", "completion", ⟨"old", 0⟩, ⟨"standby", 1⟩, position 8⟩

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private inductive Call
  | close | exclude | replay | activate | install
  deriving DecidableEq, Repr

def main : IO Unit := do
  let before : Acknowledgements := ⟨request.scope, request.expected, request.watermark, none⟩
  let (allowed, authorized) := before.authorize request.scope request.expected (position 12)
  require allowed "the late acknowledged prefix was not protected"
  let (some cut, closed) := authorized.close request
    | throw (IO.userError "the exact close could not recover the independent cutoff")
  require (cut.watermark = position 12) "closing used only the earlier route watermark"
  require ((closed.close request).1 = some cut) "exact close did not replay the finalized cut"
  require (!(closed.authorize request.scope request.expected (position 15)).1)
    "closing still admitted a new acknowledgement on a cached writer route"
  let different := { request with operation := "different-operation" }
  require ((closed.close different).1 = none) "a new operation reused an old acknowledgement cutoff"

  let observedCut ← IO.mkRef (none : Option Cut)
  let excluded ← IO.mkRef (none : Option Exclusion)
  let applied ← IO.mkRef request.watermark
  let retained ← IO.mkRef (none : Option Receipt)
  let trace ← IO.mkRef (#[] : Array Call)
  let record := fun stage => trace.modify (·.push stage)
  let sources : Sources :=
    { closeAcknowledgements := fun _ => record .close *> observedCut.get
      excludeWriter := fun _ => record .exclude *> excluded.get }
  let backend : Backend :=
    { fence := sources.fence
      replay := fun exact => do
        record .replay
        return some ⟨exact, .standby, ← applied.get⟩
      activate := fun ready => do
        record .activate
        return some ⟨ready.request, .writer, ← applied.get⟩ }
  let routes : Routes :=
    { begin := fun _ => return (← retained.get).elim .pending .completed
      install := fun promotion => do
        record .install
        retained.set (some promotion.receipt)
        return .published promotion.receipt }
  let expect := fun (expected : Result) (stages : Array Call) => do
    trace.set #[]
    let actual ← run routes backend request
    let steps ← trace.get
    require (actual = expected ∧ steps = stages) s!"unexpected outcome {repr (actual, steps)}"

  expect (.refused .fence) #[.close]
  observedCut.set (some { cut with request := different })
  expect (.refused .fence) #[.close]
  observedCut.set (some cut)
  expect (.refused .fence) #[.close, .exclude]
  excluded.set (some ⟨different⟩)
  expect (.refused .fence) #[.close, .exclude]
  excluded.set (some ⟨request⟩)
  expect (.refused .replay) #[.close, .exclude, .replay]

  let crossed := { cut.watermark with lineage := "another timeline", offset := 99 }
  applied.set crossed
  expect (.refused .replay) #[.close, .exclude, .replay]
  applied.set cut.watermark
  let receipt : Receipt :=
    ⟨request, ⟨request, cut.watermark⟩, ⟨request, .standby, cut.watermark⟩,
      ⟨request, .writer, cut.watermark⟩⟩
  expect (.published receipt) #[.close, .exclude, .replay, .activate, .install]
  expect (.published receipt) #[]
