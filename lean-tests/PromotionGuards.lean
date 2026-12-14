import HydraCompletionPromotion.Coordinator

open Hydra.Completion.Promotion

private def request : Request :=
  ⟨"promote-1", "completion", ⟨"old", 0⟩, ⟨"new", 1⟩, ⟨"journal", 11⟩⟩

private def receipt : Receipt :=
  ⟨request, ⟨request, ⟨"journal", 13⟩⟩, ⟨request, .standby, ⟨"journal", 15⟩⟩,
    ⟨request, .writer, ⟨"journal", 16⟩⟩⟩

private def check (observations : Receipt) (outcome : Result) (steps : Array Stage) : IO Unit := do
  let trace ← IO.mkRef #[]
  let observe := fun stage => trace.modify (·.push stage)
  let routes : Routes :=
    { begin := fun _ => observe .reservation *> pure .pending
      install := fun promotion => observe .install *> pure (.published promotion.receipt) }
  let backend : Backend :=
    { fence := fun _ => observe .fence *> pure (some observations.fence)
      replay := fun _ => observe .replay *> pure (some observations.replayed)
      activate := fun _ => observe .activation *> pure (some observations.activated) }
  let result ← run routes backend observations.request
  let observed ← trace.get
  unless result = outcome ∧ observed = steps do
    throw (IO.userError s!"Expected {repr (outcome, steps)}, observed {repr (result, observed)}")

private def checkHistorical : IO Unit := do
  let historical := { receipt with request := { request with operation := "a-different-operation" } }
  let routes : Routes :=
    { begin := fun _ => pure (.completed historical)
      install := fun _ => throw (IO.userError "installed during historical receipt lookup") }
  let backend : Backend :=
    { fence := fun _ => throw (IO.userError "fenced during historical receipt lookup")
      replay := fun _ => throw (IO.userError "observed replay during historical receipt lookup")
      activate := fun _ => throw (IO.userError "activated during historical receipt lookup") }
  unless (← run routes backend request) = .refused .reservation do
    throw (IO.userError "historical lookup accepted evidence for another operation")
  let routes := { routes with begin := fun _ => pure (.completed receipt) }
  unless (← run routes backend request) = .published receipt do
    throw (IO.userError "historical lookup did not recover the exact receipt")

def main : IO Unit := do
  check receipt (.published receipt) #[.reservation, .fence, .replay, .activation, .install]
  let managedRequest := { request with candidate := ⟨request.expected.writer, 1⟩ }
  let managedReceipt : Receipt :=
    { request := managedRequest
      fence := { receipt.fence with request := managedRequest }
      replayed := { receipt.replayed with request := managedRequest }
      activated := { receipt.activated with request := managedRequest } }
  check managedReceipt (.published managedReceipt) #[.reservation, .fence, .replay, .activation, .install]
  check { receipt with fence := { receipt.fence with watermark := ⟨"journal", 10⟩ } }
    (.refused .fence) #[.reservation, .fence]
  check { receipt with replayed := { receipt.replayed with applied := ⟨"journal", 12⟩ } }
    (.refused .replay) #[.reservation, .fence, .replay]
  check { receipt with replayed := { receipt.replayed with applied := ⟨"forked journal", 100⟩ } }
    (.refused .replay) #[.reservation, .fence, .replay]
  check { receipt with activated := { receipt.activated with role := .standby } }
    (.refused .activation) #[.reservation, .fence, .replay, .activation]
  check { receipt with activated := { receipt.activated with applied := ⟨"journal", 14⟩ } }
    (.refused .activation) #[.reservation, .fence, .replay, .activation]
  check { receipt with request := { request with candidate := ⟨request.candidate.writer, 0⟩ } }
    .invalidRequest #[]
  checkHistorical
