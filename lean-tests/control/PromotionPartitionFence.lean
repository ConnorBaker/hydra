import HydraSystemLaws.Execution.Promotion.SharedWriter.Supervisor
import HydraSystemLaws.Execution.Promotion.PartitionFence

open Hydra.Completion.Promotion
open Hydra.Completion.Promotion.PartitionFence

private def position (offset : Nat) : Position := ⟨"journal", offset⟩
private def request : Request := ⟨"promote", "completion", ⟨"old", 0⟩, ⟨"standby", 1⟩, position 8⟩

private def require (condition : Prop) [Decidable condition] (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private inductive Call
  | close | exclude | replay | activate | install
  deriving DecidableEq, Repr

private def claims : IO Unit := do
  let initial : Hydra.Semantics.FencedCell.Cell Bool := ⟨0, false⟩
  require (SharedWriter.Claim.consume initial 0).isNone "unclaimed preparation authorized dispatch"
  let some first := SharedWriter.Claim.take initial | throw (IO.userError "initial claim failed")
  let some retry := SharedWriter.Claim.take first | throw (IO.userError "takeover failed")
  require (SharedWriter.Claim.consume retry first.epoch).isNone "stale generation authorized dispatch"
  let some sent := SharedWriter.Claim.consume retry retry.epoch
    | throw (IO.userError "current generation refused")
  require (SharedWriter.Claim.take sent).isNone "consumed claim transferred"
  require (SharedWriter.Claim.consume sent retry.epoch).isNone "consumed claim dispatched twice"

private def shared : IO Unit := do
  let sibling := { request with scope := "sibling" }
  let plan : SharedWriter.Plan :=
    ⟨"switch", request.expected.writer, request.candidate.writer, [request, sibling]⟩
  let prepare (q : Request) (role : Role := .standby) := do
    let some ready := Ready.check q ⟨q, position 12⟩ ⟨q, role, position 13⟩
      | throw (IO.userError "invalid shared-writer replay fixture")
    pure ready
  let first ← prepare request
  let second ← prepare sibling
  let held : SharedWriter.Binding := ⟨plan, "source#1", "target#1"⟩
  let seen := { held with plan.routes := [sibling, request] }
  let some initial := SharedWriter.Claim.take ⟨0, false⟩ | throw (IO.userError "cannot claim")
  let some next := SharedWriter.Claim.take initial | throw (IO.userError "cannot take over")
  let prior : SharedWriter.Switch := ⟨held, [first, second], initial⟩
  let current := { prior with cell := next }
  let cut (q : Request) : SharedWriter.RouteCut :=
    ⟨.pending q, ⟨q.scope, q.expected, position 12, some q⟩, some ⟨q⟩⟩
  let siblingCut := cut sibling
  let cuts (b : SharedWriter.RouteCut) (name : String) :=
    if name = request.scope then cut request else b
  let exact := cuts siblingCut
  for bad in [{ siblingCut with route := .pending request },
      { siblingCut with gate.closedBy := none }, { siblingCut with gate.scope := request.scope },
      { siblingCut with gate.writer := request.candidate }, { siblingCut with exclusion := none },
      { siblingCut with exclusion := some ⟨request⟩ }] do
    require (current.consume current.ticket seen (cuts bad)).isNone "invalid sibling authorized"
  require (current.consume prior.ticket seen exact).isNone "resumed sender consumed newer claim"
  let some sent := current.consume current.ticket seen exact
    | throw (IO.userError "complete reordered decision refused")
  let commits ← IO.mkRef (0 : Nat)
  let sends ← IO.mkRef ([] : List SharedWriter.Binding)
  let run (snapshot : SharedWriter.Switch) (result : Option SharedWriter.Binding) :=
    snapshot.dispatch current.ticket seen exact
      (fun _ => commits.modify (· + 1) *> pure result) (fun target => sends.modify (target :: ·))
  -- Independent executions at the commit boundary. A lost reply or a
  -- changed pin after consumption leaves no authority to dispatch.
  run current none
  run current (some { seen with targetPin := "target#2" })
  require ((← sends.get) = []) "uncertain command or substituted process reached sender"
  run current (some seen)
  let restarted := { current with cell := sent.cell }
  run restarted (some seen)
  require ((← commits.get) = 3 ∧ (← sends.get) = [held]) "restarted sender escaped guard"
  require (restarted.consume current.ticket seen exact).isNone "second dispatch after restart"
  let report : Observation := ⟨request, .writer, position 15⟩
  for crossed in [{ seen with sourcePin := "source#2" }, { seen with targetPin := "target#2" },
      { seen with plan.transfer := "other" }, { seen with plan.routes := [request] }] do
    require (current.consume current.ticket crossed exact).isNone "changed switch consumed claim"
    require (sent.recover crossed report).isNone "confirmation crossed physical switches"
  require (sent.recover held report).isSome "exact writer confirmation failed"
  let writer : Observation := ⟨request, .writer, position 15⟩
  let recover := SharedWriter.confirm request first "replica"
  for crossed in [{ writer with request := sibling }, { writer with role := .standby },
      { writer with applied := position 12 }, { writer with applied := ⟨"other", 16⟩ }] do
    require (recover "replica" crossed).isNone "crossed confirmation reached publication"
  require (recover "sibling" writer).isNone "changed physical incarnation reached publication"
  require (SharedWriter.confirm sibling first "replica" "replica" writer).isNone
    "changed reservation recovered"
  let some checked := recover "replica" writer | throw (IO.userError "same writer failed confirmation")
  require (checked.receipt = ⟨request, first.fence, first.replayed, writer⟩)
    "recovery changed the original preparation"
  let calls ← IO.mkRef ([] : List SharedWriter.Plan)
  let promote := fun (p : SharedWriter.Plan) => calls.modify (p :: ·)
  let refuse (held observed : SharedWriter.Plan) (evidence : List Ready) := do
    require (← SharedWriter.activate held observed evidence promote).isNone
      "changed physical switch was authorized"
  let omitted := { plan with routes := [request] }
  let reordered := { plan with routes := [sibling, request] }
  let changed := { plan with target := "other" }
  require (([omitted, reordered, changed].foldl SharedWriter.Plan.update plan) = reordered)
    "manager did not preserve the original switch"
  refuse plan omitted [first]
  refuse plan changed [first, second]
  refuse plan plan [first, ← prepare sibling .writer]
  let mixed := { sibling with candidate := ⟨"other", 1⟩ }
  let divergent := { plan with routes := [request, mixed] }
  refuse divergent divergent [first, ← prepare mixed]
  require ((← calls.get) = []) "refusal invoked physical promotion"
  require (← SharedWriter.activate plan reordered [second, first] promote).isSome
    "reordered inventory lost the complete preparation"
  require ((← calls.get) = [plan]) "physical activation did not receive the retained pair"

def main : IO Unit := do
  claims
  shared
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
  let held : Supervisor := ⟨request.expected, some request, false⟩
  -- The exclusive launcher can prohibit restart while a cached transaction
  -- can still commit. Conversely, a stop without a hold permits relaunch.
  let stopped : Supervisor := { held with stopped := true }
  for insufficient in [held, { stopped with heldBy := none }, { stopped with heldBy := some different },
      { stopped with writer := { request.expected with epoch := 1 } }] do
    excluded.set (insufficient.confirm request)
    expect (.refused .fence) #[.close, .exclude]
  excluded.set (stopped.confirm request)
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
