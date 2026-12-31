module

public import HydraQueue.Planning.WorkerLocality.Config
public import HydraQueue.Planning.WorkerLocality.Observation
public import HydraQueueNix.DurableQueue.RealizationEligibility
public import HydraPlanning.Planning
public import HydraPlanning.Locality
public import HydraCompletionApi.Reserved

/-! Compare the uncompressed NAR bytes missing for staging each selected
derivation. This excludes remote verification, substitutes and subsequent
builds. Shared prerequisites can be counted once per job. -/

namespace Hydra.Controller.Planning.WorkerLocality

open Hydra.Scheduler Hydra.Completion

open Hydra.Controller.DurableQueue.RealizationEligibility

open Hydra.Controller.NamedRealizationConsumer (Route)

open Hydra.GrantProposal (Call)

/-- Every worker route must pin a trusted observation scope. -/
public def Config.validate (config : Config) (policy : Policy) : Except String Unit := do
  unless 0 < config.maxOffers && config.maxOffers ≤ 256 &&
      0 < config.timeoutMs && config.timeoutMs ≤ 60000 do
    throw "workerLocality requires maxOffers in 1 through 256 and timeoutMs in 1 through 60000"
  unless policy.routes.all fun (_, scope) => scope.any fun pin =>
      !pin.trimAscii.isEmpty && pin.utf8ByteSize ≤ 256 && !pin.contains '\x00' do
    throw "workerLocality requires footprintScope on each realizationEligibility worker"

/-- The named reservation inputs retained by the queue. -/
public abbrev Capture := Offers UInt64 UInt64 String

/-- An exact captured proposal with the corresponding named route. -/
public structure Target (offers : Capture) (policy : Policy) where
  private mk ::
  /-- The complete hard offer, including its charges. -/
  choice : Snapshot.Selection
  /-- The request generation and its original first-grant inputs. -/
  grant : { call : Call UInt64 UInt64 String // requestId call.key = choice.requestId }
  /-- The proposal belongs to this exact local capture. -/
  captured : offers.callFor choice.requestId choice.alternative.id = some grant
  /-- Named launch and provisioning evidence for the descriptor. -/
  selection : Selection policy grant.val
  /-- Consumer endpoint for the claimant. -/
  route : Route
  /-- Store incarnation pinned by the worker operator. -/
  scope : String
  /-- Both the endpoint and pin came from the checked worker table. -/
  routed : policy.routes.find? (·.1.claimant == grant.val.request.claimant) = some (route, some scope)
  /-- Align the endpoint with the exact first-grant claimant. -/
  claimant : route.claimant = grant.val.request.claimant

private def resolve (policy : Policy) (offers : Capture)
    (routes : Array.KeyLookup UInt64 (Route × Option String))
    (exactRoutes : ∀ id, routes.get id = policy.routes.find? (·.1.claimant == id))
    (choice : Snapshot.Selection) :
    Option (Target offers policy) := do
  match h : offers.callFor choice.requestId choice.alternative.id with
  | none => none
  | some call =>
    let selected ← (policy.select call.val).toOption
    match hit : routes.get call.val.request.claimant with
    | some (route, some scope) =>
      have routed := (exactRoutes _).symm.trans hit
      have matched := Array.find?_some routed
      return ⟨choice, call, h, selected, route, scope, routed, beq_iff_eq.mp matched⟩
    | _ => none

private def targets (config : Config) (policy : Policy) (offers : Capture)
    (incumbent : Snapshot.Plan) : Option (Array (Target offers policy)) := do
  guard (incumbent.selected.size ≤ config.maxOffers)
  guard (incumbent.selected.all (·.kind == .realization))
  let mut batch : Array (Target offers policy) := #[]
  let requests := offers.snapshot.requestLookup incumbent.selected.size
  let routes := policy.routes.lookupByKey (·.1.claimant) config.maxOffers
  for chosen in incumbent.selected do
    let request ← requests.get chosen.requestId
    guard (request.kind == .realization && batch.size + request.alternatives.size ≤ config.maxOffers)
    let mut work := none
    for alternative in request.alternatives do
      let target ← resolve policy offers routes (fun id => congrFun (Array.lookupByKey_eq ..) id)
        ⟨request.id, .realization, alternative⟩
      let expected := target.selection.expected
      let identity := (expected.derivationPath, expected.outputName, expected.outputPath, expected.storeDir)
      guard (work.all (· == identity))
      work := some identity
      batch := batch.push target
  guard (batch.size > incumbent.selected.size)
  return batch

-- Insert while unwinding: every probe runs in order; the first observation
-- of an identical offer wins, not a later replay with a different reading.
private def collect {offers : Capture} {policy : Policy} (clock : IO Nat) (observe : Observe)
    (deadline last : Nat) (batch : List (Target offers policy)) :
    IO (Option (Nat × Std.HashMap Snapshot.Selection Nat)) :=
  match batch with
  | [] => pure (some (last, ∅))
  | target :: rest => do
    let now ← clock
    unless last ≤ now && now < deadline do return none
    let some bytes ← observe target.route target.scope target.grant.val deadline | return none
    let some (cut, tail) ← collect clock observe deadline now rest | return none
    return some (cut, tail.insert target.choice bytes)

/-- Obtain every observation or return no comparison. The complete batch
is bounded before probing. The returned clock value is the last probe start. -/
public def probe {offers : Capture} {policy : Policy} (clock : IO Nat) (observe : Observe)
    (deadline last : Nat) (batch : List (Target offers policy)) :
    IO (Option (Nat × Locality.Estimate)) :=
  (fun rows => rows.map fun (cut, scores) => (cut, fun choice => scores[choice]?)) <$>
    collect clock observe deadline last batch

/-- Recheck the comparison window before validating or pricing a late reply. -/
public def finish {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (estimate : Locality.Estimate) (comparison : PhaseAdvice.Comparison)
    (prepared : ∃ grid, PhaseAdvice.prepare snapshot incumbent grid = .ok comparison)
    (reply : Option Snapshot.Plan) (start before after deadline : Nat) : PhaseAdvice.Advice snapshot incumbent :=
  if start ≤ before ∧ before ≤ after ∧ after < deadline then
    Locality.prefer estimate (.compared comparison prepared reply)
  else .unavailable

private def comparePlacement (clock : IO Nat) (config : Config) (policy : Policy)
    (observe : Observe) (authority : LedgerLineage)
    (planner : Snapshot → IO (Except String Snapshot.Plan))
    (offers : Capture) (incumbent : Snapshot.Plan)
    (decide : Array (Target offers policy) → Locality.Estimate → Nat → Nat →
      PhaseAdvice.Advice offers.snapshot incumbent → IO (PhaseAdvice.Advice offers.snapshot incumbent) :=
      fun _ _ _ _ advice => pure advice) :
    IO (PhaseAdvice.Advice offers.snapshot incumbent) := do
  let start ← clock
  let deadline := start + config.timeoutMs
  authority.verify
  let some batch := targets config policy offers incumbent | return .unavailable
  let some (last, estimate) ← probe clock observe deadline start batch.toList | return .unavailable
  let some forecast := Locality.forecast estimate incumbent | return .unavailable
  match prepared : PhaseAdvice.prepare offers.snapshot incumbent forecast with
  | .error _ => return .unavailable
  | .ok comparison =>
    let some projected := comparison.projection | return .unavailable
    let before ← clock
    unless last ≤ before && before < deadline do return .unavailable
    let reply ← planner projected
    authority.verify
    let after ← clock
    decide batch estimate after deadline <|
      finish estimate comparison ⟨forecast, prepared⟩ reply.toOption
        start before after deadline

public def attempt (config : Config) (policy : Policy) (lineage : Option LedgerLineage)
    (compare : LedgerLineage → (offers : Capture) → (incumbent : Snapshot.Plan) →
      IO (PhaseAdvice.Advice offers.snapshot incumbent)) :
    OfferedRefinement UInt64 UInt64 String := fun offers incumbent => do
  if incumbent.selected.isEmpty then return .disabled
  unless (config.validate policy).isOk do return .unavailable
  if offers.snapshot.resources.any (·.name == "transferBytes") then return .unavailable
  let some authority := lineage | return .unavailable
  tryCatch (compare authority offers incumbent)
    (fun _ => pure .unavailable)

/-- Probe every eligible alternative of the selected realizations, then
ask the same planner once. The clock is monotonic milliseconds. Routes
must remain trusted and different origins must describe the same closure
for the same selected derivation. A failed comparison leaves primary
placement and worker-side staging checks in force. -/
public def refine (clock : IO Nat) (config : Config) (policy : Policy) (observe : Observe)
    (lineage : Option LedgerLineage) (_pool : String)
    (planner : Snapshot → IO (Except String Snapshot.Plan)) :
    OfferedRefinement UInt64 UInt64 String :=
  attempt config policy lineage fun authority offers incumbent =>
    comparePlacement clock config policy observe authority planner offers incumbent

end Hydra.Controller.Planning.WorkerLocality
