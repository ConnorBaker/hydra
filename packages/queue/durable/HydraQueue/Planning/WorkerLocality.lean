module

public import HydraQueue.DurableQueue.RealizationEligibility
public import HydraPlanning.Planning
public import HydraForecast.Locality
public import HydraCompletionApi.Reserved
import HydraFoundation.EST
import all Init.System.IO
import all Init.System.ST

/-! Compare the uncompressed NAR bytes missing for staging each selected
derivation. This excludes remote verification, substitutes and subsequent
builds. Shared prerequisites can be counted once per job. -/

namespace Hydra.Controller.Planning.WorkerLocality

open Hydra.Scheduler Hydra.Completion
open Hydra.Controller.DurableQueue.RealizationEligibility
open Hydra.Controller.NamedRealizationConsumer (Route)
open Hydra.GrantProposal (Call)

/-- Bounds for one optional comparison, including its observations. -/
public structure Config where
  /-- Exclusive age limit from the start of the comparison. -/
  timeoutMs : Nat
  /-- Maximum number of alternatives across all selected requests. -/
  maxOffers : Nat
  deriving Lean.FromJson

/-- Observe the worker behind this claimant, scope and exact grant input.
The adapter correlates each reply with a fresh call and enforces the
absolute monotonic deadline in milliseconds. Unknown is never a hit. -/
public abbrev Observe := Route → String → Call UInt64 UInt64 String → Nat → IO (Option Nat)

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

private def resolve (policy : Policy) (offers : Capture) (choice : Snapshot.Selection) :
    Option (Target offers policy) := do
  match h : offers.callFor choice.requestId choice.alternative.id with
  | none => none
  | some call =>
    let selected ← (policy.select call.val).toOption
    match routed : policy.routes.find? (·.1.claimant == call.val.request.claimant) with
    | some (route, some scope) =>
      if same : route.claimant = call.val.request.claimant then
        return ⟨choice, call, h, selected, route, scope, routed, same⟩
      else none
    | _ => none

private def targets (config : Config) (policy : Policy) (offers : Capture)
    (incumbent : Snapshot.Plan) : Option (Array (Target offers policy)) := do
  guard (incumbent.selected.size ≤ config.maxOffers)
  let mut batch : Array (Target offers policy) := #[]
  for chosen in incumbent.selected do
    guard (chosen.kind == .realization)
    let request ← offers.snapshot.requests.find? (·.id == chosen.requestId)
    guard (request.kind == .realization && batch.size + request.alternatives.size ≤ config.maxOffers)
    let mut work := none
    for alternative in request.alternatives do
      let target ← resolve policy offers ⟨request.id, .realization, alternative⟩
      let expected := target.selection.expected
      let identity := (expected.derivationPath, expected.outputName, expected.outputPath, expected.storeDir)
      guard (work.all (· == identity))
      work := some identity
      batch := batch.push target
  guard (batch.size > incumbent.selected.size)
  return batch

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- A successful observation of exactly one captured call with the
provisioned route and the scope expected for that worker. -/
public def Observed (offers : Capture) (policy : Policy) (observe : Observe)
    (deadline : Nat) (choice : Snapshot.Selection) (bytes : Nat) : Prop :=
  ∃ target : Target offers policy, choice = target.choice ∧
    ∃ s t : Token, observe target.route target.scope target.grant.val deadline s = .ok (some bytes) t

/-- Obtain every observation or return no comparison. The complete batch
is bounded before probing. The returned clock value is the last probe start. -/
public def probe {offers : Capture} {policy : Policy} (clock : IO Nat) (observe : Observe)
    (deadline last : Nat) (batch : List (Target offers policy)) :
    IO (Option (Nat × Locality.Estimate)) :=
  match batch with
  | [] => pure (some (last, fun _ => none))
  | target :: rest => do
    let now ← clock
    unless last ≤ now && now < deadline do return none
    let some bytes ← observe target.route target.scope target.grant.val deadline | return none
    let some (cut, tail) ← probe clock observe deadline now rest | return none
    let key := target.choice
    return some (cut, fun choice => if choice = key then some bytes else tail choice)

/-- No absent response contributes even a zero to the placement score.
Each reported amount came from an observer invocation for that precise
capture, descriptor, claimant and scope under the same deadline. -/
public theorem probe_observed {offers : Capture} {policy : Policy} (clock : IO Nat)
    (observe : Observe) (deadline last : Nat) (batch : List (Target offers policy))
    (s t : Token) {cut : Nat} {estimate : Locality.Estimate}
    (ok : probe clock observe deadline last batch s = .ok (some (cut, estimate)) t)
    {choice : Snapshot.Selection} {bytes : Nat} (hit : estimate choice = some bytes) :
    Observed offers policy observe deadline choice bytes := by
  induction batch generalizing last s cut estimate with
  | nil =>
    simp [probe, Pure.pure] at ok
    obtain ⟨_, rfl, _⟩ := ok
    contradiction
  | cons target rest ih =>
    rw [probe] at ok
    obtain ⟨now, u, _, step⟩ := Hydra.EST.bind_ok.mp ok
    split at step
    case isFalse => cases step
    obtain ⟨answer, v, seen, next⟩ := Hydra.EST.bind_ok.mp step
    cases answer with
    | none => cases next
    | some amount =>
      obtain ⟨reply, w, later, done⟩ := Hydra.EST.bind_ok.mp next
      cases reply with
      | none => cases done
      | some pair =>
        rcases pair with ⟨time, tail⟩
        simp [Pure.pure] at done
        obtain ⟨rfl, rfl, rfl⟩ := done
        dsimp only at hit
        split at hit
        · cases hit
          exact ⟨target, by assumption, u, v, seen⟩
        · exact ih _ _ later hit

/-- Recheck the comparison window when the planner returns. -/
public def finish {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (estimate : Locality.Estimate) (candidate : PhaseAdvice.Advice snapshot incumbent)
    (start before after deadline : Nat) : PhaseAdvice.Advice snapshot incumbent :=
  if start ≤ before ∧ before ≤ after ∧ after < deadline then
    Locality.prefer estimate candidate
  else .unavailable

/-- A change requires an in-window second solve and a strictly smaller
reported sum across the complete plan. The original hard check and selected
work order hold for every result, including late and malformed replies. -/
public theorem finish_spec {snapshot : Snapshot} {incumbent : Snapshot.Plan}
    (estimate : Locality.Estimate) (candidate : PhaseAdvice.Advice snapshot incumbent)
    (start before after deadline : Nat) (valid : snapshot.validate incumbent = .ok ()) :
    let result := (finish estimate candidate start before after deadline).result.1
    result.selected.map Snapshot.Selection.requestId =
        incumbent.selected.map Snapshot.Selection.requestId ∧
    snapshot.validate result = .ok () ∧
    (result ≠ incumbent → start ≤ before ∧ before ≤ after ∧ after < deadline ∧
      ∃ old new, Locality.total estimate incumbent = some old ∧
        Locality.total estimate result = some new ∧ new < old) := by
  unfold finish
  split
  · rename_i window
    obtain ⟨work, hard, cheaper⟩ := Locality.prefer_spec estimate candidate valid
    exact ⟨work, hard, fun changed => ⟨window.1, window.2.1, window.2.2, cheaper changed⟩⟩
  · simp [PhaseAdvice.Advice.unavailable_plan, valid]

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
      finish estimate (.compared comparison ⟨forecast, prepared⟩ reply.toOption)
        start before after deadline

private def attempt (config : Config) (policy : Policy) (lineage : Option LedgerLineage)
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
