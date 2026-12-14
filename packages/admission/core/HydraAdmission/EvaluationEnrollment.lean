module

public import HydraAdmission.RemoteEvaluationWork.Descriptor
public import HydraCompletionApi.ResourceReservation.Json

/-! Freeze the scheduler's choices with the trigger. Only the registry can
supply the invocation. The eventual grant selects the journal authority. -/

namespace Hydra.Controller.EvaluationEnrollment

open Lean Hydra.Evaluator
open Hydra.Completion.ResourceReservation (Charge)

/-- Placement inputs fixed before allocating the attempt. -/
public structure Placement where
  worker : String
  operation : UInt64
  claimant : UInt64
  demand : Array Charge
  deriving FromJson, ToJson

/-- A candidate for the common profile and operation token at one protected journal. -/
public structure Alternative extends Placement where
  /-- The provisioned journal identity, independent of the network address. -/
  authority : String

public instance : FromJson Alternative where
  fromJson? json := do
    unless (← json.getObj?).toList.all (fun (k, _) =>
        ["authority", "worker", "operation", "claimant", "demand"].contains k) do
      throw "an evaluator alternative cannot override the producer binding"
    return ⟨← fromJson? json, ← json.getObjValAs? String "authority"⟩

public instance : ToJson Alternative where
  toJson alt := (toJson alt.toPlacement).setObjVal! "authority" (toJson alt.authority)

/-- The two disjoint forms a fresh registration may carry. -/
public inductive Schedule where
  /-- The original single placement uses the producer's fixed journal. -/
  | single (placement : Placement)
  /-- A nonempty ordered roster leaves authority selection to admission. -/
  | alternatives (first : Alternative) (others : Array Alternative)

/-- Recover the exact field and ordered candidates submitted to the registry. -/
public def Schedule.field : Schedule → String × Json
  | .single placement => ("evaluationPlacement", toJson placement)
  | .alternatives first others => ("evaluationPlacements", toJson (#[first] ++ others))

/-- All candidates must be considered when checking the named capacity envelope. -/
public def Schedule.placements : Schedule → Array Placement
  | .single placement => #[placement]
  | .alternatives first others => #[first.toPlacement] ++ others.map (·.toPlacement)

/-- Reject duplicate scheduler identities and ambiguous journal routing. -/
public def Schedule.validate (schedule : Schedule) : Except String Unit := do
  let placements := schedule.placements
  for p in placements do
    unless !p.worker.trimAscii.isEmpty && p.demand.any (·.units > 0) do
      throw "a scheduled evaluator requires a worker and positive resource demand"
  unless (placements.toList.map (·.worker)).eraseDups.length == placements.size &&
      (placements.toList.map (·.operation)).eraseDups.length == placements.size do
    throw "expected distinct scheduled workers and grant operations"
  if let .alternatives first others := schedule then
    let names := first.authority :: others.toList.map (·.authority)
    unless names.all JournalAuthority.valid && names.eraseDups.length == names.length do
      throw "expected distinct provisioned evaluator authorities"

/-- Decode exactly one template. A headless registration with explicit
placements is handled separately by expand. -/
public def Schedule.decode (json : Json) : Except String Schedule := do
  let fields ← json.getObj?
  if fields.contains "placements" then throw "ambiguous evaluation enrollment"
  let schedule : Schedule ← match fields.get? "evaluationPlacement", fields.get? "evaluationPlacements" with
    | some raw, none => do
      unless (← raw.getObj?).toList.all (fun (k, _) =>
          ["worker", "operation", "claimant", "demand"].contains k) do
        throw "a single placement cannot override its producer"
      pure <| .single (← fromJson? raw)
    | none, some raw => do
      let first :: others ← fromJson? (α := List Alternative) raw
        | throw "expected a nonempty evaluator roster"
      pure <| .alternatives first others.toArray
    | _, _ => throw "configure exactly one evaluator placement form"
  schedule.validate
  return schedule

private def bytes (json : Json) (name : String) : Except String ByteArray := do
  let data ← json.getObjValAs? (Array Nat) name
  unless data.all (· < 256) do throw s!"invalid byte in {name}"
  return ⟨data.map UInt8.ofNat⟩

/-- Expand on the allocated invocation. Every option uses the same exact
producer bytes and token. Explicit headless enrollments pass through unchanged. -/
public def expand (binding : Json) (attempt : Journal.Attempt) : Except String Json := do
  let fields ← binding.getObj?
  unless fields.contains "evaluationPlacement" || fields.contains "evaluationPlacements" do
    return binding
  let schedule ← Schedule.decode binding
  let producer ← binding.getObjVal? "producer"
  let profile ← producer.getObjValAs? String "profile"
  let source ← bytes producer "journalSource"
  let token ← bytes producer "operation"
  let make := fun (descriptor : RemoteEvaluationWork.Descriptor) (placement : Placement) =>
    Json.mkObj [("worker", toJson placement.worker), ("id", toJson placement.worker),
      ("operation", toJson placement.operation), ("claimant", toJson placement.claimant),
      ("demand", toJson placement.demand), ("descriptor", toJson descriptor.encode)]
  let offers ← match schedule with
    | .single placement => do
      let descriptor ← RemoteEvaluationWork.Descriptor.create attempt
        (← producer.getObjValAs? String "authority") profile source token
      pure #[make descriptor placement]
    | .alternatives first others => do
      unless (← producer.getObjVal? "authority") == .null &&
          (← producer.getObjValAs? (Option Json) "shards").isNone do
        throw "an evaluator roster cannot preselect a journal or an inventory"
      let build ← RemoteEvaluationWork.Descriptor.forRoster attempt profile source token
      discard <| binding.getObjValAs? (Array Json) "selections"
      (#[first] ++ others).mapM fun alt => do
        return make (← build alt.authority) alt.toPlacement
  return Json.mkObj [("placements", toJson offers)]

end Hydra.Controller.EvaluationEnrollment
