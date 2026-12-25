module

public import HydraCompletionApi.ResourceReservation
public import HydraEvaluationApi.Journal
public import Lean.Data.Json.FromToJson.Basic
public import HydraFoundation.Config
import HydraFoundation.Distinct
import HydraAdmission.RemoteEvaluationWork.Descriptor
import HydraCompletionApi.ResourceReservation.Json

/-! Freeze the scheduler's choices with the trigger. Only the registry can
supply the invocation. The eventual grant selects the journal authority. -/

public section

namespace Hydra.Controller.EvaluationEnrollment

open Lean Hydra.Evaluator
open Hydra.Completion.ResourceReservation (Charge)

/-- Placement inputs fixed before allocating the attempt. -/
structure Placement where
  worker : String
  operation : UInt64
  claimant : UInt64
  demand : Array Charge
  deriving BEq, DecidableEq, FromJson, ToJson

/-- A candidate for the common profile and operation token at one protected journal. -/
structure Alternative extends Placement where
  /-- The provisioned journal identity, independent of the network address. -/
  authority : String
  deriving BEq, DecidableEq

instance : FromJson Alternative where
  fromJson? json := Hydra.Config.decodeObj json fun obj =>
    (fun _ placement authority => ⟨placement, authority⟩) <$>
      Hydra.Config.Validate.guard
        (obj.toList.all (fun (k, _) =>
          ["authority", "worker", "operation", "claimant", "demand"].contains k))
        "an evaluator alternative cannot override the producer binding" <*>
      Hydra.Config.Validate.ofExcept (fromJson? json) <*>
      Hydra.Config.field obj "authority"

instance : ToJson Alternative where
  toJson alt := (toJson alt.toPlacement).setObjVal! "authority" (toJson alt.authority)

/-- The two disjoint forms a fresh registration may carry. -/
inductive Schedule where
  /-- The original single placement uses the producer's fixed journal. -/
  | single (placement : Placement)
  /-- A nonempty ordered roster leaves authority selection to admission. -/
  | alternatives (first : Alternative) (others : Array Alternative)
  deriving BEq, DecidableEq

/-- Recover the exact field and ordered candidates submitted to the registry. -/
def Schedule.field : Schedule → String × Json
  | .single placement => ("evaluationPlacement", toJson placement)
  | .alternatives first others => ("evaluationPlacements", toJson (#[first] ++ others))

/-- All candidates must be considered when checking the named capacity envelope. -/
def Schedule.placements : Schedule → Array Placement
  | .single placement => #[placement]
  | .alternatives first others => #[first.toPlacement] ++ others.map (·.toPlacement)

/-- Reject duplicate scheduler identities and ambiguous journal routing. -/
def Schedule.validate (schedule : Schedule) : Except String Unit := do
  let placements := schedule.placements
  for p in placements do
    unless !p.worker.trimAscii.isEmpty && p.demand.any (·.units > 0) do
      throw "a scheduled evaluator requires a worker and positive resource demand"
  unless placements.allDistinctBy (·.worker) &&
      placements.allDistinctBy (·.operation) do
    throw "expected distinct scheduled workers and grant operations"
  if let .alternatives first others := schedule then
    let names := first.authority :: others.toList.map (·.authority)
    unless names.all JournalAuthority.valid && names.allDistinct do
      throw "expected distinct provisioned evaluator authorities"

/-- Decode exactly one template. A headless registration with explicit
placements is handled separately by expand. -/
def Schedule.decode (json : Json) : Except String Schedule :=
  Hydra.Config.decodeObj json fun obj =>
    let parsed : Hydra.Config.Validate String Schedule :=
      Hydra.Config.Validate.guard (!obj.contains "placements") "ambiguous evaluation enrollment" *>
      match obj.get? "evaluationPlacement", obj.get? "evaluationPlacements" with
      | some raw, none =>
        Hydra.Config.decodeObj raw (fun nested =>
          Hydra.Config.Validate.guard
            (nested.toList.all (fun (k, _) =>
              ["worker", "operation", "claimant", "demand"].contains k))
            "a single placement cannot override its producer" *>
          Hydra.Config.Validate.ofExcept (fromJson? raw)) |>
        Hydra.Config.Validate.ofExcept |>.map .single
      | none, some raw =>
        match fromJson? (α := List Alternative) raw with
        | .ok (first :: others) => .ok (.alternatives first others.toArray)
        | .ok [] => .fail "expected a nonempty evaluator roster"
        | .error err => .fail err
      | _, _ => .fail "configure exactly one evaluator placement form"
    parsed.andThen fun schedule =>
      Hydra.Config.Validate.ofExcept (schedule.validate *> pure schedule)

private def bytes (obj : Hydra.Config.JsonObj) (name : String) : Hydra.Config.Validate String ByteArray :=
  (Hydra.Config.field (α := Array Nat) obj name).andThen fun data =>
    Hydra.Config.Validate.ensure (data.all (· < 256)) s!"invalid byte in {name}" ⟨data.map UInt8.ofNat⟩

/-- Expand on the allocated invocation. Every option uses the same exact
producer bytes and token. Explicit headless enrollments pass through unchanged. -/
def expand (binding : Json) (attempt : Journal.Attempt) : Except String Json := do
  let fields ← binding.getObj?
  unless fields.contains "evaluationPlacement" || fields.contains "evaluationPlacements" do
    return binding
  let schedule ← Schedule.decode binding
  let (prodObj, profile, source, token) ← Hydra.Config.decodeObj binding fun obj =>
    Hydra.Config.fieldWith obj "producer" fun pJson =>
      Hydra.Config.Validate.ofExcept <| Hydra.Config.decodeObj pJson fun pObj =>
        (fun prof src tok => (pObj, prof, src, tok)) <$>
          Hydra.Config.field pObj "profile" <*>
          bytes pObj "journalSource" <*>
          bytes pObj "operation"
  let make := fun (descriptor : RemoteEvaluationWork.Descriptor) (placement : Placement) =>
    Json.mkObj [("worker", toJson placement.worker), ("id", toJson placement.worker),
      ("operation", toJson placement.operation), ("claimant", toJson placement.claimant),
      ("demand", toJson placement.demand), ("descriptor", toJson descriptor.encode)]
  let offers ← match schedule with
    | .single placement => do
      let authority ← (Hydra.Config.field prodObj "authority").toExceptString
      let descriptor ← RemoteEvaluationWork.Descriptor.create attempt
        authority profile source token
      pure #[make descriptor placement]
    | .alternatives first others => do
      let shards ← (Hydra.Config.optField (α := Json) prodObj "shards").toExceptString
      unless prodObj.get? "authority" == some .null && shards.isNone do
        throw "an evaluator roster cannot preselect a journal or an inventory"
      let build ← RemoteEvaluationWork.Descriptor.forRoster attempt profile source token
      discard <| (Hydra.Config.field (α := Array Json) fields "selections").toExceptString
      (#[first] ++ others).mapM fun alt => do
        return make (← build alt.authority) alt.toPlacement
  return Json.mkObj [("placements", toJson offers)]

end Hydra.Controller.EvaluationEnrollment
