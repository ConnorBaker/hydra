module

public import Hydra.Controller.RemoteEvaluationWork
public import Hydra.Completion.ResourceReservation

/-! A trigger retains the evaluator and the resource request together. The
registry allocates the invocation during that same commit. Queue readers
supply the allocated attempt when interpreting this form of enrollment. -/

namespace Hydra.Controller.EvaluationEnrollment

open Lean Hydra.Evaluator
open Hydra.Completion.ResourceReservation (Charge)

/-- The placement inputs fixed before allocating the attempt. -/
public structure Placement where
  worker : String
  operation : UInt64
  claimant : UInt64
  demand : Array Charge
  deriving FromJson, ToJson

private def bytes (json : Json) (name : String) : Except String ByteArray := do
  let data ← json.getObjValAs? (Array Nat) name
  unless data.all (· < 256) do throw s!"invalid byte in {name}"
  return ⟨data.map UInt8.ofNat⟩

/-- Expand a retained evaluator placement at its registry-assigned attempt.
Already explicit enrollments pass through unchanged. -/
public def expand (binding : Json) (attempt : Journal.Attempt) : Except String Json := do
  let fields ← binding.getObj?
  let some raw := fields.get? "evaluationPlacement" | return binding
  if fields.contains "placements" then throw "ambiguous evaluation enrollment"
  let placement : Placement ← fromJson? raw
  unless !placement.worker.trimAscii.isEmpty && placement.demand.any (·.units > 0) do
    throw "a scheduled evaluator requires a worker and positive resource demand"
  let producer ← binding.getObjVal? "producer"
  let descriptor ← RemoteEvaluationWork.Descriptor.create attempt
    (← producer.getObjValAs? String "authority") (← producer.getObjValAs? String "profile")
    (← bytes producer "journalSource") (← bytes producer "operation")
  let offer := Json.mkObj [("worker", toJson placement.worker), ("id", toJson placement.worker),
    ("operation", toJson placement.operation), ("claimant", toJson placement.claimant),
    ("demand", toJson placement.demand), ("descriptor", toJson descriptor.encode)]
  return Json.mkObj [("placements", toJson #[offer])]

end Hydra.Controller.EvaluationEnrollment
