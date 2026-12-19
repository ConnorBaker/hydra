module

public import HydraPlanning.Planning.Measured
import Lean.Data.Json

/-! Bind a trusted recording forecast configuration to local grants before
reading historical profiles. The planner sees only the projected snapshot.
The manifest and recording paths must be protected and bounded by the
operator. Clock alignment, history provenance and baselines are external. -/

namespace Hydra.Controller.Planning.RecordingFile

open Hydra.Scheduler Hydra.Completion Lean

/-- Additional local fields on each recording offer. The request names
the generation. The descriptor includes any named capacity binding. -/
public structure Expected where
  /-- Queue request ID. -/
  request : String
  /-- Alternative within the request. -/
  alternative : String
  /-- Canonical decimal operation ID. -/
  operation : String
  /-- Canonical decimal claimant ID. -/
  claimant : String
  /-- Original first-grant descriptor, before planning. -/
  descriptor : String
  deriving FromJson

/-- Check the manifest even on alternatives the first planner did not choose. -/
public def matchesCalls (capture : Offers UInt64 UInt64 String) (rows : Array Expected) : Bool :=
  rows.all fun row => (capture.callFor row.request row.alternative).any fun call =>
    call.val.request.expected.isNone && toString call.val.operation == row.operation &&
    toString call.val.request.claimant == row.claimant && call.val.request.descriptor == row.descriptor

/-- Every listed placement has exactly the recorded first-grant inputs in
this capture. Request and alternative lookup uses the original binding. -/
public theorem matchesCalls_iff (capture : Offers UInt64 UInt64 String) (rows : Array Expected) :
    matchesCalls capture rows = true ↔ ∀ row ∈ rows, ∃ call,
      capture.callFor row.request row.alternative = some call ∧
      call.val.request.expected = none ∧ toString call.val.operation = row.operation ∧
      toString call.val.request.claimant = row.claimant ∧ call.val.request.descriptor = row.descriptor := by
  rw [matchesCalls, Array.all_eq_true, Array.forall_mem_iff_forall_getElem]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  cases capture.callFor rows[i].request rows[i].alternative <;> simp [and_assoc]


end Hydra.Controller.Planning.RecordingFile
