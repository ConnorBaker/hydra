module

public import HydraNix.NixActivities
import all HydraNix.NixActivities

/-! Activity transcript lookup laws. -/

namespace Hydra.Agent.NixActivities

/-- A repeated derivation, even with reused activity IDs and equal bytes,
cannot answer for a distinct invocation. -/
public theorem Transcript.read_iff (capture : Transcript) (expected : Target) (id ordinal : Nat)
    (text : String) :
    capture.read? expected id ordinal = some text ↔
      capture.target = expected ∧ capture.activityId = id ∧ capture.ordinal = ordinal ∧
      capture.text = text := by
  simp [read?, and_assoc]
