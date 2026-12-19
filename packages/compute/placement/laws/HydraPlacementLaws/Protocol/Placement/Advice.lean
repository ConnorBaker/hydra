module

public import HydraPlanning.PhaseAdvice
public import HydraPlacementSession.Protocol.Placement.Service
import all HydraPlacementSession.Protocol.Placement.Service

namespace Hydra.Protocol.Placement.Service

open Hydra.Scheduler

variable {s : Snapshot} {p : Snapshot.Plan}

/-- Refining placements preserves and reflects the count objective on the
original hard observation, even when a projected solve is partial. This
does not identify which planner produced the refined placement. -/
public theorem maximumCardinality_advice_iff (advice : PhaseAdvice.Advice s p)
    (valid : s.validate p = .ok ()) :
    Delivered maximumCardinality s advice.result.1 ↔ Delivered maximumCardinality s p := by
  obtain ⟨work, checked⟩ := advice.result_refines valid
  have count : advice.result.1.selected.size = p.selected.size := by
    simpa only [Array.size_map] using congrArg Array.size work
  rw [exchange_iff, exchange_iff, and_iff_left ((s.validate_iff _).mp checked),
    and_iff_left ((s.validate_iff _).mp valid)]
  simp only [maximumCardinality, count]

end Hydra.Protocol.Placement.Service
