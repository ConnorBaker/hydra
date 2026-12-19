module

public import HydraRegistryShardSQLite.IetsRun
import all HydraRegistryShardSQLite.IetsRun
import all HydraRegistryShardSQLite.IetsCoverage

namespace Hydra.Controller.ShardAuthority.IetsRun

open Hydra.Evaluator
open Hydra.Evaluator.ShardPlanner (Geometry)

/-- Each retained name is requested exactly on its owning chunk. -/
public theorem mem_selectedJobs (geometry : Geometry) (chunk : Fin geometry.count)
    (manifest : IetsCoverage.Manifest) (path : List String) :
    path ∈ IetsInventoryJournal.requiredPaths (selectedJobs geometry chunk manifest) ↔
      (∃ expected ∈ manifest.required, expected.name = path) ∧ geometry.owner path = chunk := by
  simp [IetsInventoryJournal.mem_requiredPaths, selectedJobs]
  constructor
  · rintro ⟨expected, ⟨listed, owned⟩, rfl⟩
    exact ⟨⟨expected, listed, rfl⟩, owned⟩
  · rintro ⟨⟨expected, listed, rfl⟩, owned⟩
    exact ⟨expected, ⟨listed, owned⟩, rfl⟩

end Hydra.Controller.ShardAuthority.IetsRun
