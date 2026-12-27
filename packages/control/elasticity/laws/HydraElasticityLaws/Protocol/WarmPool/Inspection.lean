module

public import HydraElasticity.WarmPool.Inspection
public import HydraElasticityLaws.WarmPool.Pressure
public import HydraElasticitySession.Protocol.WarmPool
import all HydraElasticity.WarmPool.Inspection
import all HydraElasticityLaws.WarmPool.Pressure
import all HydraElasticity.WarmPool
public import HydraFoundationProof.WP
public import HydraElasticityLaws.Protocol.WarmPool

/-! Interpret an inspection row against the actual reads. Its ledger
input is supplied separately. Neither the projection nor agreement
on the instance confers permission to launch. -/

namespace Hydra.Protocol.WarmPool.Inspection

open Hydra.Controller.WarmPool
open Hydra.Controller.WarmPool.Inspection
open Hydra.Controller.Planning
open Hydra.WP Std.WP

variable {read : UInt64 → IO View} {worker : Worker} {d : Demand} {v : View}
  {s t : World} {yes : Bool}

/-- A closed gate cannot match absent readiness. Both observations
must name the same executor, with one desired replica. -/
public theorem matched_iff :
    matched d v = true ↔ v.desired = true ∧ ∃ i, d.admitted = some i ∧ v.serving = some i := by
  simp only [matched, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨⟨i, admitted⟩, same⟩, desired⟩
    exact ⟨desired, i, admitted, same.symm.trans admitted⟩
  · rintro ⟨desired, i, admitted, serving⟩
    exact ⟨⟨⟨i, admitted⟩, admitted.trans serving.symm⟩, desired⟩

end Hydra.Protocol.WarmPool.Inspection
