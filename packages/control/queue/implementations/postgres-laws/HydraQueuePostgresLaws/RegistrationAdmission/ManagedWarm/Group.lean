module

public import HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group
public import HydraQueueLaws.DurableQueue.RegistrationAdmission
import all HydraQueuePostgres.RegistrationAdmission.ManagedWarm.Group

namespace Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm

open Hydra.Completion Hydra.Completion.ResourceReservedPostgres
local notation "Call" => Decision.Call

/-- The protected point read and the live group check precede each grant. -/
public theorem Group.granted {g : Group} {call : Call} {limit a b result}
    {store : ReservedEvidenceStore UInt64 UInt64 String ByteArray}
    (ok : (((g.port limit).admission g.eligibility).guardedUsing store).grant
        call.key call.operation call.request a = .ok result b) :
    ∃ u v, (g.port limit).check call a = .ok true u ∧
      g.eligible call u = .ok true v ∧
      store.grant call.key call.operation call.request v = .ok result b :=
  RegistrationAdmission.Port.grantedEligible (call := call) ok

end Hydra.Controller.DurableQueue.PostgresAdmission.ManagedWarm
