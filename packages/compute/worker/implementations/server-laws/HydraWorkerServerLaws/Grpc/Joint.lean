module

public import HydraWorkerServer.Grpc.Joint
import HydraFoundationProof.WP
public import HydraWorkerRpc.Grpc.Joint
import HydraWorkerRecoverySQLite.ReservationScope
import HydraNixExecution.NixExecutionBoundary.NamedExecution
import HydraStore.Retention
import HydraWorkerServerLaws.Grpc
import all HydraWorkerServer.Grpc.Joint

namespace Hydra.Agent.Grpc.Joint

open Hydra.Protocol.WorkerControl.Joint (Route)

open NixExecutionBoundary

open Store

open Hydra.WP Std.WP

section
set_option experimental.vcgen true

/-- Invert the actual provider branch. A recognized acceptance requires
activation, exact configured demand, original protected reference and the
session's guarded completion on the same dispatch. -/
public theorem Installed.accepted {w : Installed} {r h expected actual s t}
    (ok : w.perform ⟨r, h, .commit expected⟩ s = .ok (.accepted actual) t) :
    r = w.route ∧ h.dispatch.claimant = w.route.claimant ∧ h.dispatch.descriptor ∈ w.descriptors ∧
    ∃ a b c original terminal, w.verify s = .ok () a ∧
      w.session.retained h a = .ok (some original) b ∧ expected = original.reference ∧
      w.session.worker.bind h b = .ok .bound c ∧
      w.session.complete h expected c = .ok (some terminal) t ∧ actual = terminal.reference := by
  apply Triple.of_ok ok
  unfold perform commit
  vcgen
  all_goals grind

end

end Hydra.Agent.Grpc.Joint
