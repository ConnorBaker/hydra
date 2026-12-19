module

public import HydraWeb.Jobsets.NamedResult
public import HydraWorkerServer.Grpc
public import HydraWorkerServerLaws.Grpc
public import HydraWebGatewayLaws.Jobsets.NamedResult.Runtime
import HydraNixExecutionLaws.NativeResult
import all HydraWeb.Jobsets.NamedResult

namespace Hydra.Web.Jobsets.NamedResult

open Hydra.Agent Hydra.Agent.Control

local notation "Token" => ST.Internal.Void IO.RealWorld

/-- If the corresponding worker interpreter served the positive reply,
the result really names its checked bundle's single output. This does
not prove physical delivery, current availability or retention. -/
public theorem interpreted {q : Query} {r : Result q} {snap : Snapshot}
    {worker : ExecutionAuthority.Worker UInt64 UInt64 String Store.Realization.Bundle Decision}
    {s t : Token} (served : Agent.Grpc.Interpreted worker r.handle snap s t)
    (positive : snap.localReply = some (.ok r.evidence)) :
    ∃ observed bundle, worker.observe r.handle s = .ok (some observed) t ∧
      observed.reply = some (.ok bundle) ∧ bundle.derivationPath = q.derivationPath ∧
      bundle.outputs.toList = [(q.selection.output, r.evidence.outputPath)] := by
  obtain ⟨observed, obs, _, result⟩ := Agent.Grpc.interpreted_observation served
  cases reply : observed.reply with
  | none => simp [reply, positive] at result
  | some value =>
    cases value with
    | error => simp [reply, positive] at result
    | ok bundle =>
      simp only [reply, positive, Option.some.injEq, Except.ok.injEq] at result
      obtain ⟨ev, extracted, eq⟩ := result
      subst ev
      obtain ⟨drv, outputs⟩ := NativeResult.evidenceOf_exact extracted
      obtain ⟨_, _, path, name, _⟩ := r.supported
      exact ⟨observed, bundle, obs, reply, drv.trans path, by rw [outputs, name]⟩

end Hydra.Web.Jobsets.NamedResult
