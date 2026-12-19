module

public import HydraAdmission.RemoteEvaluationWork
public import HydraEvaluationRpc.Grpc.Start.Client
public import HydraEvaluationRpc.Grpc.Client

@[expose] public section

namespace Hydra.Controller.RemoteEvaluationWork

/-- A protected route keeps a single validated authority index through
Start, every read and the dedicated prelaunch receipt. -/
def Protected.grpc (id : Hydra.Evaluator.JournalAuthority.Id) (claimant : UInt64) (transport : Hydra.Evaluator.Grpc.Endpoint)
    (reconstructionBytes : Nat := Hydra.Evaluator.Grpc.maxReportBytes) :
    Protected Hydra.Evaluator.Grpc.Start.Error id where
  claimant := claimant
  start := Hydra.Evaluator.Grpc.Start.startAtAuthorityOn transport id
  reader := Hydra.Evaluator.Grpc.readerAtAuthority transport id reconstructionBytes
  prelaunch := Hydra.Evaluator.Grpc.Start.prelaunchOn transport id

/-- Select a protected endpoint without offering a legacy fallback. -/
def Endpoint.grpcProtected (id : Hydra.Evaluator.JournalAuthority.Id) (claimant : UInt64)
    (transport : Hydra.Evaluator.Grpc.Endpoint)
    (reconstructionBytes : Nat := Hydra.Evaluator.Grpc.maxReportBytes) : Endpoint Hydra.Evaluator.Grpc.Start.Error :=
  .bound (Protected.grpc id claimant transport reconstructionBytes)

/-- An ordinary endpoint cannot submit or observe work labelled with a
reserved journal identity, even when a legacy server is reachable. -/
def Endpoint.grpc (authority : String) (claimant : UInt64) (transport : Hydra.Evaluator.Grpc.Endpoint)
    (reconstructionBytes : Nat := Hydra.Evaluator.Grpc.maxReportBytes) :
    Endpoint Hydra.Evaluator.Grpc.Start.Error :=
  if authority.startsWith Hydra.Evaluator.JournalAuthority.marker then
    let reason := "reserved evaluator journal identity requires a protected endpoint"
    .legacy ⟨authority, claimant, fun _ _ _ => pure (.error (.invalidRequest reason)),
      ⟨fun _ _ _ => throw (IO.userError reason)⟩⟩
  else
    .legacy ⟨authority, claimant, Hydra.Evaluator.Grpc.Start.startAttributedOn transport,
      Hydra.Evaluator.Grpc.reader transport reconstructionBytes⟩

end Hydra.Controller.RemoteEvaluationWork
