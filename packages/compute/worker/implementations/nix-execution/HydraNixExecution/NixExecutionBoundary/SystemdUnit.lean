module

public import HydraCompletionApi.LaunchRecovery

/-! The launcher and its observer must agree on the systemd unit for an
admitted occurrence. The boundary supplies a canonical lowercase hex scope
and the binding supplies the numeric occurrence. -/

namespace Hydra.Agent.NixExecutionBoundary

private def managerUnitName (identity : Recovery.ExecutionIdentity) (role : String) : String :=
  s!"hydra-{role}-{identity.boundary}-{identity.occurrence}.service"

/-- The transient build unit for a managed execution occurrence. Its manager
reports the separate cgroup and invocation observed by telemetry collectors. -/
public def buildUnitName (identity : Recovery.ExecutionIdentity) : String :=
  managerUnitName identity "build"

/-- The detached executor runs in a separate unit from the build it starts. -/
public def executorUnitName (identity : Recovery.ExecutionIdentity) : String :=
  managerUnitName identity "executor"

end Hydra.Agent.NixExecutionBoundary
