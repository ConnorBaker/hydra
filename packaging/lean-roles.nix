# Nix cache sharing hints from the library imports shared by these roles.
# The checked import graph alone determines each executable's sources.
# Adding imports needs no policy edit. Update a hint when its library is
# removed or renamed (checked by scripts/isolation.nix), or to share new
# common work. Policy changes can repartition the cache for several apps.
{
  execution = [
    "Hydra.Agent"
    "Hydra.Completion.SQLiteHistory"
    "Hydra.Controller"
  ];
  scheduling = [
    "Hydra.Agent.Grpc.Footprint.Group"
    "Hydra.Completion.Postgres"
    "Hydra.Controller.DurableQueue.Pins"
    "Hydra.Controller.NamedEvaluationMaterialization"
    "Hydra.Controller.RemoteEvaluationWork.Grpc"
    "Hydra.Controller.RemoteEvaluationWork.Quiescence"
    "Hydra.Controller.WarmPool.Pressure"
    "Hydra.Controller.WorkerDispatch.Grpc"
    "Hydra.Protocol.RequestReply"
    "Hydra.Scheduler.Grpc"
  ];
  forecast = [
    "Hydra.Scheduler.RecordingForecast.Coverage"
  ];
  telemetry = [
    "Hydra.Agent.NixExecutionBoundary"
    "Hydra.Controller.WarmPool.Pressure"
    "Hydra.Transport.Grpc"
    "Hydra.Usage.SystemdTelemetry"
  ];
  solver = [
    "Hydra.Scheduler.Grpc"
  ];
  promotion = [
    "Hydra.Agent.RecoveryPostgres.RouteConfig"
  ];
  registration = [
    "Hydra.Agent.RecoveryPostgres"
    "Hydra.Controller.JobsetRunRegistry.ColocatedSQLite"
    "Hydra.Controller.PostgresJobsetRunRegistry"
  ];
  direct = [ "Hydra.Web.Command" ];
  gateway = [
    "Hydra.Agent.RecoveryPostgres.RouteConfig"
    "Hydra.Controller"
    "Hydra.Controller.DurableQueue"
    "Hydra.Controller.JobsetRunRegistry.ColocatedSQLite"
    "Hydra.Controller.PostgresJobsetRunRegistry"
    "Hydra.Controller.RemoteEvaluationWork.Grpc"
    "Hydra.Controller.RemoteEvaluationWork.NamedCapacity.Binding"
    "Hydra.Controller.RemoteEvaluationWork.Quiescence"
    "Hydra.Controller.ReportMaterialization"
    "Hydra.Controller.WorkerDispatch.Grpc"
    "Hydra.Scheduler.Grpc"
    "Hydra.Store.Retention"
  ];
  evaluation = [
    "Hydra.Completion.Sql"
    "Hydra.Evaluator.DerivationEvidence"
    "Hydra.Evaluator.Grpc"
    "Hydra.Evaluator.Grpc.Start"
    "Hydra.Usage.PhaseRecording"
    "Hydra.Usage.SystemdTelemetry"
  ];
  realization = [
    "Hydra.Agent.Grpc"
    "Hydra.Agent.Grpc.Footprint.Group"
    "Hydra.Agent.NixExecutionBoundary"
    "Hydra.Agent.RecoveryPostgres.RouteConfig"
    "Hydra.Controller.DurableQueue.Pins"
    "Hydra.Controller.NamedEvaluationMaterialization"
    "Hydra.Protocol.RequestReply"
    "Hydra.Store.Retention"
    "Hydra.Store.VerifiedTransfer"
  ];
  build = [
    "Hydra.Agent.NixExecutionBoundary.Build"
  ];
}
