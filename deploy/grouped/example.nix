# Non-secret input to hydra-fleet-initialize. The service file is a runtime
# path; never put the database credentials in this plan.
{
  serviceFile,
  sharedEvaluation ? true,
  elastic ? true,
  actor ? "installer",
  installation ? "demo",
}:
let
  spec = (import ./model).exampleSpec;
  endpoint = host: port: { inherit host port; };
  endpoints = {
    planner = endpoint "highs" 50080;
    evaluators = builtins.mapAttrs (lane: _: endpoint "eval-${lane}" 20060) spec.lanes;
    workers = builtins.mapAttrs (worker: _: endpoint worker 20070) spec.slots;
  };
in
{
  inherit actor installation;
  settings = {
    inherit
      spec
      endpoints
      serviceFile
      sharedEvaluation
      elastic
      ;
    scalerElection = true;
  };
  sources = builtins.mapAttrs (lane: _: {
    source = "/run/hydra-fleet/sources/${lane}.nix";
    inherit (spec) evaluationArgs;
  }) spec.lanes;
  bindings = {
    inherit endpoints;
    release = "demo";
  };
}
