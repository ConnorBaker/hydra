{
  pkgs,
  writer ? null,
  route ? null,
  executor,
  builder ? executor,
  retainDerivation ? true,
}:
let
  profile = import ./. {
    inherit
      writer
      route
      executor
      builder
      retainDerivation
      ;
  };
  json = role: pkgs.writeText "hydra-cloud-${role}.json" (builtins.toJSON profile.${role});
in
pkgs.linkFarm "hydra-cloud" {
  "pg_service.conf" = pkgs.writeText "pg_service.conf" profile.serviceFile;
  "gateway.json" = json "gateway";
  "evaluator.json" = json "evaluator";
  "worker.json" = json "worker";
}
// {
  inherit profile;
}
