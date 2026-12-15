{
  pkgs,
  writer,
  executor,
}:
let
  profile = import ./. { inherit writer executor; };
  json = role: pkgs.writeText "hydra-cloud-${role}.json" (builtins.toJSON profile.${role});
in
pkgs.linkFarm "hydra-cloud" {
  "pg_service.conf" = pkgs.writeText "pg_service.conf" profile.serviceFile;
  "gateway.json" = json "gateway";
  "evaluator.json" = json "evaluator";
  "worker.json" = json "worker";
}
