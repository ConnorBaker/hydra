# This entry point also works in a restricted evaluator, without a flake.
let
  constructors = import ./constructors.nix;
  privatePostgres = import ./private-postgres.nix;
in
{
  inherit constructors privatePostgres;

  mkWorkloads =
    {
      lib,
      cfg,
      portable,
      pooled,
      cacheGateway,
      accountAnnotations,
      spotTolerations,
      ingress,
    }:
    let
      common = {
        inherit lib cfg;
        constructors = constructors {
          inherit lib;
          inherit (cfg) namespace;
        };
      };
      networking = import ./networking.nix common;
      daemon = import ./daemon.nix {
        inherit (common) constructors;
        inherit portable;
      };
    in
    {
      mkFoundation = import ./foundation.nix (
        common // { inherit daemon networking accountAnnotations; }
      );
      mkBuilders = import ./builders.nix (common // { inherit pooled cacheGateway spotTolerations; });
      mkControlPlane = import ./control-plane.nix {
        inherit cfg privatePostgres ingress;
        inherit (common) constructors;
      };
      mkEvaluators = import ./evaluators.nix (common // { inherit daemon; });
    };
}
