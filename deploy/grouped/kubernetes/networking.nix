# Foundation applies each Service with its policy, in fleet order. The
# optional Ingress is applied later, with the control plane.
{
  lib,
  cfg,
  constructors,
}:
let
  inherit (cfg) gatewayName;
  inherit (constructors)
    labels
    res
    mkNetPol
    workerSel
    ;
  workerSelector = name: workerSel name cfg.slots.${name}.claimant;
  coordinator = labels cfg.coordinatorName;
  # One listener per Service. Its policy must match the same Pods and port.
  listener =
    {
      name,
      port,
      peers,
      selector ? labels name,
      grpc ? true,
      cidr ? null,
    }:
    let
      servicePort = {
        name = if grpc then "grpc" else "http";
        inherit port;
        targetPort = port;
      }
      // lib.optionalAttrs grpc { appProtocol = "kubernetes.io/h2c"; };
      allow = from: {
        inherit from;
        ports = [
          {
            protocol = "TCP";
            inherit port;
          }
        ];
      };
    in
    [
      (res {
        kind = "Service";
        inherit name;
        extra.spec = {
          inherit selector;
          ports = [ servicePort ];
        };
      })
      (mkNetPol name selector (
        [ (allow (map (p: { podSelector.matchLabels = p; }) peers)) ]
        ++ lib.optional (cidr != null) (allow [ { ipBlock.cidr = cidr; } ])
      ))
    ];
in
{
  core =
    extraIngressCidr:
    [ (mkNetPol "default-deny" { } [ ]) ]
    ++ listener {
      name = cfg.plannerName;
      port = cfg.plannerPort;
      peers = [ coordinator ];
    }
    ++ listener {
      name = gatewayName;
      port = 8080;
      grpc = false;
      peers = [ { "hydra.io/submitter" = "true"; } ];
      cidr = extraIngressCidr;
    };

  staging = listener {
    name = cfg.stagingName;
    port = cfg.stagingPort;
    grpc = false;
    peers = map workerSelector cfg.workerNames;
  };

  evaluators = lib.concatMap (
    name:
    listener {
      inherit name;
      port = cfg.evalPort;
      peers = [
        (labels gatewayName)
        coordinator
      ];
    }
  ) cfg.evaluatorNames;

  builders = lib.concatMap (
    name:
    listener {
      inherit name;
      selector = workerSelector name;
      port = cfg.workerPort;
      peers = [ coordinator ];
    }
  ) cfg.workerNames;
}
