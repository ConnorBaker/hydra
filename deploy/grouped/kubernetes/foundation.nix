{
  lib,
  cfg,
  constructors,
  networking,
  accountAnnotations,
  daemon,
}:
{
  image,
  albVpcCidr ? null,
  includeBuiltInStaging ? true,
  nativeCache ? null,
}:
let
  k = constructors;
  inherit (k) scalerAccount;
  scalerRole = {
    apiGroup = "rbac.authorization.k8s.io";
    kind = "Role";
    inherit (scalerAccount) name;
  };
  cacheAccount =
    role:
    k.res {
      kind = "ServiceAccount";
      name = "hydra-cache-${role}";
      annotations = accountAnnotations nativeCache role;
    };
  # Both single-container services mount all their volumes, in order.
  service = name: bindings: container: [
    (k.mkDep {
      inherit name;
      replicas = 2;
      rolling = true;
      pod = k.mkPod {
        nonRoot = container.nonRoot or false;
        spreadLabel = k.labels name;
        volumes = map (b: b.volume) bindings;
        containers = [
          (k.mkContainer (
            container
            // {
              inherit image;
              volumeMounts = map (b: b.mount) bindings;
            }
          ))
        ];
      };
    })
    (k.mkPdb name)
  ];
  stagingMounts = daemon.bindings ++ [
    (k.mount "staging-key" "/run/hydra-staging" { secret = k.privateSecret cfg.stagingKeySecret; })
    k.tmp
  ];
in
k.k8sList (
  [
    (k.res {
      kind = "Namespace";
      name = cfg.namespace;
      namespaced = false;
    })
    (k.res scalerAccount)
    (cacheAccount "writer")
    (cacheAccount "reader")
    (k.res {
      apiVersion = "${scalerRole.apiGroup}/v1";
      inherit (scalerRole) kind name;
      extra.rules = [
        {
          apiGroups = [ "apps" ];
          resources = [ "deployments" ];
          resourceNames = cfg.workerNames;
          verbs = [
            "get"
            "patch"
          ];
        }
        {
          apiGroups = [ "apps" ];
          resources = [ "replicasets" ];
          verbs = [ "list" ];
        }
        {
          apiGroups = [ "" ];
          resources = [ "pods" ];
          verbs = [ "list" ];
        }
      ];
    })
    (k.res {
      apiVersion = "${scalerRole.apiGroup}/v1";
      kind = "RoleBinding";
      inherit (scalerRole) name;
      extra = {
        subjects = [ (scalerAccount // { inherit (cfg) namespace; }) ];
        roleRef = scalerRole;
      };
    })
  ]
  ++ networking.core albVpcCidr
  ++ service cfg.plannerName [ k.tmp ] {
    name = "planner";
    command = [ "/bin/hydra-scheduler-highs" ];
    args = [ "0.0.0.0:${toString cfg.plannerPort}" ];
    nonRoot = true;
    extra.readinessProbe.grpc.port = cfg.plannerPort;
  }
  ++ lib.optionals includeBuiltInStaging (
    networking.staging
    ++ service cfg.stagingName stagingMounts {
      name = "staging";
      args = [ "staging-cache" ];
      extra.readinessProbe.httpGet = {
        path = "/nix-cache-info";
        port = cfg.stagingPort;
      };
    }
  )
  ++ networking.evaluators
  ++ networking.builders
)
