# Kubernetes objects shared by the fleet workloads and their network policies.
{ lib, namespace }:
let
  shortHash = value: builtins.substring 0 10 (builtins.hashString "sha256" (builtins.toJSON value));
  labels = name: { "app.kubernetes.io/name" = name; };

  # Keep sources paired with their mounts. Only scratch space is writable.
  mount = name: mountPath: source: {
    volume = {
      inherit name;
    }
    // source;
    mount = {
      inherit name mountPath;
    }
    // lib.optionalAttrs (!(source ? emptyDir)) { readOnly = true; };
  };

  res =
    {
      apiVersion ? "v1",
      kind,
      name,
      namespaced ? true,
      annotations ? null,
      resLabels ? null,
      extra ? { },
    }:
    {
      inherit apiVersion kind;
      metadata = {
        inherit name;
      }
      // lib.optionalAttrs namespaced { inherit namespace; }
      // lib.optionalAttrs (annotations != null) { inherit annotations; }
      // lib.optionalAttrs (resLabels != null) { labels = resLabels; };
    }
    // extra;
in
{
  inherit labels res mount;
  scalerAccount = {
    kind = "ServiceAccount";
    name = "hydra-scaler";
  };
  tmp = mount "tmp" "/tmp" { emptyDir = { }; };
  privateSecret = secretName: {
    inherit secretName;
    defaultMode = 256;
  };

  # Services, NetworkPolicies and Deployments must agree on the whole selector.
  workerSel = name: claimant: {
    "hydra.io/worker" = name;
    "hydra.io/claimant" = claimant;
    "hydra.io/autoscale" = "true";
  };
  k8sList = items: {
    apiVersion = "v1";
    kind = "List";
    inherit items;
  };

  # Hash the serialized files, exactly as they are mounted by the Pods.
  mkCm =
    {
      name,
      data,
    }:
    let
      rendered = builtins.mapAttrs (_: v: if builtins.isString v then v else builtins.toJSON v) data;
      cmName = "${name}-${shortHash rendered}";
    in
    {
      name = cmName;
      object = res {
        kind = "ConfigMap";
        name = cmName;
        extra = {
          immutable = true;
          data = rendered;
        };
      };
    };

  mkPdb = name: {
    apiVersion = "policy/v1";
    kind = "PodDisruptionBudget";
    metadata = { inherit name namespace; };
    spec = {
      minAvailable = 1;
      selector.matchLabels = labels name;
    };
  };

  mkNetPol = name: target: ingress: {
    apiVersion = "networking.k8s.io/v1";
    kind = "NetworkPolicy";
    metadata = { inherit name namespace; };
    spec = {
      podSelector.matchLabels = target;
      policyTypes = [ "Ingress" ];
      inherit ingress;
    };
  };

  mkContainer =
    {
      image,
      name,
      command ? null,
      args ? [ ],
      volumeMounts ? [ ],
      cpu ? "250m",
      memory ? "512Mi",
      nonRoot ? false,
      extra ? { },
    }:
    {
      inherit
        image
        name
        args
        volumeMounts
        ;
      resources.requests = { inherit cpu memory; };
      securityContext = {
        allowPrivilegeEscalation = false;
        readOnlyRootFilesystem = true;
        capabilities.drop = [ "ALL" ];
      }
      // lib.optionalAttrs nonRoot {
        runAsUser = 1000;
        runAsGroup = 1000;
        runAsNonRoot = true;
      };
    }
    // lib.optionalAttrs (command != null) { inherit command; }
    // extra;

  mkPod =
    {
      containers,
      volumes,
      nonRoot ? false,
      seccomp ? true,
      spreadLabel ? null,
      extra ? { },
    }:
    {
      automountServiceAccountToken = false;
      terminationGracePeriodSeconds = 60;
      inherit containers volumes;
    }
    // lib.optionalAttrs (seccomp || nonRoot) {
      securityContext =
        lib.optionalAttrs seccomp { seccompProfile.type = "RuntimeDefault"; }
        // lib.optionalAttrs nonRoot { fsGroup = 1000; };
    }
    // lib.optionalAttrs (spreadLabel != null) {
      topologySpreadConstraints = [
        {
          maxSkew = 1;
          topologyKey = "topology.kubernetes.io/zone";
          whenUnsatisfiable = "ScheduleAnyway";
          labelSelector.matchLabels = spreadLabel;
        }
      ];
    }
    // extra;

  mkDep =
    {
      name,
      pod,
      selector ? labels name,
      replicas ? 1,
      rolling ? false,
      podAnnotations ? null,
      resLabels ? null,
      resAnnotations ? null,
    }:
    res {
      apiVersion = "apps/v1";
      kind = "Deployment";
      inherit name resLabels;
      annotations = resAnnotations;
      extra.spec = {
        inherit replicas;
        selector.matchLabels = selector;
        strategy =
          if rolling then
            {
              type = "RollingUpdate";
              rollingUpdate = {
                maxUnavailable = 0;
                maxSurge = 1;
              };
            }
          else
            { type = "Recreate"; };
        template = {
          metadata = {
            labels = selector;
          }
          // lib.optionalAttrs (podAnnotations != null) { annotations = podAnnotations; };
          spec = pod;
        };
      };
    };
}
