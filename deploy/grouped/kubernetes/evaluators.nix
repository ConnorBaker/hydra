{
  lib,
  cfg,
  constructors,
  daemon,
}:
{
  image,
  authorities,
  sources,
  zones,
}:
let
  k = constructors;
  prepMounts = daemon.mounts ++ [ k.tmp.mount ];
  # Withdraw a broken listener, not a potentially active producer.
  # The generic gRPC health check cannot observe the Pod-local store.
  readinessProbe =
    if daemon.portable then
      {
        exec.command = [
          "/bin/sh"
          "-ec"
          "/bin/nix --store daemon store info >/dev/null && exec /bin/grpc-health-probe -addr=127.0.0.1:${toString cfg.evalPort}"
        ];
        failureThreshold = 1;
        timeoutSeconds = 5;
      }
    else
      { grpc.port = cfg.evalPort; };
in
k.k8sList (
  lib.concatLists (
    lib.imap0 (
      i: name:
      let
        peer = builtins.elemAt cfg.evaluatorNames (1 - i);
        zone = builtins.elemAt zones i;
        cm = k.mkCm {
          inherit name;
          data."evaluator.json" = cfg.evaluatorConfig {
            journalService = builtins.elemAt cfg.evaluatorServices i;
            inherit sources;
            authority = builtins.elemAt authorities i;
          };
        };
        config = k.mount "config" "/run/hydra/evaluator" { configMap.name = cm.name; };
        postgres = k.mount "postgres" cfg.pgDir {
          secret = k.privateSecret (if i == 0 then cfg.pgSecretEvalA else cfg.pgSecretEvalB);
        };
      in
      [
        cm.object
        (k.mkDep {
          inherit name;
          pod = k.mkPod {
            volumes = daemon.volumes ++ [
              config.volume
              postgres.volume
              k.tmp.volume
            ];
            containers = [
              (k.mkContainer {
                inherit image;
                name = "evaluator";
                args = [ "evaluator" ];
                cpu = "500m";
                memory = "1Gi";
                volumeMounts = prepMounts ++ [
                  config.mount
                  postgres.mount
                ];
                extra = {
                  inherit readinessProbe;
                  env = [
                    (lib.nameValuePair "IETS_CACHE" "false")
                    (lib.nameValuePair "HYDRA_EVALUATOR_CONFIG" "${config.mount.mountPath}/evaluator.json")
                  ];
                };
              })
            ];
            extra = {
              initContainers = lib.optional (!daemon.portable) (
                k.mkContainer {
                  inherit image;
                  name = "prepare";
                  args = [ "prepare-store" ];
                  volumeMounts = prepMounts;
                }
              );
              affinity = {
                nodeAffinity.preferredDuringSchedulingIgnoredDuringExecution = [
                  {
                    weight = 100;
                    preference.matchExpressions = [
                      {
                        key = "topology.kubernetes.io/zone";
                        operator = "In";
                        values = [ zone ];
                      }
                    ];
                  }
                ];
                podAntiAffinity.preferredDuringSchedulingIgnoredDuringExecution = [
                  {
                    weight = 100;
                    podAffinityTerm = {
                      topologyKey = "topology.kubernetes.io/zone";
                      labelSelector.matchLabels = k.labels peer;
                    };
                  }
                ];
              };
            };
          };
        })
      ]
    ) cfg.evaluatorNames
  )
)
