{
  cfg,
  constructors,
  ingress,
  privatePostgres,
}:
{
  image,
  receiptA,
  receiptB,
  authorities ? null,
  sources,
  deploymentUids,
  warmWorkers ? cfg.baseline,
  hostname ? null,
  certificateArn ? null,
  albVpcCidr ? null,
}:
let
  k = constructors;
  configs = cfg.fleetConfigs {
    inherit
      receiptA
      receiptB
      authorities
      sources
      ;
  };
  # Only the scaler authenticates to Kubernetes. Keep its token and CA
  # alongside its immutable kubeconfig, not in the other clients' mounts.
  scalerDir = "/run/hydra/scaler";
  scalerConfig =
    cm:
    k.mount "scaler" scalerDir {
      projected = {
        defaultMode = 288;
        sources = [
          { configMap.name = cm.name; }
          {
            configMap = {
              name = "kube-root-ca.crt";
              items = [
                {
                  key = "ca.crt";
                  path = "ca.crt";
                }
              ];
            };
          }
          {
            serviceAccountToken = {
              path = "token";
              expirationSeconds = 3600;
            };
          }
        ];
      };
    };
  # A client gets the private PostgreSQL copy, never the source Secret.
  # Sidecars (the gateway proxy) deliberately bypass the client mounts.
  dbDeployment =
    {
      name,
      data,
      clients,
      sidecars ? [ ],
      podAnnotations ? null,
    }:
    let
      cm = k.mkCm { inherit name data; };
      scaler = name == cfg.scalerName;
      config =
        if scaler then
          scalerConfig cm
        else
          k.mount "config" "/run/hydra/config" { configMap.name = cm.name; };
      client =
        args:
        k.mkContainer (
          args
          // {
            inherit image;
            nonRoot = true;
            volumeMounts = [
              config.mount
              {
                name = privatePostgres.volume.name;
                mountPath = cfg.pgDir;
                readOnly = true;
              }
              k.tmp.mount
            ];
            extra = (args.extra or { }) // {
              env = [
                {
                  name = "LEAN_NUM_THREADS";
                  value = "2";
                }
                {
                  name = "HOME";
                  value = "/tmp";
                }
              ];
            };
          }
        );
    in
    [
      cm.object
      (k.mkDep {
        inherit name podAnnotations;
        replicas = 2;
        rolling = true;
        pod = k.mkPod {
          containers = map client clients ++ sidecars;
          nonRoot = true;
          spreadLabel = k.labels name;
          volumes = [
            config.volume
            k.tmp.volume
            {
              name = "postgres";
              secret = {
                secretName = if scaler then cfg.pgSecretWorker else cfg.pgSecretControl;
                defaultMode = 288;
              };
            }
            privatePostgres.volume
          ];
          extra = {
            initContainers = [ (privatePostgres.init // { inherit image; }) ];
          }
          // (if scaler then { serviceAccountName = k.scalerAccount.name; } else { });
        };
      })
      (k.mkPdb name)
    ];
  scheduler = name: action: file: {
    inherit name;
    command = [ "/bin/hydra-scheduler-postgres" ];
    args = [
      action
      "/run/hydra/config/${file}"
    ];
  };
  reconciler = lane: {
    name = "reconciler-${lane}";
    command = [ "/bin/hydra-evaluation-reconciler-postgres" ];
    args = [
      "--poll-roster"
      "/run/hydra/config/reconcile-${lane}.json"
    ];
  };
in
k.k8sList (
  dbDeployment {
    name = cfg.scalerName;
    data = {
      "scaler.json" = cfg.scalerConfig { inherit receiptA deploymentUids warmWorkers; };
      kubeconfig = {
        apiVersion = "v1";
        kind = "Config";
        current-context = "hydra";
        clusters = [
          {
            name = "local";
            cluster = {
              server = "https://kubernetes.default.svc";
              certificate-authority = "${scalerDir}/ca.crt";
            };
          }
        ];
        contexts = [
          {
            name = "hydra";
            context = {
              cluster = "local";
              user = "scaler";
              inherit (cfg) namespace;
            };
          }
        ];
        users = [
          {
            name = "scaler";
            user.tokenFile = "${scalerDir}/token";
          }
        ];
      };
    };
    clients = [
      {
        name = "scaler";
        command = [ "/bin/hydra-managed-warm-scaler-postgres" ];
        args = [ "${scalerDir}/scaler.json" ];
      }
    ];
  }
  ++ dbDeployment {
    name = cfg.coordinatorName;
    data = {
      inherit (configs)
        "shared-schedule.json"
        "lane-a-schedule.json"
        "lane-b-schedule.json"
        "reconcile-a.json"
        "reconcile-b.json"
        ;
    };
    clients = [
      (scheduler "scheduler" "schedule-managed-warm-shared-group" "shared-schedule.json")
      (scheduler "observer" "advertise-managed-warm-group" "lane-a-schedule.json")
      (reconciler "a")
      (reconciler "b")
    ];
  }
  ++ dbDeployment {
    name = cfg.gatewayName;
    data = { inherit (configs) "gateway.json"; };
    podAnnotations."hydra.io/registration" = "registration-v2";
    clients = [
      {
        name = "gateway";
        command = [ "/bin/hydra-web-gateway" ];
        args = [
          "/run/hydra/config/gateway.json"
          "8089"
        ];
        cpu = "500m";
        extra.readinessProbe = {
          exec.command = [
            "/bin/curl"
            "--fail"
            "--silent"
            "--max-time"
            "4"
            "http://127.0.0.1:8089/api/v1/ready"
          ];
          periodSeconds = 3;
          timeoutSeconds = 5;
        };
      }
    ];
    sidecars = [
      (k.mkContainer {
        inherit image;
        name = "proxy";
        command = [ "/bin/socat" ];
        args = [
          "TCP4-LISTEN:8080,bind=0.0.0.0,reuseaddr,fork"
          "TCP4:127.0.0.1:8089"
        ];
        volumeMounts = [ k.tmp.mount ];
        cpu = "100m";
        memory = "128Mi";
        nonRoot = true;
        extra = {
          ports = [
            {
              name = "http";
              containerPort = 8080;
            }
          ];
          readinessProbe = {
            httpGet = {
              path = "/api/v1/ready";
              port = 8080;
            };
            periodSeconds = 3;
          };
        };
      })
    ];
  }
  ++ ingress { inherit hostname certificateArn albVpcCidr; }
)
