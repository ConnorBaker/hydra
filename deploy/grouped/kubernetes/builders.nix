{
  lib,
  cfg,
  constructors,
  pooled,
  cacheGateway,
  spotTolerations,
}:
{
  workerImage,
  nativeCache ? null,
  cacheImage ? null,
  receiptA,
  cacheBucket,
  region,
  warmWorkers ? cfg.baseline,
  advertisedDerivationCaches ? null,
  trustedPublicKeys ? [ ],
  inputCacheSecret ? null,
  inputCacheCaSecret ? null,
  cacheEndpoint ? null,
  compression ? null,
  cacheCredentialsSecret ? null,
}:
assert lib.assertMsg (cfg.validWarm warmWorkers) "Invalid warm baseline";
assert
  nativeCache == null
  || (
    cacheCredentialsSecret == null && nativeCache.bucket == cacheBucket && nativeCache.region == region
  );
let
  k = constructors;
  inherit (cfg) workerPort;
  qa = receiptA.managedWarmQueue;
  keyed = secretName: key: {
    inherit secretName;
    items = [
      {
        inherit key;
        path = key;
      }
    ];
  };
  nixLines = [
    "substitute = false"
    "substituters ="
    "require-sigs = true"
    "narinfo-cache-negative-ttl = 0"
    "narinfo-cache-positive-ttl = 0"
  ]
  ++ lib.optional (trustedPublicKeys != [ ]) (
    "trusted-public-keys = " + lib.concatStringsSep " " trustedPublicKeys
  )
  ++ lib.optional (inputCacheSecret != null) "netrc-file = /run/hydra/input-cache/netrc"
  ++ lib.optional (inputCacheCaSecret != null) "ssl-cert-file = /run/hydra/input-cache-ca/ca.crt";
  env = lib.nameValuePair;
  nixEnv = lib.optional (advertisedDerivationCaches != null) (
    env "NIX_CONFIG" (lib.concatStringsSep "\n" nixLines + "\n")
  );
  # Only the gateway mounts its identity volumes. Direct S3 clients
  # (including Garage) need the SDK environment on the worker instead.
  storage =
    if nativeCache != null then
      let
        gateway = cacheGateway {
          cache = nativeCache;
          image = cacheImage;
          reader = false;
        };
      in
      {
        cacheUrl = "http://127.0.0.1:18082/cache";
        env = nixEnv;
        mounts = [ ];
        inherit (gateway) volumes;
        pod = { inherit (gateway) initContainers; };
      }
    else
      let
        credentials = cacheCredentialsSecret != null;
        directory = "/run/hydra/s3-credentials";
      in
      {
        cacheUrl = null;
        env = [
          (env "AWS_CA_BUNDLE" "/etc/ssl/certs/ca-bundle.crt")
        ]
        ++ nixEnv
        ++ lib.optionals credentials [
          (env "AWS_SHARED_CREDENTIALS_FILE" "${directory}/credentials")
          (env "AWS_CONFIG_FILE" "/dev/null")
          (env "AWS_EC2_METADATA_DISABLED" "true")
        ];
        mounts = lib.optional credentials (
          k.mount "s3-credentials" directory {
            secret = keyed cacheCredentialsSecret "credentials" // {
              defaultMode = 256;
            };
          }
        );
        volumes = [ ];
        pod = { };
      };
  shared = [
    (k.mount "postgres" cfg.pgDir { secret = k.privateSecret cfg.pgSecretWorker; })
    (k.mount "cache-key" "/run/hydra-cache" { secret = k.privateSecret cfg.cacheKeySecret; })
    (k.mount "execution" "/execution" { emptyDir = { }; })
  ]
  ++ lib.optional (inputCacheSecret != null) (
    k.mount "input-cache" "/run/hydra/input-cache" {
      secret = keyed inputCacheSecret "netrc" // {
        defaultMode = 256;
      };
    }
  )
  ++ lib.optional (inputCacheCaSecret != null) (
    k.mount "input-cache-ca" "/run/hydra/input-cache-ca" {
      secret = keyed inputCacheCaSecret "ca.crt";
    }
  )
  ++ storage.mounts;
in
k.k8sList (
  lib.concatMap (
    name:
    let
      inherit (cfg.slots.${name}) claimant;
      pool = cfg.poolFor.${name};
      sel = k.workerSel name claimant;
      cm = k.mkCm {
        inherit name;
        data."worker.json" = cfg.workerConfig {
          inherit (storage) cacheUrl;
          inherit
            receiptA
            claimant
            cacheBucket
            region
            advertisedDerivationCaches
            cacheEndpoint
            compression
            ;
        };
      };
      mounts = [ (k.mount "worker" "/run/hydra/worker" { configMap.name = cm.name; }) ] ++ shared;

    in
    [
      cm.object
      (k.mkDep {
        inherit name;
        selector = sel;
        replicas = if builtins.elem name warmWorkers then 1 else 0;
        podAnnotations."cluster-autoscaler.kubernetes.io/safe-to-evict" = "false";
        resLabels = sel;
        resAnnotations = {
          "hydra.io/history" = qa.wireHistory;
          "hydra.io/scope" = qa.scope;
        };
        pod = k.mkPod {
          seccomp = false;
          volumes = map (v: v.volume) mounts ++ storage.volumes;
          containers = [
            {
              name = "worker";
              image = workerImage;
              command = [
                "/bin/sh"
                "-ec"
                "chmod 0700 /execution && exec /bin/hydra-managed-warm-worker-postgres-pod /run/hydra/worker/worker.json"
              ];
              securityContext = {
                privileged = true;
                runAsUser = 0;
              };
              ports = [
                {
                  name = "grpc";
                  containerPort = workerPort;
                }
              ];
              readinessProbe = {
                grpc.port = workerPort;
                periodSeconds = 2;
              };
              resources.requests = {
                cpu = "500m";
                memory = "1Gi";
              };
              env = [
                {
                  name = "HYDRA_WORKER_INSTANCE";
                  valueFrom.fieldRef = {
                    apiVersion = "v1";
                    fieldPath = "metadata.uid";
                  };
                }
              ]
              ++ storage.env;
              volumeMounts = map (v: v.mount) mounts;
            }
          ];
          extra = {
            serviceAccountName = "hydra-cache-writer";
            nodeSelector."hydra.io/builder" = pool;
            tolerations = [
              {
                key = "hydra.io/builder";
                operator = "Equal";
                value = pool;
                effect = "NoSchedule";
              }
            ]
            ++ spotTolerations nativeCache pool;
          }
          // storage.pod
          // lib.optionalAttrs pooled {
            affinity.podAntiAffinity.requiredDuringSchedulingIgnoredDuringExecution = [
              {
                topologyKey = "kubernetes.io/hostname";
                labelSelector.matchLabels."hydra.io/autoscale" = "true";
              }
            ];
          };
        };
      })
    ]
  ) cfg.workerNames
)
