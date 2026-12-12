{
  pkgs,
  databaseHosts ? [
    "kube1"
    "kube2"
    "kube3"
  ],
}:

assert builtins.length (pkgs.lib.unique databaseHosts) >= 3;

let
  operator = pkgs.dockerTools.pullImage {
    imageName = "ghcr.io/cloudnative-pg/cloudnative-pg";
    imageDigest = "sha256:addfddd1362843ff1e59adedc5ef271f5f3599ec399de8f658836a3c4bfb1812";
    sha256 = "sha256-KISqhoMuWS3C/SsUq+9DaGJjYAc3O9Pd23UiqfF70XY=";
    finalImageName = "ghcr.io/cloudnative-pg/cloudnative-pg";
    finalImageTag = "1.30.3";
  };
  postgres = pkgs.dockerTools.pullImage {
    imageName = "ghcr.io/cloudnative-pg/postgresql";
    imageDigest = "sha256:2644cef9f3d8a8e6a340b496ca58f2b5c91f6e94f1faebd8b58d1850671f9e58";
    sha256 = "sha256-j70ZzU/O2vRsVcm7F2/0WAySRNLfrM3tKVQMycx/fmg=";
    finalImageName = "ghcr.io/cloudnative-pg/postgresql";
    finalImageTag = "17.11-minimal-trixie";
  };
  imageRef = image: "${image.imageName}:${image.imageTag}";
  release = pkgs.fetchurl {
    url = "https://raw.githubusercontent.com/cloudnative-pg/cloudnative-pg/v1.30.3/releases/cnpg-1.30.3.yaml";
    hash = "sha256-Mbn/JKfmnebSdC/8fzv7A2PaCpj18UlbxiWi7kgXclE=";
  };
  fixtureSecret = {
    apiVersion = "v1";
    kind = "Secret";
    metadata = {
      name = "hydra-db-app";
      namespace = "hydra";
    };
    type = "kubernetes.io/basic-auth";
    stringData = {
      username = "hydra";
      password = "fixture-hydra-postgres";
    };
  };
  cluster = {
    apiVersion = "postgresql.cnpg.io/v1";
    kind = "Cluster";
    metadata = {
      name = "hydra-db";
      namespace = "hydra";
    };
    spec = {
      instances = 3;
      imageName = imageRef postgres;
      imagePullPolicy = "Never";
      affinity = {
        enablePodAntiAffinity = true;
        podAntiAffinityType = "required";
        topologyKey = "kubernetes.io/hostname";
        nodeAffinity.requiredDuringSchedulingIgnoredDuringExecution.nodeSelectorTerms = [
          {
            matchExpressions = [
              {
                key = "kubernetes.io/hostname";
                operator = "In";
                values = databaseHosts;
              }
            ];
          }
        ];
      };
      storage = {
        storageClass = "local-path";
        size = "1Gi";
      };
      bootstrap.initdb = {
        database = "hydra";
        owner = "hydra";
        secret.name = fixtureSecret.metadata.name;
      };
      postgresql = {
        parameters.synchronous_commit = "on";
        synchronous = {
          method = "any";
          number = 1;
          dataDurability = "required";
          failoverQuorum = true;
        };
      };
    };
  };
  database = suffix: {
    apiVersion = "postgresql.cnpg.io/v1";
    kind = "Database";
    metadata = {
      name = "hydra-${suffix}";
      namespace = "hydra";
    };
    spec = {
      name = "hydra_${suffix}";
      owner = "hydra";
      cluster.name = cluster.metadata.name;
    };
  };
in
{
  inherit databaseHosts;
  images = [
    operator
    postgres
  ];
  imageRefs = map imageRef [
    operator
    postgres
  ];
  operatorManifest = pkgs.runCommand "hydra-cnpg-airgap.yaml" { } ''
    substitute ${release} "$out" \
      --replace-fail 'imagePullPolicy: Always' 'imagePullPolicy: Never'
  '';
  resources = (pkgs.formats.json { }).generate "hydra-cnpg-fixture.json" {
    apiVersion = "v1";
    kind = "List";
    items = [
      fixtureSecret
      cluster
      (database "a")
      (database "b")
    ];
  };
  python = builtins.readFile ./kubernetes-postgres.py;
}
