{ pkgs }:

let
  inherit (pkgs) lib;
  controllerNamespace = "envoy-gateway-system";
  release = pkgs.fetchurl {
    url = "https://github.com/envoyproxy/gateway/releases/download/v1.10.1/install.yaml";
    hash = "sha256-/uKY9LUK7PHmGjVsqJ3376ErB+iX7R4ahvV+n74P+3A=";
  };
  controller = pkgs.dockerTools.pullImage {
    imageName = "docker.io/envoyproxy/gateway";
    imageDigest = "sha256:e583ac64710d6a88f2dbf927b684e34fbd79452ae467b5e75ca1b1ea97143755";
    sha256 = "sha256-GXBYVd/4Lie2nqMvG1/6JKwEJkhxuHrIejVYrzbPDxE=";
    finalImageName = "docker.io/envoyproxy/gateway";
    finalImageTag = "v1.10.1";
  };
  envoy = pkgs.dockerTools.pullImage {
    imageName = "docker.io/envoyproxy/envoy";
    imageDigest = "sha256:16e0d4dac937ffa34103aa6ba1013dc2030b9de2a249273c8d23c7c5c2989664";
    sha256 = "sha256-R7emy1PI19/Xsci1H48KKoljNG/BY7tWyeAbATdi7HU=";
    finalImageName = "docker.io/envoyproxy/envoy";
    finalImageTag = "distroless-v1.40.2";
  };
  images = [
    controller
    envoy
  ];
  imageRef = image: "${image.imageName}:${image.imageTag}";
  manifest = pkgs.runCommand "envoy-gateway-fixture-install.yaml" { } ''
    substitute ${release} "$out" \
      --replace-fail "image: envoyproxy/gateway:v1.10.1" "image: ${imageRef controller}" \
      --replace-fail "imagePullPolicy: IfNotPresent" "imagePullPolicy: Never"
  '';
  gatewayApiVersion = "gateway.networking.k8s.io/v1";
in
{
  inherit images;
  imageRefs = map imageRef images;

  # Call after the controller and dataplane image archives have been imported.
  install = ''
    from datetime import timedelta

    def install_envoy_gateway(machine):
        machine.succeed("k3s kubectl apply --server-side -f ${manifest}", timeout=timedelta(seconds=180))
        for resource in ("gatewayclasses", "gateways", "httproutes", "grpcroutes"):
            machine.succeed(f"k3s kubectl wait --for=condition=Established crd/{resource}.gateway.networking.k8s.io --timeout=120s")
        machine.succeed("k3s kubectl -n ${controllerNamespace} wait --for=condition=Complete job/eg-gateway-helm-certgen --timeout=120s")
        machine.succeed("k3s kubectl -n ${controllerNamespace} rollout status deployment/envoy-gateway --timeout=120s")
  '';

  gatewayObjects =
    {
      namespace ? "default",
      name ? "hydra",
      gatewayClass ? "envoy-fixture",
      replicas ? 1,
      externalTrafficPolicy ? "Local",
      listeners,
      nodePorts,
    }:
    [
      {
        apiVersion = "gateway.envoyproxy.io/v1alpha1";
        kind = "EnvoyProxy";
        metadata = {
          name = "airgap";
          namespace = controllerNamespace;
        };
        spec.provider = {
          type = "Kubernetes";
          kubernetes = {
            envoyDeployment = {
              inherit replicas;
              container.image = imageRef envoy;
              patch = {
                type = "StrategicMerge";
                value.spec.template.spec.containers =
                  map
                    (name: {
                      inherit name;
                      imagePullPolicy = "Never";
                    })
                    [
                      "envoy"
                      "shutdown-manager"
                    ];
              };
            }
            // lib.optionalAttrs (replicas > 1) {
              # Envoy Gateway gives each proxy pod the labels of its owning Gateway.
              pod.affinity.podAntiAffinity.requiredDuringSchedulingIgnoredDuringExecution = [
                {
                  topologyKey = "kubernetes.io/hostname";
                  labelSelector.matchLabels = {
                    "gateway.envoyproxy.io/owning-gateway-name" = name;
                    "gateway.envoyproxy.io/owning-gateway-namespace" = namespace;
                  };
                }
              ];
            };
            envoyService = {
              type = "NodePort";
              inherit externalTrafficPolicy;
              patch = {
                type = "StrategicMerge";
                value.spec.ports = nodePorts;
              };
            };
          };
        };
      }
      {
        apiVersion = gatewayApiVersion;
        kind = "GatewayClass";
        metadata.name = gatewayClass;
        spec = {
          controllerName = "gateway.envoyproxy.io/gatewayclass-controller";
          parametersRef = {
            group = "gateway.envoyproxy.io";
            kind = "EnvoyProxy";
            name = "airgap";
            namespace = controllerNamespace;
          };
        };
      }
      {
        apiVersion = gatewayApiVersion;
        kind = "Gateway";
        metadata = { inherit name namespace; };
        spec = {
          gatewayClassName = gatewayClass;
          inherit listeners;
        };
      }
    ];

  route =
    {
      kind,
      namespace ? "default",
      name,
      gateway ? "hydra",
      listener,
      hostnames ? [ ],
      rules,
    }:
    {
      apiVersion = gatewayApiVersion;
      inherit kind;
      metadata = { inherit name namespace; };
      spec = {
        inherit rules;
        parentRefs = [
          {
            name = gateway;
            sectionName = listener;
          }
        ];
      }
      // lib.optionalAttrs (hostnames != [ ]) { inherit hostnames; };
    };
}
