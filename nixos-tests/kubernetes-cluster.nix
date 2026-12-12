{
  system,
  nixpkgs,
}:
let
  pkgs = nixpkgs.legacyPackages.${system};
  name = "hydra-kubernetes-cluster";
  image = pkgs.dockerTools.buildLayeredImage {
    name = "hydra-kubernetes-cluster-probe";
    tag = "fixture";
    contents = [ pkgs.busybox ];
  };
  imageRef = "${image.imageName}:${image.imageTag}";
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    images = [ image ];
    imageRefs = [ "docker.io/library/${imageRef}" ];
  };
  pods = cluster.nodeNames;
  workload = (pkgs.formats.json { }).generate "hydra-kubernetes-cluster-probe.json" {
    apiVersion = "v1";
    kind = "List";
    items =
      (map (node: {
        apiVersion = "v1";
        kind = "Pod";
        metadata = {
          name = "probe-${node}";
          namespace = "hydra";
          labels.node = node;
        };
        spec = {
          nodeSelector."kubernetes.io/hostname" = node;
          automountServiceAccountToken = false;
          containers = [
            {
              name = "probe";
              image = imageRef;
              imagePullPolicy = "Never";
              command = [
                "/bin/sh"
                "-euc"
                ''
                  mkdir -p /probe
                  printf '%s' ${node} >/probe/node
                  exec httpd -f -p 8080 -h /probe
                ''
              ];
              readinessProbe.tcpSocket.port = 8080;
            }
          ];
        };
      }) pods)
      ++ [
        {
          apiVersion = "v1";
          kind = "Service";
          metadata = {
            name = "probe-kube3";
            namespace = "hydra";
          };
          spec = {
            selector.node = "kube3";
            ports = [
              {
                port = 8080;
                targetPort = 8080;
              }
            ];
          };
        }
      ];
  };
  check = "k3s kubectl -n hydra";
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;
  inherit (cluster) nodes;

  testScript = cluster.setup + ''
    start_kubernetes()
    kubectl = "${check}"
    kube1.succeed("k3s kubectl apply -f ${workload}")
    kube1.succeed(f"{kubectl} wait --for=condition=Ready pod --all --timeout=120s")
    for node in ${builtins.toJSON pods}:
        actual = kube1.succeed(f"{kubectl} get pod probe-{node} -o=jsonpath='{{.spec.nodeName}}'")
        assert actual == node, actual

    url = "http://probe-kube3.hydra.svc.cluster.local:8080/node"
    cross_node_request = f'test "$({kubectl} exec probe-kube2 -- wget -T 3 -qO- {url})" = kube3'
    kube1.wait_until_succeeds(cross_node_request)

    kube2.succeed(f"{kubectl} create configmap quorum-before-loss --from-literal=receipt=retained")
    kube1.crash()
    timeout = timedelta(seconds=90)
    kube2.wait_until_succeeds(
        f'{kubectl} get configmap quorum-before-loss -o=jsonpath=\'{{.data.receipt}}\' | grep -Fx retained',
        timeout=timeout,
    )
    kube2.succeed(f"{kubectl} create configmap quorum-after-loss --from-literal=receipt=committed")
    assert kube3.succeed(
        f"{kubectl} get configmap quorum-after-loss -o=jsonpath='{{.data.receipt}}'"
    ) == "committed"
    kube2.wait_until_succeeds(cross_node_request, timeout=timeout)
  '';
}
