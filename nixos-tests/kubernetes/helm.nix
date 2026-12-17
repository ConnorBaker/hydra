# The web release needs the ClusterIPs assigned to the backend Services.
{
  pkgs,
  builders,
  evaluator ? null,
}:
let
  backend = {
    inherit builders;
  }
  // pkgs.lib.optionalAttrs (evaluator != null) { inherit evaluator; };
in
''

  def install_hydra(kube, release, values, timeout, expected, *, namespace="hydra"):
      helm = [
          "${pkgs.kubernetes-helm}/bin/helm", "--kubeconfig", "/etc/rancher/k3s/k3s.yaml",
          "--namespace", namespace,
      ]
      # The scenario separately checks application readiness and actual routing.
      kube.succeed(
          shlex.join(["printf", "%s", json.dumps(values)]) + " | " +
          shlex.join([*helm, "install", release, "${import ../helm/fixture.nix}", "--values", "-"]),
          timeout=timeout,
      )
      status = json.loads(kube.succeed(
          shlex.join([*helm, "status", release, "--output", "json"]), timeout=timeout,
      ))
      assert status["name"] == release and status["namespace"] == namespace
      assert status["info"]["status"] == "deployed", status["info"]

      live = json.loads(kube.succeed(shlex.join([
          "k3s", "kubectl", "-n", namespace, "get", *expected, "-o", "json",
      ]), timeout=timeout))
      # kubectl emits the resource directly for a single named object.
      items = [live] if len(expected) == 1 else live["items"]
      assert len(items) == len(expected), expected
      for item in items:
          meta = item["metadata"]
          assert meta["annotations"]["meta.helm.sh/release-name"] == release, meta["name"]
          assert meta["annotations"]["meta.helm.sh/release-namespace"] == namespace, meta["name"]
          assert meta["labels"]["app.kubernetes.io/managed-by"] == "Helm", meta["name"]
      print("Verified deployed Helm release", release, expected, flush=True)


  def install_backend(kube, timeout, *, peer=None):
      values = json.loads(${builtins.toJSON (builtins.toJSON backend)})
      expected = []
      for builder in values["builders"]:
          name = builder["name"]
          expected.extend([f"service/{name}", f"endpointslice.discovery.k8s.io/{name}-host"])
      if "evaluator" in values:
          expected.extend(["deployment/hydra-evaluator", "service/hydra-evaluator"])
      install_hydra(kube, "hydra-backend", values, timeout, expected)
      if peer is not None:
          # The evaluator Service and Deployment names are fixed within a namespace.
          kube.succeed("k3s kubectl create namespace hydra-peer", timeout=timeout)
          install_hydra(kube, "hydra-peer", {"evaluator": values["evaluator"] | {"hostname": peer}},
                        timeout, ["deployment/hydra-evaluator", "service/hydra-evaluator"], namespace="hydra-peer")

''
