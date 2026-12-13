# Shared K3s VM topology. The test script calls start_kubernetes() before
# installing workload manifests. Every workload image is a pinned Nix input.
{
  pkgs,
  images ? [ ],
  imageRefs ? [ ],
  imageImportSeconds ? 180,
  nodePorts ? [ ],
  servers ? [
    "kube1"
    "kube2"
    "kube3"
  ],
  agents ? [ ],
}:
let
  inherit (pkgs) lib;
  seed = builtins.head servers;
  nodeNames = servers ++ agents;
  # Joining is confined to the private network of the disposable test guests.
  tokenFile = pkgs.writeText "hydra-k3s-fixture-token" "hydra-k3s-fixture-shared-join-token";
  registryConfig = (pkgs.formats.json { }).generate "hydra-k3s-offline-registries.json" {
    mirrors."*".endpoint = [ "http://127.0.0.1:9" ];
  };
  dnsPatch = builtins.toJSON {
    spec = {
      replicas = lib.min 2 (builtins.length nodeNames);
      template.spec.affinity.podAntiAffinity.requiredDuringSchedulingIgnoredDuringExecution = [
        {
          labelSelector.matchLabels.k8s-app = "kube-dns";
          topologyKey = "kubernetes.io/hostname";
        }
      ];
    };
  };
  node =
    name:
    { config, ... }:
    let
      isServer = builtins.elem name servers;
    in
    {
      virtualisation = {
        memorySize = 4096;
        cores = 2;
        diskSize = 8192;
      };
      networking = {
        firewall = {
          allowedTCPPorts = [
            6443
            10250
          ]
          ++ lib.optionals isServer [
            2379
            2380
          ]
          ++ nodePorts;
          allowedUDPPorts = [ 8472 ];
          trustedInterfaces = [
            "cni0"
            "flannel.1"
          ];
        };
      };
      environment.etc."rancher/k3s/registries.yaml".source = registryConfig;
      services.k3s = {
        inherit tokenFile;
        enable = true;
        role = if isServer then "server" else "agent";
        clusterInit = name == seed;
        serverAddr = lib.optionalString (name != seed) "https://${seed}:6443";
        nodeIP = config.networking.primaryIPAddress;
        extraFlags = [
          "--flannel-iface=eth1"
          "--disable-default-registry-endpoint"
        ];
        disable = lib.optionals isServer [
          "metrics-server"
          "servicelb"
          "traefik"
        ];
        images = [ config.services.k3s.package.airgap-images ] ++ images;
      };
    };
in
assert servers != [ ];
{
  inherit nodeNames;
  nodes = lib.genAttrs nodeNames node;

  setup = ''
    from datetime import timedelta
    from shlex import quote

    def wait_for_images(name, member):
        # K3s can report its unit active before it unpacks the offline
        # archives. Require a single complete local inventory in any order.
        def imported(last):
            status, output = member.execute("k3s ctr images list --quiet", timeout=timedelta(seconds=30))
            present = set(output.splitlines())
            missing = [image for image in ${builtins.toJSON imageRefs} if image not in present]
            if not any(image.startswith("docker.io/rancher/mirrored-pause:") for image in present):
                missing.append("docker.io/rancher/mirrored-pause")
            if last and (status or missing):
                raise AssertionError(f"{name}: ctr status {status}, missing images {missing}, inventory {output}")
            return status == 0 and not missing

        with subtest(f"Import offline images on {name}"):
            retry(imported, timeout=timedelta(seconds=${toString imageImportSeconds}))

    def start_kubernetes(*, parallel=False):
        if parallel:
            start_all()
        startup = timedelta(seconds=180)
        seed_api = ${seed}
        for name, member in [
            ${lib.concatMapStringsSep ", " (name: "(${builtins.toJSON name}, ${name})") nodeNames}
        ]:
            if not parallel:
                member.start()
            member.wait_for_unit("k3s.service", timeout=startup)
            wait_for_images(name, member)
            seed_api.wait_until_succeeds(
                f"k3s kubectl wait --for=condition=Ready node/{name} --timeout=5s", timeout=startup
            )
        seed_api.wait_until_succeeds("k3s kubectl -n kube-system get deploy/coredns", timeout=startup)
        dns_patch = ${builtins.toJSON dnsPatch}
        seed_api.succeed(f"k3s kubectl -n kube-system patch deploy/coredns --type=merge --patch {quote(dns_patch)}")
        seed_api.succeed("k3s kubectl -n kube-system rollout status deploy/coredns --timeout=180s")
        seed_api.succeed("k3s kubectl -n kube-system rollout status deploy/local-path-provisioner --timeout=180s")
        seed_api.succeed("k3s kubectl create namespace hydra")
        seed_api.wait_until_succeeds("k3s kubectl -n hydra get serviceaccount default", timeout=startup)
  '';
}
