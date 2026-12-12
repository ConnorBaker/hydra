{ system, nixpkgs }:

let
  pkgs = nixpkgs.legacyPackages.${system};
  name = "hydra-kubernetes-pod-overhead";
  script = pkgs.writeText "${name}.py" (builtins.readFile ./kubernetes-pod-overhead.py);
  jobs = pkgs.writeText "${name}.nix" ''
    { label }: derivation {
      inherit label;
      name = "hydra-pod-probe-" + label;
      system = "${system}";
      builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
      allowSubstitutes = false;
      args = [ "-ec" "echo built-$label >&2; echo $label > \"$out\"" ];
    }
  '';
  # Both modes use the same preloaded image, with the node store mounted read-only.
  image = pkgs.dockerTools.buildLayeredImage {
    inherit name;
    tag = "fixture";
    contents = [
      pkgs.dockerTools.fakeNss
      pkgs.python3
      pkgs.nix
    ];
  };
  imageRef = "docker.io/library/${image.imageName}:${image.imageTag}";
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [ "kube1" ];
    images = [ image ];
    imageRefs = [ imageRef ];
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;
  nodes.kube1 = {
    imports = [ cluster.nodes.kube1 ];
    virtualisation = {
      writableStore = true;
      additionalPaths = [
        pkgs.python3
        pkgs.nix
        pkgs.bash
        script
        jobs
      ];
    };
    nix = {
      package = pkgs.nix;
      distributedBuilds = false;
      settings = {
        sandbox = true;
        substitute = false;
        keep-build-log = true;
      };
    };
  };

  testScript = cluster.setup + ''
    start_kubernetes()
    status, output = kube1.execute(
        "${pkgs.python3}/bin/python3 -B ${script} driver ${pkgs.nix}/bin ${jobs} ${imageRef}",
        timeout=timedelta(minutes=12),
    )
    print(output, flush=True)
    assert status == 0, status
  '';
}
