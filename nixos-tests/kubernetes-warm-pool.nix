{
  system,
  nixpkgs,
  leanRuntime,
  worker,
  image,
  pressure ? false,
  jobset ? null,
}:

assert !pressure || jobset == null;

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  browser = jobset != null;
  evaluatorPort = 50060;
  evaluatorState = "/var/lib/hydra-evaluator";
  name =
    if browser then
      "hydra-kubernetes-warm-jobset"
    else if pressure then
      "hydra-kubernetes-warm-pressure"
    else
      "hydra-kubernetes-warm-pool";
  gates = "/run/warm-builds";
  pulse = lib.optionalString pressure ''
    if test "$label" = base; then
      IFS= read -r start < /hydra-gates/pulse
      test "$start" = busy
      end=$((SECONDS + 300))
      while ! test -e /hydra-gates/stop; do
        test "$SECONDS" -lt "$end" || exit 1
      done
    fi
  '';
  # Identical on both agents. The sibling input blocks terminal evaluation
  # independently of the sandbox gate on the streamed job.
  browserJobs = pkgs.writeText "${name}-jobs.nix" ''
    let input = builtins.toFile "hydra-warm-input" "from the evaluator\n";
    in {
      ci.job = derivation {
        name = "hydra-warm-job";
        system = "${system}";
        builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
        inherit input;
        allowSubstitutes = false;
        args = [ "-ec" '''
          IFS= read -r value < "$input"
          test "$value" = 'from the evaluator'
          printf 'job\n' >> /hydra-gates/started
          IFS= read -r release < /hydra-gates/job
          test "$release" = release
          printf 'job\n' > "$out"
        ''' ];
      };
      ci.waitForVerification = assert import ${evaluatorState}/release.nix == "release"; { };
    }
  '';
  jobs =
    if browser then
      browserJobs
    else
      pkgs.writeText "${name}-jobs.nix" ''
        { label }: derivation {
          inherit label;
          name = "hydra-warm-" + label;
          system = "${system}";
          builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
          allowSubstitutes = false;
          args = [ "-ec" '''
            printf '%s\n' "$label" >> /hydra-gates/started
            ${pulse}IFS= read -r release < "/hydra-gates/$label"
            test "$release" = release
            printf '%s\n' "$label" > "$out"
          ''' ];
        }
      '';
  imageRef = "docker.io/library/${image.imageName}:${image.imageTag}";
  cluster = import ./kubernetes/cluster.nix {
    inherit pkgs;
    servers = [ "kube2" ];
    agents = [
      "kube1"
      "kube3"
    ];
    images = [ image ];
    imageRefs = [ imageRef ];
  };
  common = {
    virtualisation.diskSize = lib.mkForce 20480;
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
  };
  agent = {
    imports = [ common ];
    virtualisation = {
      memorySize = lib.mkForce (if browser then 3072 else 2048);
      writableStore = true;
      additionalPaths = [
        pkgs.bash
        pkgs.nix
      ];
    };
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = lib.optional browser "nix-command";
      sandbox = true;
      substitute = false;
      extra-sandbox-paths = [ "/hydra-gates=${gates}" ];
    };
    networking.firewall.allowedTCPPorts = lib.optional browser evaluatorPort;
    systemd.services.scheduled-evaluator = lib.mkIf browser {
      environment.IETS_CACHE = "false";
      serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe jobset.evaluator} ${evaluatorState}/evaluator.json 0.0.0.0:${toString evaluatorPort}";
      };
    };
  };
  controller = {
    virtualisation = {
      writableStore = true;
      additionalPaths = [ pkgs.bash ];
    };
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ];
      substitute = false;
      max-jobs = 0;
    };
    systemd.services.scheduled-web = {
      environment.HYDRA_WEB_STATE_DIR = "/var/lib/hydra-web";
      serviceConfig = {
        Type = "exec";
        StateDirectory = "hydra-web";
        ExecStart = "${lib.getExe jobset.web} /run/gateway.json 3000 8089";
      };
    };
  };
  authorityPort = 20071;
  meterPort = 20075;
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  inherit name;
  nodes = {
    # The dedicated primary daemon keeps its sandboxed builder in the
    # service cgroup observed by the collector.
    kube1.nix.settings.use-cgroups = lib.mkIf pressure false;
    kube1.networking.firewall.allowedTCPPorts = lib.optional pressure meterPort;
    kube1.imports = [
      cluster.nodes.kube1
      agent
    ];
    kube3.imports = [
      cluster.nodes.kube3
      agent
    ];
    kube2 = {
      imports = [
        cluster.nodes.kube2
        common
      ]
      ++ lib.optional browser controller;
      networking.firewall.allowedTCPPorts = [
        authorityPort
        (authorityPort + 1)
      ];
    };
  };
  testScript =
    { nodes, ... }:
    let
      tools = {
        inherit
          authorityPort
          imageRef
          system
          gates
          ;
        jobs = toString jobs;
        scheduler = "${leanRuntime}/bin/hydra-scheduler";
        authority = lib.getExe worker;
        server = nodes.kube2.networking.primaryIPAddress;
        k3s = "${nodes.kube2.services.k3s.package}/bin/k3s";
        nixStore = "${pkgs.nix}/bin/nix-store";
        sqlite = lib.getExe pkgs.sqlite;
      }
      // lib.optionalAttrs (!browser) {
        instantiate = "${pkgs.nix}/bin/nix-instantiate";
      }
      // lib.optionalAttrs browser {
        inherit evaluatorPort;
        agentA = nodes.kube1.networking.primaryIPAddress;
        agentB = nodes.kube3.networking.primaryIPAddress;
        origin = "http://127.0.0.1:3000";
        bash = toString pkgs.bash;
        nix = "${pkgs.nix}/bin/nix";
        curl = lib.getExe pkgs.curl;
        iets = lib.getExe jobset.iets;
        evaluator = lib.getExe jobset.evaluator;
      }
      // lib.optionalAttrs pressure {
        inherit meterPort;
        meterHost = nodes.kube1.networking.primaryIPAddress;
        collector = "${leanRuntime}/bin/hydra-phase-collect";
        systemctl = "${pkgs.systemd}/bin/systemctl";
      };
    in
    cluster.setup
    + ''
      import json
      import shlex

      tools = json.loads(${builtins.toJSON (builtins.toJSON tools)})
    ''
    + import ./kubernetes/helm.nix {
      inherit pkgs;
      builders = [ ];
    }
    + builtins.readFile ./kubernetes-warm-pool.py
    + (
      if browser then
        builtins.readFile ./kubernetes-warm-jobset.py
      else
        builtins.readFile ./kubernetes-warm-intents.py
        + builtins.readFile (
          if pressure then ./kubernetes-warm-pressure.py else ./kubernetes-warm-demand.py
        )
    );
}
