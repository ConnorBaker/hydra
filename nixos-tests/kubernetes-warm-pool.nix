{
  system,
  nixpkgs,
  leanPrograms,
  worker,
  image,
  allCold ? false,
  pressure ? false,
  directory ? false,
  staleDownscale ? false,
  terminatingPod ? false,
  withdrawal ? false,
  writerLoss ? false,
  queueReboot ? false,
  queueRelocation ? false,
  jobset ? null,
  transfer ? false,
  locality ? transfer,
}:

assert !withdrawal || (directory && !terminatingPod && !staleDownscale);
assert !terminatingPod || (directory && !staleDownscale);
assert !staleDownscale || directory;
assert !directory || (!pressure && jobset == null);
assert !pressure || jobset == null;
assert !allCold || (!pressure && !directory && jobset == null);
assert !transfer || jobset != null;
assert !locality || transfer;
assert !queueRelocation || !queueReboot;
assert !(queueRelocation || queueReboot) || (jobset != null && !transfer && !writerLoss);
assert !writerLoss || (jobset != null && !transfer);

let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  browser = jobset != null;
  # Worker hosts also originate K3s connections before the evaluators start.
  workerEvaluators = browser && !transfer;
  evaluatorPort = if workerEvaluators then 20060 else 50060;
  cachePort = 50061;
  evaluatorState = "/var/lib/hydra-evaluator";
  name =
    if transfer then
      "hydra-kubernetes-warm-transfer"
    else if queueRelocation then
      "hydra-kubernetes-warm-jobset-queue-relocation"
    else if queueReboot then
      "hydra-kubernetes-warm-jobset-queue-reboot"
    else if writerLoss then
      "hydra-kubernetes-warm-jobset-writer-loss"
    else if browser then
      "hydra-kubernetes-warm-jobset"
    else if withdrawal then
      "hydra-kubernetes-warm-directory-withdrawal"
    else if terminatingPod then
      "hydra-kubernetes-warm-directory-terminating-pod"
    else if staleDownscale then
      "hydra-kubernetes-warm-directory-stale-downscale"
    else if directory then
      "hydra-kubernetes-warm-directory"
    else if pressure then
      "hydra-kubernetes-warm-pressure"
    else if allCold then
      "hydra-kubernetes-warm-pool-all-cold"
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
  # Only the burst profile and the original co-located jobset have a
  # second, independent gate that keeps discovery open during the build.
  browserJobs =
    label: inputLabel: wait:
    let
      suffix = lib.optionalString transfer "-${label}";
      inputSuffix = lib.optionalString transfer "-${inputLabel}";
      value = if transfer then inputLabel else "the evaluator";
    in
    pkgs.writeText "${name}${suffix}-jobs.nix" ''
      let input = builtins.toFile "hydra-warm${inputSuffix}-input" "from ${value}\n";
      in {
        ci.job = derivation {
          name = "hydra-warm-${label}";
          system = "${system}";
          builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
          inherit input;
          allowSubstitutes = false;
          args = [ "-ec" '''
            IFS= read -r value < "$input"
            test "$value" = 'from ${value}'
            printf '${label}\n' >> /hydra-gates/started
            IFS= read -r release < /hydra-gates/${label}
            test "$release" = release
            printf '${label}\n' > "$out"
          ''' ];
        };
        ${lib.optionalString wait ''
          ci.waitForVerification = assert import ${evaluatorState}/release.nix == "release"; { };
        ''}
      }
    '';
  jobs =
    if browser then
      browserJobs (if transfer then "base" else "job") "base" (!transfer)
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
  # Check the actual archive without making the standalone chart checks
  # build a worker image. The K3s nodes import the same checked bytes.
  checkedImage = pkgs.runCommand "hydra-checked-worker.tar.gz" { } ''
    ${pkgs.python3}/bin/python3 ${./worker-image-bundle.py} ${image} ${pkgs.cacert}/etc/ssl/certs/ca-bundle.crt
    ln -s ${image} "$out"
  '';
  postgres = import ./kubernetes-postgres.nix {
    inherit pkgs;
    databaseHosts = [
      "kube1"
      "kube3"
      "kube4"
    ];
  };
  clusterOptions = {
    inherit pkgs;
    servers =
      lib.optional queueRelocation "kube1"
      ++ [
        "kube2"
      ]
      ++ lib.optionals writerLoss [
        "kube1"
        "kube3"
      ];
    agents =
      if queueRelocation then
        [ "kube3" ]
      else if writerLoss then
        [ "kube4" ]
      else
        [
          "kube1"
          "kube3"
        ];
    images = [ (if transfer then checkedImage else image) ] ++ lib.optionals writerLoss postgres.images;
    imageRefs = [ imageRef ] ++ lib.optionals writerLoss postgres.imageRefs;
    imageImportSeconds = if writerLoss then 360 else 180;
  };
  cluster = import ./kubernetes/cluster.nix clusterOptions;
  # Give the cold replacement the same seed and token without including
  # it in start_kubernetes(). Its root disk is independent of kube2.
  replacement = import ./kubernetes/cluster.nix (
    clusterOptions
    // {
      servers = [
        "kube1"
        "kube4"
      ];
    }
  );
  queueOwner = {
    # The independent K3s seed on kube1 keeps etcd throughout the transfer.
    services.k3s.extraFlags = [ "--disable-etcd" ];
    environment.systemPackages = [
      pkgs.e2fsprogs
      pkgs.util-linux
      pkgs.iproute2
    ];
    virtualisation.emptyDiskImages = [
      {
        size = 512;
        driveConfig.deviceExtraOpts.serial = "warm-queue";
      }
    ];
  };
  common = {
    virtualisation.diskSize = lib.mkForce 20480;
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix.extraOptions = lib.optionalString transfer "!include ${evaluatorState}/store-trust.conf";
    nix.settings = lib.mkIf transfer {
      require-sigs = true;
      substituters = lib.mkForce [ ];
      narinfo-cache-negative-ttl = 0;
    };
  };
  agent = {
    imports = [ common ];
    virtualisation = {
      memorySize = lib.mkForce (
        if writerLoss || queueRelocation then
          4096
        else if browser then
          3072
        else
          2048
      );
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
    boot.kernel.sysctl."net.ipv4.ip_local_reserved_ports" = lib.mkIf workerEvaluators (
      toString evaluatorPort
    );
    networking.firewall.allowedTCPPorts = lib.optional workerEvaluators evaluatorPort;
    systemd.services.scheduled-evaluator = lib.mkIf workerEvaluators evaluator;
  };
  evaluator = {
    environment.IETS_CACHE = "false";
    serviceConfig = {
      Type = "exec";
      ExecStart = "${lib.getExe jobset.evaluator} ${evaluatorState}/evaluator.json 0.0.0.0:${toString evaluatorPort}";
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
    systemd.services.scheduled-evaluator = lib.mkIf transfer evaluator;
    systemd.services.scheduled-cache = lib.mkIf transfer {
      serviceConfig = {
        Type = "exec";
        ExecStart = "${pkgs.python3}/bin/python3 ${./kubernetes-warm-http.py} --bind 0.0.0.0 --directory ${evaluatorState}/served-cache ${toString cachePort} --log ${evaluatorState}/http.jsonl";
      };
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
  # Keep the evaluator source paths identical across both transfer arms.
  name = name + lib.optionalString (transfer && !locality) "-reference";
  nodes = {
    # The dedicated primary daemon keeps its sandboxed builder in the
    # service cgroup observed by the collector.
    kube1.nix.settings.use-cgroups = lib.mkIf pressure false;
    kube1.networking.firewall.allowedTCPPorts = lib.optional pressure meterPort;
    kube1.imports = [
      cluster.nodes.kube1
      agent
    ];
    kube3.nix.settings.use-cgroups = lib.mkIf (terminatingPod || withdrawal) false;
    kube3.imports = [
      cluster.nodes.kube3
      agent
    ];
    kube2 = {
      imports = [
        cluster.nodes.kube2
        common
      ]
      ++ lib.optional browser controller
      ++ lib.optional queueRelocation queueOwner
      ++ lib.optionals directory [
        (import ../nixos-modules/worker-observer.nix {
          scheduler = leanPrograms.hydra-scheduler;
          user = "root";
          queue = "/run/queue.json";
          pool = "/run/pool.json";
          claimant = "20";
          intervalSeconds = 5;
        })
        # Start after the fixture has provisioned the queue and enrolled B.
        { systemd.timers.hydra-worker-observer-20.wantedBy = lib.mkForce [ ]; }
      ];
      services.postgresql = lib.mkIf directory {
        enable = true;
        ensureDatabases = [ "root" ];
        ensureUsers = [
          {
            name = "root";
            ensureDBOwnership = true;
          }
        ];
      };
      networking.firewall.allowedTCPPorts = [
        authorityPort
        (authorityPort + 1)
      ]
      ++ lib.optional transfer cachePort;
    };
  }
  // lib.optionalAttrs writerLoss {
    kube4.imports = [
      cluster.nodes.kube4
      agent
    ];
  }
  // lib.optionalAttrs queueRelocation {
    kube4 = {
      imports = [
        replacement.nodes.kube4
        controller
        common
        queueOwner
      ];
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
          allCold
          authorityPort
          imageRef
          system
          gates
          ;
        jobs = toString jobs;
        scheduler = pkgs.lib.getExe leanPrograms.hydra-scheduler;
        authority = lib.getExe worker;
        server = if queueRelocation then "192.168.1.240" else nodes.kube2.networking.primaryIPAddress;
        k3s = "${nodes.kube2.services.k3s.package}/bin/k3s";
        nixStore = "${pkgs.nix}/bin/nix-store";
        sqlite = lib.getExe pkgs.sqlite;
      }
      // lib.optionalAttrs (!browser) {
        instantiate = "${pkgs.nix}/bin/nix-instantiate";
      }
      // lib.optionalAttrs writerLoss {
        inherit (postgres) operatorManifest resources;
        nodeAddresses = lib.mapAttrs (_: node: node.networking.primaryIPAddress) nodes;
        directoryPsql = pkgs.writeShellScript "warm-directory-psql" ''
          export PGSERVICEFILE=/run/warm-pg-service.conf PGSERVICE=directory
          exec ${pkgs.postgresql}/bin/psql "$@"
        '';
      }
      // lib.optionalAttrs directory {
        psql = "${nodes.kube2.services.postgresql.package}/bin/psql";
      }
      // lib.optionalAttrs staleDownscale {
        # Delay only the old scaler's PATCH. All reads and the successor
        # go to K3s. Preserve every argument for delivery after readmission.
        delayScale = pkgs.writeShellScript "delay-warm-worker-patch" ''
          set -euo pipefail
          if [[ "$7" == patch && "$8" == deployment/hydra-worker-b ]]; then
            printf '%s\0' "$@" | ${pkgs.coreutils}/bin/base64 -w0 > /run/zero.pending
            ${pkgs.coreutils}/bin/mv /run/zero.pending /run/zero.args
            exec ${pkgs.coreutils}/bin/sleep 180
          fi
          exec ${nodes.kube2.services.k3s.package}/bin/k3s "$@"
        '';
      }
      // lib.optionalAttrs (!transfer && !pressure) {
        # Probe replacement workers through their fixed Services from kube2.
        grpcurl = lib.getExe pkgs.grpcurl;
        authorityProto = toString (
          pkgs.linkFarm "hydra-warm-authority-proto" {
            "authority.proto" =
              ../packages/compute/worker/implementations/grpc/HydraWorkerRpc/NamedAuthority/authority.proto;
            "control.proto" = ../packages/compute/worker/implementations/grpc/HydraWorkerRpc/Grpc/control.proto;
          }
        );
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
      // lib.optionalAttrs workerEvaluators {
        health = lib.getExe pkgs.grpc-health-probe;
        ss = "${pkgs.iproute2}/bin/ss";
        freshJobs = toString (browserJobs "fresh" "base" false);
      }
      // lib.optionalAttrs transfer {
        inherit cachePort locality;
        cache = "http://${nodes.kube2.networking.primaryIPAddress}:${toString cachePort}";
        burstJobs = toString (browserJobs "burst" "burst" true);
        # Same input as burst, independent derivation and realized output.
        reuseJobs = toString (browserJobs "reuse" "burst" false);
        systemdRun = "${pkgs.systemd}/bin/systemd-run";
      }
      // lib.optionalAttrs pressure {
        inherit meterPort;
        meterHost = nodes.kube1.networking.primaryIPAddress;
        collector = pkgs.lib.getExe leanPrograms.hydra-phase-collect;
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
    + (
      if transfer then
        builtins.readFile ./scheduled-cache.py + builtins.readFile ./kubernetes-warm-cache.py
      else
        "setup_cache = None\n"
    )
    + "start_kubernetes()\n"
    + (
      if writerLoss then
        postgres.python + builtins.readFile ./kubernetes-warm-postgres.py
      else
        ''
          worker_nodes = ("kube1", "kube3")
          hosts = (kube1, kube3)
          enroll_directory = lose_writer = enroll_standby = None
        ''
    )
    + ''
      queue_host = kube2
      queue_root = "/var/lib"
    ''
    + (
      if queueRelocation then
        builtins.readFile ./kubernetes-warm-queue-relocation.py
      else
        "relocate_queue = None\n"
    )
    + builtins.readFile ./kubernetes-warm-pool.py
    + (
      if browser then
        builtins.readFile ./kubernetes-warm-browser.py
        + (
          if queueReboot || queueRelocation then
            builtins.readFile ./kubernetes-warm-queue-reboot.py
          else
            "recover_queue = None\n"
        )
        + builtins.readFile (
          if transfer then ./kubernetes-warm-transfer.py else ./kubernetes-warm-jobset.py
        )
      else
        builtins.readFile ./kubernetes-warm-intents.py
        + lib.optionalString directory (
          if staleDownscale then
            builtins.readFile ./kubernetes-warm-stale-downscale.py
          else
            "DelayedDownscale = None\n"
        )
        + lib.optionalString (terminatingPod || withdrawal) (builtins.readFile ./kubernetes-warm-builder.py)
        + lib.optionalString directory (
          if terminatingPod then
            builtins.readFile ./kubernetes-warm-terminating-pod.py
          else
            "terminating = None\n"
        )
        + builtins.readFile (
          if pressure then
            ./kubernetes-warm-pressure.py
          else if directory then
            ./kubernetes-warm-directory.py
          else if allCold then
            ./kubernetes-warm-all-cold.py
          else
            ./kubernetes-warm-demand.py
        )
        + lib.optionalString directory (
          builtins.readFile (
            if withdrawal then ./kubernetes-warm-withdrawal.py else ./kubernetes-warm-directory-loss.py
          )
        )
    )
    + lib.optionalString queueRelocation ''
      assert queue_host is kube4 and not kube2.booted
    '';
}
