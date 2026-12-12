{
  pkgs,
  evaluator,
  namespace ? "hydra",
  hostname ? "kube2",
}:

let
  inherit (pkgs) lib;
  name = "hydra-evaluator";
  state = "/var/lib/hydra-kubernetes-evaluator";
  transferState = "/var/lib/hydra-kubernetes-input-cache";
  gate = "${state}/first.nix";
  secondaryGate = "${state}/second.nix";
  journal = "${state}/reports.sqlite";
  port = 50060;
  cachePort = 50054;
  nix = "${pkgs.nix}/bin/nix";
  nixStore = "${pkgs.nix}/bin/nix-store";
  source = pkgs.writeText "hydra-kubernetes-jobs.nix" ''
    { releaseGate }:
    let
      job = label: contents:
        derivation {
          name = "hydra-kubernetes-''${label}";
          system = "${pkgs.stdenv.hostPlatform.system}";
          builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
          input = builtins.toFile "hydra-kubernetes-''${label}-input" contents;
          allowSubstitutes = false;
          args = [ "-c" "IFS= read -r value < \"$input\"; printf '%s\\n' \"$value\" > \"$out\"" ];
        };
    in {
      ci.first = job "first" "first Kubernetes Hydra artifact\n";
      ci.second = job "second" "second Kubernetes Hydra artifact\n";
      ci.zzBlocked = assert import releaseGate; job "tail" "released Kubernetes Hydra evaluation\n";
    }
  '';
  arguments = releaseGate: [
    "--impure"
    "--workers"
    "1"
    "--force-recurse"
    "--eval-store"
    "daemon"
    "--argstr"
    "releaseGate"
    releaseGate
  ];
  evaluationArgs = arguments gate;
  profile = {
    key = "kube-early";
    source = toString source;
    inherit evaluationArgs;
  };
  secondaryProfile = {
    key = "kube-second";
    source = toString source;
    evaluationArgs = arguments secondaryGate;
  };
  config = pkgs.writeText "hydra-kubernetes-evaluator.json" (
    builtins.toJSON {
      inherit journal;
      profiles = [
        profile
        secondaryProfile
      ];
    }
  );
  evaluatorFiles = pkgs.runCommand "hydra-kubernetes-evaluator-files" { } ''
    mkdir -p "$out/etc/hydra"
    ln -s ${config} "$out/etc/hydra/evaluator.json"
  '';
  image = pkgs.dockerTools.buildLayeredImage {
    name = "hydra-kubernetes-evaluator";
    tag = "fixture";
    contents = [
      evaluator
      evaluatorFiles
    ];
  };
  imageRef = "docker.io/library/${image.imageName}:${image.imageTag}";
  labels.app = name;
  volume = name: path: {
    inherit name;
    hostPath = {
      inherit path;
      type = "Directory";
    };
  };
  mount = name: mountPath: readOnly: { inherit name mountPath readOnly; };
  container = {
    inherit name;
    image = imageRef;
    imagePullPolicy = "Never";
    command = [
      (lib.getExe evaluator)
      "/etc/hydra/evaluator.json"
      "0.0.0.0:${toString port}"
    ];
    env = [
      {
        name = "IETS_CACHE";
        value = "false";
      }
      {
        name = "TMPDIR";
        value = "${state}/tmp";
      }
    ];
    ports = [
      {
        name = "grpc";
        containerPort = port;
      }
    ];
    readinessProbe = {
      grpc = { inherit port; };
      periodSeconds = 1;
    };
    volumeMounts = [
      (mount "store" "/nix/store" true)
      (mount "daemon" "/nix/var/nix/daemon-socket" true)
      (mount "journal" state false)
    ];
  };
  workload = {
    apiVersion = "v1";
    kind = "List";
    items = [
      {
        apiVersion = "apps/v1";
        kind = "Deployment";
        metadata = { inherit name namespace; };
        spec = {
          replicas = 1;
          selector.matchLabels = labels;
          template = {
            metadata = { inherit labels; };
            spec = {
              nodeSelector."kubernetes.io/hostname" = hostname;
              automountServiceAccountToken = false;
              containers = [ container ];
              volumes = [
                (volume "store" "/nix/store")
                (volume "daemon" "/nix/var/nix/daemon-socket")
                (volume "journal" state)
              ];
            };
          };
        };
      }
      {
        apiVersion = "v1";
        kind = "Service";
        metadata = { inherit name namespace; };
        spec = {
          selector = labels;
          ports = [
            {
              name = "grpc";
              inherit port;
              targetPort = "grpc";
              appProtocol = "kubernetes.io/h2c";
            }
          ];
        };
      }
    ];
  };
in
{
  inherit
    image
    imageRef
    workload
    source
    evaluationArgs
    profile
    secondaryProfile
    port
    cachePort
    gate
    state
    ;

  # This fixture runs evaluation in the pod and delegates store registration
  # to the node's stock daemon. The mount keeps the daemon's paths readable.
  node = {
    virtualisation.writableStore = true;
    virtualisation.additionalPaths = [
      evaluator
      config
      source
      pkgs.bash
    ];
    boot.kernel.sysctl."vm.overcommit_memory" = 1;
    nix = {
      package = pkgs.nix;
      distributedBuilds = false;
      settings = {
        experimental-features = [ "nix-command" ];
        require-sigs = true;
        substitute = false;
      };
    };
    networking.firewall.allowedTCPPorts = [ cachePort ];
    systemd.services.hydra-kubernetes-input-cache.serviceConfig = {
      Type = "exec";
      ExecStart = "${lib.getExe pkgs.python3} -m http.server --bind 0.0.0.0 --directory ${transferState}/cache ${toString cachePort}";
    };
  };

  testHelpers = ''
    import json
    import shlex

    evaluator_lanes = {
        "first": ("${profile.key}", "${gate}"),
        "second": ("${secondaryProfile.key}", "${secondaryGate}"),
    }

    def prepare_evaluator(machine, timeout):
        machine.wait_for_unit("nix-daemon.socket", timeout=timeout)
        machine.succeed(shlex.join(["install", "-d", "-m", "0700", "${state}", "${state}/tmp", "${transferState}"]))
        machine.succeed(shlex.join(["mkfifo", *(fifo for _, fifo in evaluator_lanes.values())]))
        profiles = []
        for label in ("first", "second"):
            drv = machine.succeed(shlex.join([
                "${pkgs.nix}/bin/nix-instantiate", "--store", "daemon", "--argstr", "releaseGate", "${gate}",
                "${source}", "-A", f"ci.{label}",
            ]), timeout=timeout).strip()
            output = machine.succeed(shlex.join([
                "${nixStore}", "--store", "daemon", "--query", "--outputs", drv,
            ]), timeout=timeout).strip()
            machine.fail(shlex.join(["test", "-e", output]))
            profiles.append({
                "key": label, "derivationPath": drv, "outputName": "out", "outputPath": output,
                "originStore": "local", "targetStore": "local",
            })
        key = "${transferState}/signing-key"
        machine.succeed(f"umask 077; ${nix} key generate-secret --key-name hydra-kube-fixture > {key}")
        public_key = machine.succeed(f"${nix} key convert-secret-to-public < {key}").strip()
        machine.succeed(shlex.join([
            "${nix}", "copy", "--derivation", "--from", "daemon",
            "--to", f"file://${transferState}/cache?secret-key={key}", "--",
            *(profile["derivationPath"] for profile in profiles),
        ]), timeout=timeout)
        machine.succeed(f"rm {key}")
        machine.succeed("systemctl start hydra-kubernetes-input-cache.service")
        machine.wait_until_succeeds(
            "${lib.getExe pkgs.curl} --fail --silent http://127.0.0.1:${toString cachePort}/nix-cache-info",
            timeout=timeout,
        )
        return {"profiles": profiles, "publicKey": public_key}

    def release_evaluator(machine, timeout, lane="first"):
        _, fifo = evaluator_lanes[lane]
        machine.succeed(f"printf 'true\n' > {shlex.quote(fifo)}", timeout=timeout)

    def check_evaluator_journal(machine, profiles, lane="first", terminal=False):
        profile, fifo = evaluator_lanes[lane]
        statement = """
          SELECT invocation, number, hex(source) AS binding, CAST(outcome AS TEXT) AS outcome,
              (SELECT json_group_array(json(CAST(r.report AS TEXT))) FROM hydra_eval_reports r
               WHERE r.invocation = a.invocation AND r.number = a.number) AS reports
          FROM hydra_eval_attempts a
        """
        rows = json.loads(machine.succeed(shlex.join([
            "${lib.getExe pkgs.sqlite}", "-batch", "-json", "-cmd", ".timeout 5000", "${journal}", statement,
        ])))
        prefix = b"\0hydra.jobset-operation.v1"
        for row in rows:
            raw = bytes.fromhex(row["binding"])
            operation = None
            if raw.startswith(prefix):
                operation = raw[len(prefix):len(prefix) + 32].hex()
                raw = raw[len(prefix) + 32:]
            row["operation"] = operation
            row["source"] = raw.decode("utf-8")
        (attempt,) = [row for row in rows if json.loads(row["source"])["profile"] == profile]
        binding = json.loads(attempt["source"])
        assert binding["source"] == "${source}" and binding["evaluationArgs"][-3:] == ["--argstr", "releaseGate", fifo], attempt
        records = json.loads(attempt["reports"])
        reports = {tuple(row["attrPath"]): row for row in records}
        assert len(records) == len(reports), attempt
        expected = {("ci", item["key"]) for item in profiles}
        assert set(reports) == expected | ({("ci", "zzBlocked")} if terminal else set()), attempt
        for item in profiles:
            row = reports["ci", item["key"]]
            assert row["drvPath"] == item["derivationPath"] and row["outputs"]["out"] == item["outputPath"], row
        assert attempt["outcome"] == ('"completed"' if terminal else None), attempt
        return attempt
  '';
}
