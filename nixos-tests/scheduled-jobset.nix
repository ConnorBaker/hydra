# Exercise the scheduled gateway with a remote evaluator. The named queue has
# one SQLite writer domain. In the competition test, the planner and two
# authority services share the controller with the gateway and scheduler.
{
  system,
  nixpkgs,
  leanPrograms,
  web,
  evaluator,
  worker,
  iets,
  releaseJob ? false,
  sharedSlot ? false,
  competition ? false,
  example ? null,
  repair ? false,
  paired ? false,
  highs ? false,
  producerRecovery ? false,
  compareWake ? false,
  compareDelivery ? false,
  live ? false,
  nix-eval-jobs ? null,
  niks3 ? null,
}:

assert !releaseJob || !(paired || competition || repair || sharedSlot || example != null);
assert !(repair && sharedSlot);
assert example == null || !(competition || paired || repair || sharedSlot);
assert !competition || !(paired || repair || sharedSlot);
assert niks3 == null || (paired && !live);
assert !producerRecovery || (paired && !sharedSlot && !live && !highs && niks3 == null);
assert !highs || (paired && !sharedSlot && !live && niks3 == null);
assert !live || releaseJob || (paired && !sharedSlot);
assert !compareDelivery || niks3 != null;
assert !compareWake || (live && paired);
assert !paired || (nix-eval-jobs != null && !repair);
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  scheduler = pkgs.callPackage leanPrograms.hydra-scheduler.wrap { };
  twoHosts = example != null;
  state = "/var/lib/hydra-scheduled";
  exampleUsers = lib.optionalAttrs twoHosts { demo.isNormalUser = true; };
  # Some listeners start after the guests have opened outbound connections.
  # Keep their ports outside the guests' ephemeral range.
  evaluatorPort = 18060;
  authorityPort = 18075; # Competition uses this port and the next one.
  receiverPort = 18077;
  plannerPort = 18078;
  siblingPort = 18079;
  channel = import ../deploy/delivery-channel/package.nix { inherit pkgs; };
  channelPort = 18081;
  storePort = 18082;
  cachePort = 18080;
  extraFeatures = lib.optional paired "ca-derivations";
  builder = import ./kubernetes/managed-builder.nix {
    inherit pkgs worker;
    port = 18070;
  };
  pin = (import ./nixpkgs-release-inputs.nix { inherit pkgs; }).earlier;
  releasePin = lib.optionalAttrs releaseJob {
    inherit (pin) rev shortRev;
    source = toString pin.source;
  };
  # Keep the selected release derivation unchanged. The live projection
  # orders an unselected package family after hello instead of using a FIFO.
  releaseJobs = pkgs.writeText "scheduled-release.nix" ''
    let
      jobs = import ${pin.source}/pkgs/top-level/release.nix {
        system = "${system}";
        supportedSystems = [ "${system}" ];
        nixpkgs = {
          outPath = builtins.storePath "${pin.source}";
          rev = "${pin.rev}";
          revision = "${pin.rev}";
          shortRev = "${pin.shortRev}";
          revCount = 1;
        };
      };
    in {
      hello.${system} = jobs.hello.${system};
      ${
        if live then
          "unselected = jobs.haskellPackages;"
        else
          ''hello.zzWaitForVerification = assert import ${state}/release.nix == "release"; { };''
      }
    }
  '';
  jobs = pkgs.writeText "scheduled-jobs.nix" ''
    let input = builtins.toFile "hydra-scheduled-input" "from the evaluator\n";
    in {
      ci.job = derivation {
        name = "hydra-scheduled-artifact";
        system = "${system}";
        builder = builtins.storePath "${pkgs.bash}" + "/bin/bash";
        inherit input;
        allowSubstitutes = false;
        args = [ "-c" "IFS= read -r value < \"$input\"; printf '%s\\n' \"$value\" > \"$out\"" ];
      };
      ci.waitForVerification = assert import ${state}/release.nix == "release"; { };
    }
  '';
  gateDirectory = "${state}/gate";
  support = import ./scheduled-evaluator-inputs-support.nix { inherit pkgs state; };
  snapshots = import ./scheduled-evaluator-inputs.nix {
    inherit pkgs;
    gateDirectory = if live then null else gateDirectory;
    hashBatches = if live then 500 else 0;
    coldInput = true;
  };
  logProducer =
    name: executable:
    pkgs.writeShellScript "scheduled-managed-${name}" ''
      set -eu
      printf '%s %s\n' ${name} "$*" >> ${state}/producers
      ${lib.optionalString (!live) support.beforeExec}
      exec ${executable} "$@"
    '';
  logBuilder = pkgs.writeShellScript "scheduled-stock-nix" ''
    set -eu
    for argument in "$@"; do
      if test "$argument" = build; then
        printf '%s\n' "$*" >> ${state}/builds
        ${
          if niks3 == null then
            "break"
          else
            ''
              # Only the gated requests arm this capture. The worker clears PATH.
              trace=${state}/current-build
              if test -f "$trace"; then
                status=0
                ${pkgs.nix}/bin/nix --log-format internal-json "$@" 2>> "$trace" || status=$?
                ${pkgs.coreutils}/bin/cat "$trace" >&2
                ${pkgs.coreutils}/bin/mv "$trace" "$trace.done"
                exit "$status"
              fi
              break
            ''
        }
      fi
    done
    exec ${pkgs.nix}/bin/nix "$@"
  '';
  directClient = import ./scheduled-headless.nix { inherit pkgs; };
  controller = {
    users.users = exampleUsers;
    imports = [
      builder.node
    ]
    ++ lib.optional (niks3 != null) (import ./scheduled-niks3.nix { inherit niks3 cachePort; });
    virtualisation.memorySize = if releaseJob then 4096 else 3072;
    # As in nixpkgs-release-journal, seed the toolchain and source only.
    virtualisation.additionalPaths = lib.optionals releaseJob [
      pkgs.stdenv
      pkgs.bashNonInteractive
      pkgs.versionCheckHook
      pkgs.hello.src
    ];
    # Preserve the controller's writable store across the charged reboot.
    virtualisation.writableStoreUseTmpfs = lib.mkIf compareWake false;
    # As on the producer, loading the unsigned image registrations again
    # would overwrite signatures on the controller's trusted shell closure.
    systemd.services.register-nix-paths.unitConfig.ConditionPathExists =
      lib.mkIf compareWake "!${state}/verified-base";
    # Keep tools needed after collection in the system closure. The
    # scheduled derivations and outputs enter the guest only at runtime.
    system.extraDependencies =
      lib.optionals (paired || live) [
        logBuilder
        pkgs.sqlite.bin
      ]
      ++ lib.optionals (niks3 != null) [
        directClient
        leanPrograms.hydra-build-ingress
        scheduler
      ]
      ++ lib.optionals compareDelivery [
        channel
        pkgs.openssl.bin
      ];
    nix.settings = {
      # Retry the first missing narinfo when the HTTP view catches up.
      narinfo-cache-negative-ttl = 0;
      experimental-features = extraFeatures;
    }
    // lib.optionalAttrs paired {
      keep-derivations = false;
      keep-outputs = false;
    };
    systemd.services.${builder.settings.unit}.serviceConfig.EnvironmentFile = "${state}/cache.env";
    networking.firewall.allowedTCPPorts =
      lib.optional paired cachePort
      ++ lib.optional (competition || twoHosts || niks3 != null) authorityPort
      ++ lib.optional competition (authorityPort + 1);
    systemd.services.scheduled-outputs = lib.mkIf (paired && niks3 == null) {
      serviceConfig.ExecStart = "${lib.getExe pkgs.python3} -m http.server --bind 0.0.0.0 --directory ${state}/outputs ${toString cachePort}";
    };
    # The fixture's timer supplies the retry policy. The packaged command
    # makes one pass over an operator-provisioned inventory and exits.
    systemd.timers.scheduled-delivery = lib.mkIf (niks3 != null) {
      wantedBy = [ "timers.target" ];
      timerConfig = {
        OnCalendar = "*-*-* *:*:0/4";
        AccuracySec = "1s";
      };
    };
    systemd.services.scheduled-delivery = lib.mkIf (niks3 != null) {
      unitConfig.ConditionPathExists = "${state}/inventory.json";
      environment = {
        NIX_REMOTE = "local";
        NIKS3_SERVER_URL = "http://127.0.0.1:${toString cachePort}";
        NIKS3_AUTH_TOKEN_FILE = "/run/scheduled-niks3/token";
      };
      serviceConfig = {
        Type = "oneshot";
        # One deliberately unauthorized order remains unresolved.
        SuccessExitStatus = "1";
        UMask = "0077";
        EnvironmentFile = "${state}/cache.env";
        ExecStart = "${lib.getExe worker} --reconcile-named ${state}/inventory.json";
        StandardOutput = "append:${state}/passes";
        StandardError = "journal";
      };
    };
    systemd.services.scheduled-highs = lib.mkIf (competition || highs) {
      serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe leanPrograms.hydra-scheduler-highs} ${pkgs.highs}/bin/highs ${pkgs.coreutils}/bin/timeout 127.0.0.1:${toString plannerPort}";
        StandardError = "append:${state}/highs.log";
      };
    };
    systemd.services.scheduled-web = {
      environment = {
        HYDRA_WEB_STATE_DIR = state;
      }
      // lib.optionalAttrs (niks3 != null) {
        PERL5OPT = "-I${pkgs.writeTextDir "ObserveJobset.pm" (builtins.readFile ../lean-tests/gateways/ObserveJobset.pm)} -MObserveJobset";
      };
      serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe web} ${state}/gateway.json 3000 8089";
      };
    };
  };
  receiver = {
    networking.firewall.allowedTCPPorts = lib.optionals (niks3 != null) [
      receiverPort
      siblingPort
    ];
    virtualisation = {
      memorySize = 1536;
      writableStore = true;
    };
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    nix.settings = {
      experimental-features = [ "nix-command" ] ++ extraFeatures;
      substitute = false;
      require-sigs = true;
      max-jobs = 0;
      substituters = lib.mkForce [ ];
      keep-derivations = false;
      keep-outputs = false;
    };
    system.extraDependencies = [
      worker
      pkgs.curl
    ];
  };
  producer = {
    users.users = exampleUsers;
    system.extraDependencies = lib.optional (competition || twoHosts) worker;
    boot.kernel.sysctl = {
      "vm.overcommit_memory" = 1;
    }
    // lib.optionalAttrs (paired && !live) { "fs.lease-break-time" = 240; };
    virtualisation = {
      memorySize = if releaseJob then 4096 else 2048;
      # The offline direct build must still find the original derivations.
      writableStoreUseTmpfs = lib.mkIf producerRecovery false;
      writableStore = true;
      additionalPaths = [ pkgs.bash ];
    };
    networking.firewall.allowedTCPPorts = [
      evaluatorPort
      cachePort
    ]
    ++ lib.optional (competition || twoHosts) builder.settings.port;
    nix.package = pkgs.nix;
    nix.distributedBuilds = false;
    # The detached Iets capture also needs the producer's local trust policy.
    nix.extraOptions = "!include ${state}/store-trust.conf";
    nix.settings = {
      experimental-features = [ "nix-command" ] ++ extraFeatures;
      substitute = false;
      sandbox = true;
    };
    # Register the VM image only on first boot. Reimporting its unsigned
    # base paths could overwrite the signatures installed by setup_cache.
    systemd.services.register-nix-paths.unitConfig.ConditionPathExists =
      lib.mkIf producerRecovery "!${state}/store-trust.conf";
    # Keep the capture and signed cache access evidence from the first boot.
    services.journald.settings.Journal.Storage = lib.mkIf producerRecovery "persistent";
    systemd.services.scheduled-evaluator = {
      environment.IETS_CACHE = "false";
      serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe evaluator} ${state}/evaluator.json 0.0.0.0:${toString evaluatorPort}";
      };
    };
    systemd.services.scheduled-cache.serviceConfig = {
      Type = "exec";
      ExecStart = "${lib.getExe pkgs.python3} -m http.server --bind 0.0.0.0 --directory ${state}/served-cache ${toString cachePort}";
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name =
    "hydra-scheduled-jobset"
    + lib.optionalString releaseJob "-release"
    + lib.optionalString twoHosts "-two-hosts"
    + lib.optionalString competition "-competition"
    + lib.optionalString repair "-repair"
    + lib.optionalString paired "-comparison"
    + lib.optionalString highs "-highs"
    + lib.optionalString producerRecovery "-producer-recovery"
    + lib.optionalString (niks3 != null) "-niks3"
    + lib.optionalString (live && !compareWake) "-live"
    + lib.optionalString compareDelivery "-delivery"
    + lib.optionalString compareWake "-wake"
    + lib.optionalString sharedSlot "-shared-slot";
  nodes = {
    inherit controller producer;
  }
  // lib.optionalAttrs compareDelivery {
    directreceiver = {
      imports = [ receiver ];
      networking.firewall.allowedTCPPorts = [
        channelPort
        storePort
      ];
      system.extraDependencies = [
        channel
        pkgs.openssl.bin
      ];
    };
  }
  // lib.optionalAttrs competition { alternateproducer = producer; }
  // lib.optionalAttrs paired {
    inherit receiver;
    alternatereceiver = receiver;
    alternatecontroller = controller;
    alternateproducer = producer;
    inputcache = support.inputCache snapshots;
    # After staging the last input, reuse the replica as a cold remote
    # worker. Only this guest can write the test derivation's start counter.
    inputreplica =
      { nodes, ... }:
      {
        imports = [ (support.inputCache { }) ];
      }
      // lib.optionalAttrs (niks3 != null) {
        virtualisation.memorySize = 2048;
        environment.systemPackages = [ nodes.alternatecontroller.services.niks3.package ];
        system.extraDependencies = [
          worker
          logBuilder
          pkgs.bash
        ];
        networking.firewall.allowedTCPPorts = [ builder.settings.port ];
        nix.distributedBuilds = false;
        nix.settings = {
          sandbox = true;
          extra-sandbox-paths = [ "/headless=/run/headless" ];
          require-sigs = true;
          substitute = false;
        };
      };
  };
  testScript =
    { nodes, ... }:
    let
      tools = {
        inherit
          state
          system
          evaluatorPort
          cachePort
          ;
        producer = nodes.producer.networking.primaryIPAddress;
        controller = nodes.controller.networking.primaryIPAddress;
        jobs = toString (if releaseJob then releaseJobs else jobs);
        bash = toString pkgs.bash;
        evaluator = lib.getExe evaluator;
        gateway = pkgs.lib.getExe leanPrograms.hydra-web-gateway;
        scheduler = pkgs.lib.getExe scheduler;
        curl = lib.getExe pkgs.curl;
        sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
        iets = lib.getExe iets;
      }
      // lib.optionalAttrs releaseJob { workerStdenv = toString pkgs.stdenv; }
      // lib.optionalAttrs (!paired && !twoHosts && !competition) {
        liveBuilder = if live then toString logBuilder else "";
      }
      // lib.optionalAttrs (competition || twoHosts) {
        inherit authorityPort;
        worker = lib.getExe worker;
      }
      // lib.optionalAttrs twoHosts {
        state = "/home/demo/two-host-state";
        init = lib.getExe example.init;
        launcher = lib.getExe example.launcher;
        workerPort = builder.settings.port;
      }
      // lib.optionalAttrs competition {
        inherit plannerPort;
        alternateProducer = nodes.alternateproducer.networking.primaryIPAddress;
      }
      // lib.optionalAttrs compareDelivery {
        inherit channelPort storePort;
        channel = lib.getExe channel;
        openssl = "${pkgs.openssl.bin}/bin/openssl";
        directReceiver = nodes.directreceiver.networking.primaryIPAddress;
      }
      // lib.optionalAttrs paired {
        inherit
          authorityPort
          gateDirectory
          receiverPort
          siblingPort
          plannerPort
          ;
        executor = nodes.inputreplica.networking.primaryIPAddress;
        receiver = nodes.receiver.networking.primaryIPAddress;
        alternateReceiver = nodes.alternatereceiver.networking.primaryIPAddress;
        ingress = if niks3 == null then "" else lib.getExe leanPrograms.hydra-build-ingress;
        directClient = if niks3 == null then "" else toString directClient;
        outputCache = if niks3 == null then "file" else "niks3";
        python = "${pkgs.python3}/bin/python3";
        gateScript = "${./lease-gate.py}";
        alternate = toString (logProducer "nix-eval-jobs" "${nix-eval-jobs}/bin/nix-eval-jobs");
        iets = toString (logProducer "iets" (lib.getExe iets));
        buildNix = toString logBuilder;
        worker = lib.getExe worker;
        alternateController = nodes.alternatecontroller.networking.primaryIPAddress;
        alternateProducer = nodes.alternateproducer.networking.primaryIPAddress;
      };
      toolTypes = lib.mapAttrsToList (
        key: value: "${key}: ${if builtins.isInt value then "int" else "str"}"
      ) tools;
    in
    lib.concatStringsSep "\n\n" (
      [
        (builtins.readFile ./kubernetes/managed-builder.py)
        ''
          from typing import TypedDict

          class ScheduledTools(TypedDict):
              ${lib.concatStringsSep "\n    " toolTypes}

          shared_slot = ${if sharedSlot then "True" else "False"}
          repair = ${if repair then "True" else "False"}
          tools: ScheduledTools = ${builtins.toJSON tools}
          builder = ${builtins.toJSON builder.settings}
        ''
        (builtins.readFile ./scheduled-cache.py)
        (builtins.readFile ./scheduled-jobset-common.py)
      ]
      ++ lib.optional (competition || twoHosts) (builtins.readFile ./scheduled-jobset-submit.py)
      ++ (
        if twoHosts then
          [ (builtins.readFile ./scheduled-jobset-two-hosts.py) ]
        else if competition then
          [ (builtins.readFile ./scheduled-jobset-competition.py) ]
        else if paired then
          [
            (builtins.readFile ./scheduled-evaluator-stage.py)
            (builtins.readFile ./scheduled-paired-input.py)
            ''
              producer_recovery = ${if producerRecovery then "True" else "False"}
              compare_planners = ${if highs then "True" else "False"}
              compare_wake = ${if compareWake then "True" else "False"}
              live = ${if live then "True" else "False"}
              staging = PairedInput(inputcache, inputreplica)
              snapshots = staging.snapshots
            ''
            (builtins.readFile ./scheduled-paired-gate.py)
            (builtins.readFile ./scheduled-paired-replay.py)
            (builtins.readFile ./scheduled-paired-output.py)
            (builtins.readFile ./scheduled-paired-browser.py)
            (builtins.readFile ./scheduled-paired-delivery.py)
            (builtins.readFile ./scheduled-paired-retention.py)
            (builtins.readFile ./scheduled-headless.py)
            (builtins.readFile ./scheduled-live-drivers.py)
            (builtins.readFile ./scheduled-paired-live.py)
            (if compareDelivery then builtins.readFile ./scheduled-paired-direct.py else "direct_trial = None")
            (builtins.readFile ./scheduled-jobset-comparison.py)
          ]
        else
          [
            ''
              release_pin: dict[str, str] = ${builtins.toJSON releasePin}
            ''
            (builtins.readFile ./scheduled-jobset-setup.py)
          ]
          ++ (
            if live then
              [
                (builtins.readFile ./scheduled-live-drivers.py)
                (builtins.readFile ./scheduled-release-live.py)
              ]
            else
              [ (builtins.readFile ./scheduled-jobset.py) ]
          )
      )
    );
}
