# Each provider gets its own writable store. Within a guest evaluation and
# realization share it, so neither direct producer needs a cache publisher.
{
  system,
  nixpkgs,
  leanPrograms,
  web,
  evaluator,
  worker,
  iets,
  nix-eval-jobs,
  overlap ? false,
  live ? false,
  physical ? null,
}:

assert !(overlap && live);
assert
  physical == null
  || (
    live
    && builtins.elem physical [
      "independent"
      "shared"
    ]
  );
let
  pkgs = nixpkgs.legacyPackages.${system};
  inherit (pkgs) lib;
  builder = import ./kubernetes/managed-builder.nix { inherit pkgs worker; };
  state = "/var/lib/hydra-comparison";
  support = import ./scheduled-evaluator-inputs-support.nix { inherit pkgs state; };
  gateDirectory = "${state}/gate";
  base = import ./scheduled-evaluator-inputs.nix {
    inherit pkgs;
    gateDirectory = if overlap then gateDirectory else null;
  };
  # Exercise four additional pages of unselected jobs. Dispatch is free
  # to race the rest of the stream, regardless of enumeration order.
  page = 32;
  extra = if live then 4 * page else 0;
  liveInputs =
    if live then
      builtins.mapAttrs (
        rev: input:
        pkgs.writeText "scheduled-live-${rev}.nix" ''
          let
            jobs = import ${input};
            variant = i: let name = "variant-" + toString i; in {
              inherit name;
              value = derivation (jobs.early.job.drvAttrs // { inherit name; });
            };
          in jobs // builtins.listToAttrs (builtins.genList variant ${toString extra})
        ''
      ) base
    else
      base;
  snapshots =
    if physical == null then
      liveInputs
    else
      builtins.mapAttrs (
        rev: input:
        pkgs.writeText "scheduled-physical-${rev}.nix" ''
          let
            jobs = import ${input};
            # Across 128 unselected jobs, force eight million hash iterations.
            rounds = builtins.genList (i: i) 625;
            batch = seed: _: builtins.foldl' (s: _: builtins.hashString "sha256" s) seed rounds;
            digest = name: builtins.foldl' batch name (builtins.genList (i: i) 100);
            selected = jobs."early.job".drvAttrs;
          in builtins.mapAttrs (name: job:
            if name == "early.job" then derivation (selected // {
              args = [ "-e" "-c" (
                "read -r now rest < /proc/uptime; echo hydra-start $dev $now >&2; "
                + builtins.elemAt selected.args 2
              ) ];
            })
            else if builtins.match "variant-[0-9]+" name != null then
              derivation (job.drvAttrs // { work = digest name; })
            else job
          ) jobs
        ''
      ) liveInputs;
  # Linux reports boot time to centiseconds. Keep these hooks in the
  # guest, immediately adjacent to the commands they observe.
  stamp =
    event:
    ''read -r boot < /proc/sys/kernel/random/boot_id && read -r now _ < /proc/uptime && printf '%s %s %s\n' "$boot" "$now" "${event}" >> ${state}/times'';
  logProducer =
    name: executable:
    pkgs.writeShellScript "scheduled-${name}" ''
      set -eu
      printf '%s %s\n' ${name} "$*" >> ${state}/producers
      ${lib.optionalString (!overlap) ''
        ${stamp "wrapper $*"}
        ${lib.optionalString (!live) support.beforeExec}
        ${stamp "evaluator $*"}
      ''}
      exec ${executable} "$@"
    '';
  timedNix = pkgs.writeShellScript "scheduled-timed-nix" ''
    set -eu
    for arg in "$@"; do
      if test "$arg" = build; then
        ${stamp "build $*"}
        break
      fi
    done
    exec ${builder.settings.nix} "$@"
  '';
  tools = {
    inherit state system;
    overlap = if overlap then "yes" else "no";
    capacity = if physical == null then "" else physical;
    variants = toString extra;
    reportPage = toString page;
    iets = toString (logProducer "iets" (lib.getExe iets));
    alternate = toString (logProducer "nix-eval-jobs" "${nix-eval-jobs}/bin/nix-eval-jobs");
    sqlite = "${pkgs.sqlite.bin}/bin/sqlite3";
    curl = lib.getExe pkgs.curl;
    scheduler = pkgs.lib.getExe leanPrograms.hydra-scheduler;
    python = "${pkgs.python3}/bin/python3";
  }
  // lib.optionalAttrs overlap {
    inherit gateDirectory;
    gateScript = "${./lease-gate.py}";
  }
  // lib.optionalAttrs (!overlap) {
    timedNix = toString timedNix;
    submit = stamp "submit";
    intent = stamp "intent";
    joined = stamp "joined";
    lean = pkgs.lib.getExe leanPrograms.hydra-lean;
    stage = "${./scheduled-evaluator-stage.lean}";
  };
  node = {
    imports = [ builder.node ];
    # Iets reserves a virtual arena larger than the guest RAM.
    boot.kernel.sysctl = {
      "vm.overcommit_memory" = 1;
    }
    // lib.optionalAttrs overlap {
      # Allow the helper's 180s deadline to expire before the kernel breaks a lease.
      "fs.lease-break-time" = 240;
    };
    virtualisation.memorySize = 3072;
    systemd.services.comparison-evaluator = {
      environment = {
        IETS_CACHE = "false";
        IETS_NIX_FALLBACK = "never";
      };
      serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe evaluator} ${state}/evaluator.json 127.0.0.1:50060";
      };
    };
    systemd.services.comparison-web = {
      environment.HYDRA_WEB_STATE_DIR = state;
      serviceConfig = {
        Type = "exec";
        ExecStart = "${lib.getExe web} ${state}/gateway.json 3000 8089";
      };
    };
  };
in
(import (nixpkgs + "/nixos/lib/testing-python.nix") { inherit system; }).simpleTest {
  name =
    "hydra-scheduled-evaluator-comparison"
    + lib.optionalString overlap "-overlap"
    + lib.optionalString (live && physical == null) "-live"
    + lib.optionalString (physical != null) "-physical"
    + lib.optionalString (physical == "shared") "-shared";
  nodes = {
    primary = node;
    alternate = node;
  }
  // lib.optionalAttrs (!overlap && !live) {
    inputcache = support.inputCache snapshots;
  };
  testScript =
    builtins.readFile ./kubernetes/managed-builder.py
    + ''
      tools = ${builtins.toJSON tools}
      builder = ${builtins.toJSON builder.settings}
      start_all()
    ''
    + builtins.readFile ./scheduled-evaluator-stage.py
    + (
      if overlap || live then
        ''
          staging = None
          snapshots = ${builtins.toJSON (builtins.mapAttrs (_: toString) snapshots)}
        ''
      else
        ''
          staging = standalone_inputs(inputcache, (primary, alternate), tools["lean"], tools["stage"])
          snapshots = staging.snapshots
        ''
    )
    + builtins.readFile ./scheduled-evaluator-comparison.py;
}
