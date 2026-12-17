# No passwords or journal identity in the store. A coordinator template
# is incomplete until the role binds its externally retained authority.
{
  pkgs,
  hydra,
  jobs,
  project,
  evaluator,
  worker,
  state,
  cache,
}:
let
  inherit (pkgs) lib;
  system = pkgs.stdenv.hostPlatform.system;
  iets = lib.getExe hydra.inputs.iets.packages.${system}.default;
  nix = "${pkgs.nix}/bin/nix";
  nixStore = "${pkgs.nix}/bin/nix-store";
  psql = "${pkgs.postgresql_17}/bin/psql";
  systemdRun = "${pkgs.systemd}/bin/systemd-run";
  postgres = {
    service = "writer";
    serviceFile = "/etc/hydra-managed/writer.conf";
  };
  registry = {
    inherit postgres;
    backend = "postgres";
    executable = psql;
  };
  reservations = {
    pool = "builds";
    slots = 1;
  };
  dynamicScope = {
    key = "dynamic";
    originStore = "local";
    targetStore = "local";
    systems = [ system ];
  };
  # The managed evaluator supplies --eval-store daemon.
  profile = job: {
    inherit (job) source;
    evaluationArgs = [
      "--impure"
      "--workers"
      "1"
      "--force-recurse"
    ];
  };
in
assert jobs != { } && lib.all (job: job.selections != [ ]) (lib.attrValues jobs);
{
  evaluator = {
    inherit iets psql;
    postgresJournal = postgres // {
      epoch = 0;
    };
    managedIets = {
      inherit systemdRun;
      directory = "${state}/capture";
    };
    profiles = lib.mapAttrsToList (
      key: job:
      profile job
      // {
        inherit key;
        bindingDescriptor.managedExecution = "systemd-cgroup-v2";
      }
    ) jobs;
  };
  gateway = {
    tools = {
      inherit iets nix nixStore;
      store = "local";
      storeDir = "/nix/store";
    };
    jobsets = lib.mapAttrsToList (
      name: job:
      profile job
      // {
        inherit project name;
        inherit (job) selections;
      }
    ) jobs;
    remote = {
      inherit registry reservations;
      headlessReconciliation = true;
      evaluator = {
        inherit iets;
        host = evaluator;
        port = 20060;
      };
      profiles = lib.mapAttrsToList (jobset: _: {
        inherit project jobset;
        profile = jobset;
        managedExecution = true;
      }) jobs;
      evaluationAdmission = {
        pool = "evaluations";
        slots = 1;
      };
      realizationWorker = {
        inherit dynamicScope;
        host = worker;
        name = "managed";
        port = 20070;
      };
    };
  };
  worker = {
    inherit nix nixStore;
    ledger =
      registry
      // reservations
      // {
        durableLaunches = true;
        evidencedResults = true;
      };
    managedNix = {
      inherit systemdRun;
      directory = "${state}/execution";
    };
    launchScopes = [
      (
        dynamicScope
        // {
          storeDir = "/nix/store";
          derivationCache = cache;
        }
      )
    ];
  };
}
