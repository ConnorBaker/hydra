# Render with nix eval --json. Keep passwords and CA material off this path.
{
  writer,
  executor,
  bin ? "/run/current-system/sw/bin",
}:
let
  state = "/var/lib/hydra-cloud";
  service = "hydra_writer";
  registry = {
    backend = "postgres";
    executable = "${bin}/psql";
    postgres = {
      inherit service;
      serviceFile = "/etc/hydra-cloud/pg_service.conf";
    };
  };
  reservations = {
    pool = "greeting-realization";
    slots = 1;
  };
  tools = {
    nix = "${bin}/nix";
    nixStore = "${bin}/nix-store";
    iets = "${bin}/iets";
  };
  jobs = builtins.path {
    name = "hydra-cloud-jobs";
    path = ../local;
  };
  greeting = (import (jobs + "/jobs.nix")).greeting;
  evaluation = {
    source = "${jobs}/jobs.nix";
    evaluationArgs = [
      "--impure"
      "--workers"
      "1"
      "--force-recurse"
      "--eval-store"
      "daemon"
      "--gc-roots-dir"
      "${state}/evaluation-roots"
    ];
  };
  profiles = [
    {
      key = "greeting";
      originStore = "local";
      targetStore = "local";
      derivationPath = builtins.unsafeDiscardOutputDependency greeting.drvPath;
      outputName = "out";
      outputPath = builtins.unsafeDiscardStringContext greeting.outPath;
    }
  ];
  octet = "(0|[1-9][0-9]?|1[0-9]{2}|2[0-4][0-9]|25[0-5])";
in
assert builtins.match "[a-zA-Z0-9-]+([.][a-zA-Z0-9-]+)+" writer != null;
assert
  builtins.match "(10[.]${octet}|172[.](1[6-9]|2[0-9]|3[01])|192[.]168)[.]${octet}[.]${octet}" executor
  != null;
{
  serviceFile = ''
    [${service}]
    host=${writer}
    port=5432
    dbname=hydra
    user=hydra
    passfile=/run/hydra-cloud/pgpass
    sslmode=verify-full
    sslrootcert=/etc/hydra-cloud/rds-ca.pem
    target_session_attrs=read-write
    connect_timeout=5
  '';

  gateway = {
    tools = tools // {
      store = "local";
      storeDir = "/nix/store";
    };
    jobsets = [
      (
        evaluation
        // {
          project = "demo";
          name = "hello";
          selections = [
            {
              name = [ "greeting" ];
              output = "out";
            }
          ];
        }
      )
    ];
    remote = {
      inherit registry reservations;
      headlessReconciliation = true;
      evaluationAdmission = {
        pool = "greeting-evaluation";
        slots = 1;
      };
      evaluator = {
        authority = "greeting-journal";
        host = executor;
        port = 20060;
        inherit (tools) iets;
      };
      profiles = [
        {
          project = "demo";
          jobset = "hello";
          profile = "source";
        }
      ];
      realizationWorker = {
        name = "managed";
        host = executor;
        port = 20070;
        inherit profiles;
      };
    };
  };

  evaluator = {
    inherit (tools) iets;
    sqlite = "${bin}/sqlite3";
    journal = "${state}/reports.sqlite";
    profiles = [ (evaluation // { key = "source"; }) ];
  };

  worker = {
    inherit (tools) nix nixStore;
    inherit profiles;
    ledger = registry // reservations // { durableLaunches = true; };
    managedNix = {
      directory = "${state}/execution";
      systemdRun = "${bin}/systemd-run";
    };
  };
}
