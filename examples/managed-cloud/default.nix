# Render with nix eval --json. Keep passwords and CA material off this path.
{
  writer ? null,
  route ? null,
  executor,
  builder ? executor,
  retainDerivation ? true,
  bin ? "/run/current-system/sw/bin",
}:
let
  state = "/var/lib/hydra-cloud";
  serviceFile = "/etc/hydra-cloud/pg_service.conf";
  service = name: host: database: user: ''
    [${name}]
    host=${host}
    port=5432
    dbname=${database}
    user=${user}
    passfile=/run/hydra-cloud/pgpass
    sslmode=verify-full
    sslrootcert=/etc/hydra-cloud/rds-ca.pem
    target_session_attrs=read-write
    connect_timeout=5
  '';
  dataService = name: host: service name host "hydra" "hydra";
  validName = name: builtins.match "[a-zA-Z0-9_-]+" name != null;
  label = "[a-z0-9]([a-z0-9-]{0,61}[a-z0-9])?";
  validHost =
    host: builtins.stringLength host <= 253 && builtins.match "${label}([.]${label})+" host != null;
  validId = id: builtins.isInt id && id > 0;
  # Use the same external route and writer roster for every registry client,
  # including the worker's detached executor. Only the operator may promote.
  routed =
    {
      scope,
      host,
      systemId,
      dataSystemId,
      writers,
    }:
    let
      names = builtins.attrNames writers;
      hosts = [ host ] ++ builtins.attrValues writers;
      distinct = builtins.listToAttrs (
        map (name: {
          inherit name;
          value = true;
        }) hosts
      );
      writerService = name: "hydra_data_${name}";
    in
    assert builtins.match "[[:space:]]*" scope == null;
    assert validId systemId && validId dataSystemId && systemId != dataSystemId;
    assert names != [ ] && builtins.all validName names;
    assert builtins.all validHost hosts;
    assert builtins.length (builtins.attrNames distinct) == builtins.length hosts;
    {
      target.postgresRoute = {
        inherit scope;
        postgres = {
          inherit serviceFile systemId dataSystemId;
          service = "hydra_route";
          database = "hydra_route";
        };
        writers = map (name: {
          inherit serviceFile;
          writer = name;
          service = writerService name;
        }) names;
      };
      services =
        service "hydra_route" host "hydra_route" "hydra_route_reader"
        + builtins.concatStringsSep "" (map (name: dataService (writerService name) writers.${name}) names);
    };
  connection =
    if route != null then
      routed route
    else
      assert builtins.match "[a-zA-Z0-9-]+([.][a-zA-Z0-9-]+)+" writer != null;
      {
        target.postgres = {
          inherit serviceFile;
          service = "hydra_writer";
        };
        services = dataService "hydra_writer" writer;
      };
  registry = {
    backend = "postgres";
    executable = "${bin}/psql";
  }
  // connection.target;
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
      derivationPath =
        if retainDerivation then
          builtins.unsafeDiscardOutputDependency greeting.drvPath
        else
          builtins.unsafeDiscardStringContext greeting.drvPath;
      outputName = "out";
      outputPath = builtins.unsafeDiscardStringContext greeting.outPath;
    }
  ];
  octet = "(0|[1-9][0-9]?|1[0-9]{2}|2[0-4][0-9]|25[0-5])";
  privateIP =
    address:
    builtins.match "(10[.]${octet}|172[.](1[6-9]|2[0-9]|3[01])|192[.]168)[.]${octet}[.]${octet}" address
    != null;
in
assert (writer == null) != (route == null);
assert builtins.substring 0 1 bin == "/";
assert builtins.seq connection true;
assert privateIP executor && privateIP builder;
{
  serviceFile = connection.services;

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
        host = builder;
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
