# Use an optional real, non-secret grouped installation receipt for a site rehearsal.
{
  hydra,
  system ? "x86_64-linux",
  installed ? null,
}:
let
  inherit (hydra.inputs.nixpkgs) lib;
  hex = n: c: lib.concatStrings (lib.replicate n c);
  demand = [
    {
      name = "cpu";
      units = 1;
    }
  ];
  history = pool: ledger: a: b: {
    inherit pool;
    evaluationOrigin = hex 64 a;
    realizationOrigin = hex 64 b;
    ledgerHistory = hex 32 ledger;
    registry = {
      service = if pool == "evaluation" then "source" else "managed";
      serviceFile = "/run/setup.conf";
    };
    ledger = {
      service = if pool == "evaluation" then "ledger" else "managed";
      serviceFile = "/run/setup.conf";
    };
    resourceLimits = [
      {
        name = "cpu";
        maximum = 1;
      }
    ];
  };
  offer = worker: operation: claimant: {
    inherit
      worker
      operation
      claimant
      demand
      ;
    id = worker;
    profile = "ci";
    targetStore = "local";
  };
  receipt =
    if installed != null then
      installed
    else
      {
        groupedManaged = true;
        project = "demo";
        jobset = "ci";
        host = "evaluator.example.org";
        port = 20060;
        managedWarmQueue = {
          evaluator = history "evaluation" "1" "2" "3";
          destination = history "warm" "4" "5" "6";
          wireHistory = hex 64 "7";
          scope = hex 64 "8";
          evaluationPlacement = {
            inherit demand;
            worker = "eval";
            operation = "3";
            claimant = "4";
          };
          rule = {
            authority = "hydra-journal-v1:${hex 64 "a"}";
            name = [ "greeting" ];
            output = "out";
            profile = "source";
            originStore = "local";
            storeDir = "/nix/store";
            placements = [
              (offer "one" "81" "19")
              (offer "two" "82" "20")
            ];
          };
        };
      };
  q = receipt.managedWarmQueue;
  settings = {
    inherit hydra receipt;
    journalEpoch = 0;
    trustDirectSuccess = true;
    routes = map (p: {
      inherit (p) claimant;
      host = "worker-${p.claimant}.example.org";
      port = 20070;
    }) q.rule.placements;
    source = "${../../local}/jobs.nix";
    evaluationArgs = [
      "--eval-store"
      "daemon"
    ];
    credentials = {
      scheduler = "/run/keys/scheduler.conf";
      reconciler = "/run/keys/reconciler.conf";
      evaluator = "/run/keys/evaluator.conf";
    };
  };
  roles = import ./. settings;
  host =
    name: role:
    (lib.nixosSystem {
      inherit system;
      modules = [
        role
        {
          networking.hostName = name;
          system.stateVersion = "25.11";
        }
      ];
    }).config;
  check =
    node: key: program: args:
    let
      name = "hydra-group-${key}";
      unit = node.systemd.services.${name};
      config = unit.serviceConfig;
      expected = lib.concatMapStringsSep " " builtins.toJSON (
        [ (lib.getExe hydra.packages.${system}.${program}) ] ++ args
      );
    in
    assert unit.wantedBy == [ "multi-user.target" ] && lib.elem "network-online.target" unit.after;
    assert config.ExecStart == expected && config.DynamicUser && config.PrivateTmp;
    assert config.LoadCredential == "pg_service.conf:${settings.credentials.${key}}";
    assert
      config.Restart == "on-failure"
      && !(config ? StateDirectory)
      && !(unit ? preStart && unit.preStart != "");
    assert !(lib.hasInfix "/var/lib/" node.systemd.units."${name}.service".text);
    builtins.fromJSON (
      builtins.unsafeDiscardStringContext node.environment.etc."hydra-group/${key}.json".text
    );
  path = role: "/run/credentials/hydra-group-${role}.service/pg_service.conf";
  controllers =
    name:
    let
      node = host name roles.coordinator;
      scheduler = check node "scheduler" "hydra-scheduler-postgres" [
        "schedule-managed-warm-group"
        "/etc/hydra-group/scheduler.json"
      ];
      reconciler = check node "reconciler" "hydra-evaluation-reconciler-postgres" [
        "--poll-roster"
        "/etc/hydra-group/reconciler.json"
      ];
      valid =
        role: config:
        let
          queue = config.managedWarmQueue;
          source = queue.evaluator;
          dest = queue.destination;
        in
        config.groupedManaged
        &&
          queue == q
          // {
            evaluator = q.evaluator // {
              registry = {
                service = "source_ro";
                serviceFile = path role;
              };
              ledger = {
                service = if role == "scheduler" then "ledger_ro" else "ledger_rw";
                serviceFile = path role;
              };
            };
            destination = q.destination // {
              registry = dest.ledger;
              ledger = {
                service = "managed_rw";
                serviceFile = path role;
              };
            };
          }
        && dest.registry == dest.ledger
        && source.ledger != dest.ledger;
    in
    assert !node.systemd.services ? hydra-group-evaluator;
    assert valid "scheduler" scheduler && valid "reconciler" reconciler;
    assert scheduler.routes == settings.routes && reconciler.trustDirectSuccess;
    {
      inherit scheduler reconciler;
    };
  listeners =
    name:
    let
      node = host name roles.evaluator;
      evaluator = check node "evaluator" "hydra-evaluator-worker" [
        "--serve-postgres"
        "/etc/hydra-group/evaluator.json"
        "0.0.0.0:${toString receipt.port}"
      ];
    in
    assert
      !(node.systemd.services ? hydra-group-scheduler)
      && !(node.systemd.services ? hydra-group-reconciler);
    assert
      evaluator.prelaunchAuthority == q.rule.authority
      &&
        evaluator.postgresJournal == {
          service = "journal";
          serviceFile = path "evaluator";
          epoch = 0;
        };
    assert !(evaluator ? sqlite) && !(evaluator ? journal);
    evaluator;
  rejects = changes: !(builtins.tryEval (import ./. (settings // changes))).success;
  changed = values: {
    receipt = receipt // {
      managedWarmQueue = q // values;
    };
  };
  first = builtins.head q.rule.placements;
in
assert controllers "coordinator-a" == controllers "coordinator-b";
assert listeners "listener-a" == listeners "listener-b";
assert rejects {
  receipt = receipt // {
    groupedManaged = false;
  };
};
assert lib.all (changes: rejects { receipt = receipt // changes; }) [
  { host = ""; }
  { port = 0; }
  { reserveWhileCold = true; }
  { controlledIntake = true; }
];
assert rejects { source = "${../../local}/../.."; };
assert rejects (changed {
  evaluator = q.evaluator // {
    registry = q.evaluator.ledger;
  };
});
assert rejects { routes = lib.reverseList settings.routes; };
assert rejects { routes = map (r: r // { host = "same"; }) settings.routes; };
assert rejects { routes = map (r: r // { host = 4; }) settings.routes; };
assert rejects (changed {
  rule = q.rule // {
    placements = [ ];
  };
});
assert (builtins.tryEval (
  import ./. (
    settings
    // {
      receipt = receipt // {
        managedWarmQueue = q // {
          rule = q.rule // {
            placements = [ first ];
          };
        };
      };
      routes = [ (builtins.head settings.routes) ];
    }
  )
)).success;
assert rejects (changed {
  rule = q.rule // {
    placements = [
      first
      first
    ];
  };
});
assert rejects (changed {
  destination = q.destination // {
    ledgerHistory = q.evaluator.ledgerHistory;
  };
});
assert rejects (changed {
  rule = q.rule // {
    authority = "bad";
  };
});
assert rejects { journalEpoch = -1; };
assert lib.all
  (
    v:
    rejects {
      credentials = settings.credentials // {
        evaluator = v;
      };
    }
  )
  [
    "relative"
    "/run/../secret"
    "/nix/store/secret"
    settings.credentials.scheduler
  ];
(controllers "coordinator-a") // { evaluator = listeners "listener-a"; }
