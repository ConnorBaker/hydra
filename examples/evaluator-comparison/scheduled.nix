# The same two profiles and selections, enrolled in one supervised queue.
{
  pkgs,
  gateway,
  evaluator,
  state ? "../../_out/scheduled-comparison",
  systems ? [ "builtin" ],
}:
let
  ledger = "${state}/ledger.sqlite";
  registrations = "${state}/registry.sqlite";
  pool = {
    pool = "comparison";
    resourceLimits =
      map
        (name: {
          inherit name;
          maximum = 1;
        })
        [
          "eval"
          "build"
        ];
  };
  route = gateway.remote.evaluator // {
    port = 50062;
    authority = "scheduled-comparison";
  };
  evaluationPlacement = {
    worker = "producer";
    operation = "17";
    claimant = "7";
    demand = [
      {
        name = "eval";
        units = 1;
      }
    ];
  };
  placement = {
    id = "one";
    worker = "native";
    operation = "29";
    claimant = "19";
    profile = "builder";
    targetStore = "daemon";
    demand = [
      {
        name = "build";
        units = 1;
      }
    ];
  };
  scheduledGateway = gateway // {
    tools.store = "daemon";
    remote = gateway.remote // {
      evaluator = route;
      registry = gateway.remote.registry // {
        database = registrations;
      };
      namedQueue = pool // {
        inherit ledger evaluationPlacement;
      };
    };
  };
  worker = {
    ledger = pool // {
      backend = "named-sqlite";
      database = ledger;
      durableLaunches = true;
      inherit (placement) claimant;
      # Use only with a trusted daemon whose successful return covers this work.
      trustDirectSuccess = true;
    };
    launchScopes = [
      {
        key = placement.profile;
        originStore = "daemon";
        inherit (placement) targetStore;
        storeDir = "/nix/store";
        inherit systems;
      }
    ];
  };
  queue = pool // {
    inherit ledger registrations;
    evaluationScopes = map (
      job:
      builtins.toJSON [
        job.project
        job.name
      ]
    ) gateway.jobsets;
    evaluators = [
      (
        route
        // {
          inherit (evaluationPlacement) claimant;
          trustDirectSuccess = true;
        }
      )
    ];
    materialization.selections = pkgs.lib.concatMap (
      job:
      map (
        selection:
        selection
        // {
          inherit (route) authority;
          profile = job.name;
          originStore = "daemon";
          storeDir = "/nix/store";
          placements = [ placement ];
        }
      ) job.selections
    ) gateway.jobsets;
    realizationWorkers = [
      {
        host = "127.0.0.1";
        port = 50072;
        timeoutMs = 60000;
        inherit (placement) claimant;
      }
    ];
  };
in
builtins.mapAttrs (name: value: pkgs.writeText name (builtins.toJSON value)) {
  "scheduled-gateway.json" = scheduledGateway;
  "scheduled-evaluator.json" = evaluator // {
    journal = "${state}/evaluator.sqlite";
  };
  "scheduled-worker.json" = worker;
  "scheduled-queue.json" = queue;
  "scheduled-queue-grpc.json" = queue // {
    remotePlanner = {
      host = "127.0.0.1";
      port = 50080;
    };
  };
}
