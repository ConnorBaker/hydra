{ pkgs, nix-eval-jobs }:
let
  state = "../../_out/evaluator-comparison";
  input = {
    source = "../local/jobs.nix";
    evaluationArgs = [
      "--impure"
      "--workers"
      "1"
      "--eval-store"
      "daemon"
    ];
  };
  providers = {
    iets = { };
    nix-eval-jobs = {
      nixEvalJobs = "${nix-eval-jobs}/bin/nix-eval-jobs";
    };
  };
  forEachProvider = f: pkgs.lib.mapAttrsToList f providers;
  gateway = {
    jobsets = forEachProvider (
      name: _:
      input
      // {
        inherit name;
        project = "compare";
        selections = [
          {
            name = [ "greeting" ];
            output = "out";
          }
        ];
      }
    );
    remote = {
      evaluator = {
        authority = "comparison";
        host = "127.0.0.1";
        port = 50061;
      };
      registry = {
        backend = "sqlite";
        database = "${state}/gateway.sqlite";
      };
      profiles = forEachProvider (
        name: descriptor:
        {
          project = "compare";
          jobset = name;
          profile = name;
        }
        // descriptor
      );
    };
  };
  evaluator = {
    journal = "${state}/evaluator.sqlite";
    profiles = forEachProvider (
      name: descriptor:
      input
      // {
        key = name;
      }
      // pkgs.lib.optionalAttrs (descriptor != { }) { bindingDescriptor = descriptor; }
    );
  };
in
pkgs.linkFarm "hydra-evaluator-comparison" (
  {
    "gateway.json" = pkgs.writeText "gateway.json" (builtins.toJSON gateway);
    "evaluator.json" = pkgs.writeText "evaluator.json" (builtins.toJSON evaluator);
  }
  // import ./scheduled.nix { inherit pkgs gateway evaluator; }
)
