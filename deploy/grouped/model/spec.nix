# These are logical identities in persisted histories, not machine identities.
# In particular, do not assign operation/claimant numbers by enumerating a map.
let
  # Each concurrent attempt is charged in the *originating* lane, including
  # an authorized successor on another evaluator. Reserve equal headroom.
  evaluationLimits = [
    {
      name = "cpu";
      maximum = 4;
    }
  ];
in
{
  evaluationArgs = import ./evaluation-args.nix;
  project = "demo";
  laneOrder = [
    "a"
    "b"
  ];
  lanes = {
    a = {
      first = 1;
      last = 1000;
      successor = "b";
      inherit evaluationLimits;
    };
    b = {
      first = 1001;
      last = 2000;
      successor = "a";
      inherit evaluationLimits;
    };
  };
  selection = {
    name = [
      "ci"
      "job"
    ];
    output = "out";
  };
  evaluationPlacement = {
    worker = "eval";
    operation = "3";
    claimant = "4";
    demand = [
      {
        name = "cpu";
        units = 1;
      }
    ];
  };
  placementOrder = [
    "worker-a"
    "worker-b"
  ];
  slots = {
    worker-a = {
      operation = "81";
      claimant = "19";
    };
    worker-b = {
      operation = "82";
      claimant = "20";
    };
  };
}
