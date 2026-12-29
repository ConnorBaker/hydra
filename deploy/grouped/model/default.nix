# Public, dependency-free entry point for flake and restricted Nix consumers.
# Sites need the physical journal slots before they can construct endpoints.
{
  journalSlots = args: (import ./evaluation.nix args).slots;
  exampleSpec = import ./spec.nix;
  mkFleet = import ./fleet.nix;
  rosterPlan = builtins.fromJSON (builtins.readFile ./roster-plan.json);
}
