{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Placement constraints, snapshot planning and validation";
}
