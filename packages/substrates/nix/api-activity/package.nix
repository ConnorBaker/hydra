{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Realization activity and log types shared by Nix execution and jobset interfaces";
}
