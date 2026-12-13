{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Named job and diagnostic records shared by Nix evaluators";
}
