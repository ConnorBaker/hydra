{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Attach detached Nix execution to the configured recovery provider";
}
