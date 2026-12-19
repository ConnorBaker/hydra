{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "CSLib warm pool choreography specification";
}
