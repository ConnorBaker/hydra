{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Warm pool scheduler commands for Kubernetes with a supplied ledger";
}
