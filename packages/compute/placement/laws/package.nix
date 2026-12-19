{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Backend substitution, execution histories and failover laws";
}
