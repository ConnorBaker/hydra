{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Worker identity, recovery and ledger routing";
}
