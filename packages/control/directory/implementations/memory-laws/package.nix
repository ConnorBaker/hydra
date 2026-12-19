{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "In-memory executor directory proofs";
}
