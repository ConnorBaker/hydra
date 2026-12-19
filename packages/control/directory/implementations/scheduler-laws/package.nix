{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Conformance proofs for scheduler executor directory refresh commands";
}
