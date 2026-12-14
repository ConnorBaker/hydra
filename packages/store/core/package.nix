{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Derivation replicas, artifact receipts and store observations";
}
