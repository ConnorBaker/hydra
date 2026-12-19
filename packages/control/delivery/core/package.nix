{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Named delivery orders, issuance replay, and managed publication ports";
}
