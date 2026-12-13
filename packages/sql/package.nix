{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQL evidence, retention and resource reservation adapters";
}
