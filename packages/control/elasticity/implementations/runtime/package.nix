{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Execute warm pool commands with supplied provider and storage adapters";
}
