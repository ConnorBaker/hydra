{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Warm pool launch gates and read-only roster inspection in SQLite";
}
