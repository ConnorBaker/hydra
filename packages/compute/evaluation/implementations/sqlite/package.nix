{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQLite evaluation journal, authority provisioning and publication repair";
}
