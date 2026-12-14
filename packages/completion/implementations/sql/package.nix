{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Completion row codecs and SQLite history, lineage and evidence";
}
