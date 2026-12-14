{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQLite evaluation and realization queues, materialization and recovery";
}
