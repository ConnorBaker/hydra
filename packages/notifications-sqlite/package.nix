{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQLite journals for notification publishers and subscriber inboxes";
}
