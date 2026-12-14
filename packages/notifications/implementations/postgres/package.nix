{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "PostgreSQL journals for notification publishers and subscriber inboxes";
}
