{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQL registration and invocation histories for SQLite and PostgreSQL";
}
