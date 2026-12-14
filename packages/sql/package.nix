{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "SQL helpers, fixed PostgreSQL transactions and SQLite completion history adapters";
}
