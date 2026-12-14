{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "PostgreSQL transactions and explicit libpq service configuration";
}
