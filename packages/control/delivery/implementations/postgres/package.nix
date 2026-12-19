{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "PostgreSQL journal for verified native artifact publication";
}
