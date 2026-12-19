{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HydraSqlSQLiteLaws conformance laws";
}
