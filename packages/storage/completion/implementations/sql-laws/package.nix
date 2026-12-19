{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HydraCompletionSqlLaws conformance laws";
}
