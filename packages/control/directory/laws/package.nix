{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HydraDirectoryLaws conformance laws";
}
