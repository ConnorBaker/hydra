{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "HiGHS placement solver conformance laws";
}
