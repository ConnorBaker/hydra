{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Placement constraints and HiGHS integration";
}
