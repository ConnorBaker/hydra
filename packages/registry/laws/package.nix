{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Registration replay, grant recovery and held work progress laws";
}
