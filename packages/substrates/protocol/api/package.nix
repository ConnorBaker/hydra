{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Pure request/reply, authority-call, and joint-observation message types";
}
