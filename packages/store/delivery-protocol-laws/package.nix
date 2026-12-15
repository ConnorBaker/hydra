{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Confirm named delivery replies and relate sender calls to receipt handoff";
}
