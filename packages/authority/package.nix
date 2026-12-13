{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Authority handoff, configuration and recovery semantics";
}
