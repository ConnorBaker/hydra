{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Completion, reservation and execution interfaces";
}
