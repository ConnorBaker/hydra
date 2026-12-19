{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Completion promotion, route history and resolution laws";
}
