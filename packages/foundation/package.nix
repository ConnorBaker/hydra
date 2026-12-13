{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Stateful computation and hexadecimal encoding utilities";
}
