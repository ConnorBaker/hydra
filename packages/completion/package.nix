{ mkLeanLibrary }:

mkLeanLibrary {
  src = ./.;
  meta.description = "Completion storage, discovery and authority promotion";
}
